import JuliaLean.Proofs.base.multidimensional.native_bit_protocol
import JuliaLean.Proofs.base.multidimensional.region_conversion
import JuliaLean.Proofs.base.multidimensional.region_geometry
import JuliaLean.Proofs.base.multidimensional.collection_contracts
import JuliaLean.Proofs.base.multidimensional.partition_contracts
import JuliaLean.Proofs.base.multidimensional.native_iteration_contracts
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean JuliaLean.base.multidimensional
private theorem wrapInt_congr (t : IntTy) {a b : Int}
    (h : a % ((2 ^ t.bits : Nat) : Int) = b % ((2 ^ t.bits : Nat) : Int)) :
    wrapInt t a = wrapInt t b := by
  cases t <;> simp only [wrapInt, IntTy.signed, IntTy.bits] at h ⊢ <;> simp at h ⊢ <;> omega

private theorem wrapInt_emod_self (t : IntTy) (z : Int) :
    wrapInt t z % ((2 ^ t.bits : Nat) : Int) = z % ((2 ^ t.bits : Nat) : Int) := by
  cases t <;> simp only [wrapInt, IntTy.signed, IntTy.bits] <;> simp <;> omega

private theorem wrapInt_mul_left (t : IntTy) (a b : Int) : wrapInt t (wrapInt t a * b) = wrapInt t (a * b) :=
  wrapInt_congr t (by rw [Int.mul_emod, wrapInt_emod_self, ← Int.mul_emod])

private theorem wrapInt_sub_right (t : IntTy) (a b : Int) : wrapInt t (a - wrapInt t b) = wrapInt t (a - b) :=
  wrapInt_congr t (by cases t <;> simp only [wrapInt, IntTy.signed, IntTy.bits] <;> simp <;> omega)

private theorem two_pow_pos_int (n : Nat) : (0 : Int) < ((2 ^ n : Nat) : Int) := by
  have := Nat.pow_pos (n := n) (by decide : 0 < 2); omega

private theorem toJInt_ofInt_val (t : IntTy) (z : Int) :
    (JuliaLean.C.toJInt t (BitVec.ofInt t.bits z)).val = wrapInt t z := by
  change wrapInt t (if t.signed then (BitVec.ofInt t.bits z).toInt else ((BitVec.ofInt t.bits z).toNat : Int)) = wrapInt t z
  apply wrapInt_congr
  split
  · rw [BitVec.toInt_ofInt]; exact Int.bmod_emod
  · rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by
      have := two_pow_pos_int t.bits; omega)), Int.emod_emod]

private theorem sub_int_val {t : IntTy} (x y : JInt t) :
    (JuliaLean.base.int.sub x y).val = wrapInt t (x.val - y.val) := by
  simp only [JuliaLean.base.int.sub, JuliaLean.base.int.sub_int, JuliaLean.C.jlSubInt, JuliaLean.C.fromJInt]
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, toJInt_ofInt_val, Int.sub_eq_add_neg]

private theorem mul_int_val {t : IntTy} (x y : JInt t) :
    (JuliaLean.base.int.mul x y).val = wrapInt t (x.val * y.val) := by
  simp only [JuliaLean.base.int.mul, JuliaLean.base.int.mul_int, JuliaLean.C.jlMulInt, JuliaLean.C.fromJInt]
  rw [← BitVec.ofInt_mul, toJInt_ofInt_val]

private theorem eq_int_eq {t : IntTy} (x y : JInt t) :
    JuliaLean.base.int.eq_int x y = decide (x.val = y.val) := by
  simp only [JuliaLean.base.int.eq_int, JuliaLean.C.jlEqInt]
  by_cases h : x.val = y.val
  · simp [JuliaLean.C.fromJInt, show x = y from Subtype.ext h]
  · have : JuliaLean.C.fromJInt x ≠ JuliaLean.C.fromJInt y := by
      intro hb; apply h
      rw [← wrapInt_of_inRange t x.val x.property, ← wrapInt_of_inRange t y.val y.property,
        ← toJInt_ofInt_val, ← toJInt_ofInt_val]
      exact congrArg (fun b => (JuliaLean.C.toJInt t b).val) hb
    simp [h, this]

local notation "I64Min" => (-9223372036854775808 : Int)
local notation "I64Max" => (9223372036854775807 : Int)

private theorem int_val (x : Int) (h1 : I64Min ≤ x) (h2 : x ≤ I64Max) :
    (int x).val = x :=
  wrapInt_of_inRange .i64 x (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)

private theorem le_i64Max_of_le_max {x : Int} (h : x ≤ IntTy.max .i64) : x ≤ I64Max := by
  revert h; simp [IntTy.max, IntTy.signed, IntTy.bits]

private theorem i64Min_le_of_min_le {x : Int} (h : IntTy.min .i64 ≤ x) : I64Min ≤ x := by
  revert h; simp [IntTy.min, IntTy.signed, IntTy.bits]

private theorem int_one : (int 1).val = 1 := int_val 1 (by omega) (by omega)
private theorem int_two : (int 2).val = 2 := int_val 2 (by omega) (by omega)

private theorem bind_ok {α β : Type} (x : α) (f : α → Result β) :
    (Bind.bind (Except.ok x : Result α) f) = f x := rfl

private theorem tupleGet_one {α : Type} (x : α) (xs : List α) :
    tupleGet (x :: xs) (int 1) = .ok x := by
  unfold tupleGet
  rw [int_one]
  rfl

private theorem tupleGet_two {α : Type} (x y : α) (xs : List α) :
    tupleGet (x :: y :: xs) (int 2) = .ok y := by
  unfold tupleGet
  rw [int_two]
  rfl

private theorem getindexInt_one {α : Type} (x : α) (xs : List α) :
    JuliaLean.base.tuple.getindexInt (x :: xs) (int 1) = .ok x := by
  unfold JuliaLean.base.tuple.getindexInt JuliaLean.base.tuple.getfield
  rw [int_one]
  rfl

private theorem getindexInt_nil {α : Type} :
    JuliaLean.base.tuple.getindexInt ([] : List α) (int 1) = JuliaLean.base.tuple.bounds := by
  unfold JuliaLean.base.tuple.getindexInt JuliaLean.base.tuple.getfield
  rw [int_one]
  rfl

private theorem vectorRead_one {α : Type} (x : α) :
    vectorRead [x] (int 1) = .ok x := by
  unfold vectorRead JuliaLean.base.array.vectorGet
  rw [int_one]
  rfl

/-- Column-major product of component ranges (first dimension fastest, as documented
at `base/multidimensional.jl:216-225`). -/
def elems : List Rng → List (List I64)
  | [] => [[]]
  | r :: rs => (elems rs).flatMap fun t => r.elems.map fun x => x :: t

/-- The `j`-th element of `r`. -/
private def ge (r : Rng) (j : Nat) : I64 := JInt.wrap .i64 (r.elem j)

/-- The result of `cartesianIterateNext`/`reverseIterateNext` projected to the next coordinate tuple. -/
private def opt (p : Bool × List I64) : Option (List I64) := if p.1 then some p.2 else none

private theorem ge_val {r : Rng} (hr : r.WF) {j : Nat} (hj : j < r.len) :
    (ge r j).val = r.elem j :=
  wrapInt_of_inRange .i64 _ (hr.2 j hj)

private theorem ge_inj {r : Rng} (hr : r.WF) {j j' : Nat} (hj : j < r.len) (hj' : j' < r.len)
    (h : ge r j = ge r j') : j = j' := by
  have h1 := congrArg Subtype.val h
  rw [ge_val hr hj, ge_val hr hj'] at h1
  simp only [Rng.elem] at h1
  have h2 : (j : Int) * r.step.val = (j' : Int) * r.step.val := by omega
  have h3 := Int.eq_of_mul_eq_mul_right hr.1 h2
  omega

private theorem ge_zero (r : Rng) : ge r 0 = r.start := by
  apply Subtype.ext
  simp [ge, JInt.wrap, Rng.elem, wrapInt_of_inRange .i64 _ r.start.property]

private theorem last_eq {r : Rng} (hn : 0 < r.len) : r.last = ge r (r.len - 1) := by
  unfold Rng.last ge
  rw [show ((r.len : Int) - 1) = ((r.len - 1 : Nat) : Int) by omega]

private theorem ge_succ {r : Rng} (hr : r.WF) {j : Nat} (hj : j < r.len) :
    ge r j + r.step = ge r (j + 1) := by
  apply Subtype.ext
  show wrapInt .i64 ((ge r j).val + r.step.val) = wrapInt .i64 (r.elem ((j + 1 : Nat) : Int))
  rw [ge_val hr hj]
  congr 1
  simp only [Rng.elem]
  rw [Int.natCast_add, Int.add_mul]
  omega

private theorem ge_pred {r : Rng} (hr : r.WF) {j : Nat} (hj : j < r.len) (h0 : 0 < j) :
    ge r j - r.step = ge r (j - 1) := by
  apply Subtype.ext
  show wrapInt .i64 ((ge r j).val - r.step.val) = wrapInt .i64 (r.elem ((j - 1 : Nat) : Int))
  rw [ge_val hr hj]
  congr 1
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Rng.elem, Nat.add_sub_cancel]
  rw [Int.natCast_add, Int.add_mul]
  omega

private theorem contains_ge (r : Rng) {j : Nat} (hj : j < r.len) : r.contains (ge r j) = true := by
  simp only [Rng.contains, Rng.elems, List.contains_iff_mem, List.mem_map, List.mem_range]
  exact ⟨j, hj, rfl⟩

private theorem contains_pos {r : Rng} {x : I64} (h : r.contains x = true) : 0 < r.len := by
  rcases Nat.eq_zero_or_pos r.len with h0 | h0
  · simp [Rng.contains, Rng.elems, h0] at h
  · exact h0

/-! ## Products -/

private theorem flatMap_length {α β : Type} (T : List α) (f : α → List β) (n : Nat)
    (hf : ∀ a, (f a).length = n) : (T.flatMap f).length = T.length * n := by
  induction T with
  | nil => simp
  | cons a T ih =>
    rw [List.flatMap_cons, List.length_append, hf, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem flatMap_getElem? {α β : Type} (T : List α) (f : α → List β) (n : Nat)
    (hf : ∀ a, (f a).length = n) (q : Nat) {j : Nat} (hj : j < n) :
    (T.flatMap f)[q * n + j]? = T[q]?.bind fun a => (f a)[j]? := by
  induction T generalizing q with
  | nil => simp
  | cons a T ih =>
    rw [List.flatMap_cons]
    cases q with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (by rw [hf]; exact hj)]
      simp
    | succ q =>
      rw [List.getElem?_append_right (by rw [hf, Nat.succ_mul]; omega),
        show (q + 1) * n + j - (f a).length = q * n + j by rw [hf, Nat.succ_mul]; omega, ih]
      simp

private theorem elems_cons_length (r : Rng) (rs : List Rng) :
    (elems (r :: rs)).length = (elems rs).length * r.len := by
  simp only [elems]
  exact flatMap_length _ _ _ (fun t => by simp [Rng.elems])

private theorem elems_cons_getElem? (r : Rng) (rs : List Rng) (q : Nat) {j : Nat}
    (hj : j < r.len) :
    (elems (r :: rs))[q * r.len + j]? = (elems rs)[q]?.map fun t => ge r j :: t := by
  simp only [elems]
  rw [flatMap_getElem? _ _ r.len (fun t => by simp [Rng.elems]) q hj]
  cases (elems rs)[q]? <;> simp [Rng.elems, ge, hj]

private theorem elems_mem_length :
    ∀ (R : List Rng) (t : List I64), t ∈ elems R → t.length = R.length
  | [], t, h => by simp [elems] at h; simp [h]
  | r :: rs, t, h => by
    simp only [elems, List.mem_flatMap, List.mem_map] at h
    obtain ⟨u, hu, x, _, rfl⟩ := h
    simp [elems_mem_length rs u hu]

private theorem elems_pos : ∀ (R : List Rng), 0 < (elems R).length → ∀ r ∈ R, 0 < r.len
  | [], _ => by simp
  | r :: rs, h => by
    rw [elems_cons_length] at h
    have hn : 0 < r.len := by
      rcases Nat.eq_zero_or_pos r.len with h0 | h0
      · rw [h0, Nat.mul_zero] at h; omega
      · exact h0
    have hM : 0 < (elems rs).length := by
      rcases Nat.eq_zero_or_pos (elems rs).length with h0 | h0
      · rw [h0, Nat.zero_mul] at h; omega
      · exact h0
    intro r' hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact hn
    · exact elems_pos rs hM r' hr'

private theorem elems_pos' : ∀ (R : List Rng), (∀ r ∈ R, 0 < r.len) → 0 < (elems R).length
  | [], _ => by simp [elems]
  | r :: rs, h => by
    rw [elems_cons_length]
    exact Nat.mul_pos (elems_pos' rs fun r' hr' => h r' (by simp [hr'])) (h r (by simp))

/-- Decompose a valid index into the digit of the first dimension and the rest. -/
private theorem elems_cons_decomp {r : Rng} {rs : List Rng} {k : Nat} {s : List I64}
    (h : (elems (r :: rs))[k]? = some s) :
    0 < r.len ∧ ∃ q j t, j < r.len ∧ k = q * r.len + j ∧ (elems rs)[q]? = some t ∧
      s = ge r j :: t ∧ t.length = rs.length := by
  have hk : k < (elems (r :: rs)).length := by
    rcases Nat.lt_or_ge k (elems (r :: rs)).length with h1 | h1
    · exact h1
    · rw [List.getElem?_eq_none h1] at h; cases h
  have hn : 0 < r.len := by
    rw [elems_cons_length] at hk
    rcases Nat.eq_zero_or_pos r.len with h0 | h0
    · rw [h0, Nat.mul_zero] at hk; omega
    · exact h0
  refine ⟨hn, ?_⟩
  obtain ⟨q, j, hj, rfl⟩ : ∃ q j, j < r.len ∧ k = q * r.len + j :=
    ⟨k / r.len, k % r.len, Nat.mod_lt _ hn, (Nat.div_add_mod' k r.len).symm⟩
  rw [elems_cons_getElem? r rs q hj] at h
  cases h' : (elems rs)[q]? with
  | none => rw [h'] at h; cases h
  | some t =>
    rw [h'] at h
    exact ⟨q, j, t, hj, rfl, h', (Option.some.inj h).symm,
      elems_mem_length rs t (List.mem_of_getElem? h')⟩

private theorem first_elem : ∀ (R : List Rng), (∀ r ∈ R, r.WF ∧ 0 < r.len) →
    (elems R)[0]? = some (R.map (·.start))
  | [], _ => by simp [elems]
  | r :: rs, h => by
    have := elems_cons_getElem? r rs 0 (h r (by simp)).2
    rw [Nat.zero_mul, Nat.zero_add] at this
    rw [this, first_elem rs fun r' hr' => h r' (by simp [hr']), ge_zero]
    simp

private theorem last_elem : ∀ (R : List Rng), (∀ r ∈ R, r.WF ∧ 0 < r.len) →
    (elems R)[(elems R).length - 1]? = some (R.map (·.last))
  | [], _ => by simp [elems]
  | r :: rs, h => by
    have hrs : ∀ r ∈ rs, r.WF ∧ 0 < r.len := fun r' hr' => h r' (by simp [hr'])
    have hn := (h r (by simp)).2
    have hM := elems_pos' rs fun r' hr' => (hrs r' hr').2
    have ih := last_elem rs hrs
    rw [elems_cons_length]
    obtain ⟨M, hM'⟩ : ∃ M, (elems rs).length = M + 1 := ⟨(elems rs).length - 1, by omega⟩
    rw [hM', Nat.add_sub_cancel] at ih
    rw [hM', show (M + 1) * r.len - 1 = M * r.len + (r.len - 1) by rw [Nat.succ_mul]; omega,
      elems_cons_getElem? r rs M (by omega : r.len - 1 < r.len), ih, ← last_eq hn]
    simp

/-! ## `increment` and `decrement` on one dimension -/

private theorem inc_ne (s : I64) (t : List I64) (r : Rng) (rs : List Rng)
    (ht : t.length = rs.length) (h : s ≠ r.last) :
    increment (s :: t) (r :: rs) = (true, (s + r.step) :: t) := by
  cases t with
  | nil =>
    cases rs with
    | nil => simp [increment, incSingle, h]
    | cons => simp at ht
  | cons s' ss =>
    cases rs with
    | nil => simp at ht
    | cons r' rs => simp [increment, incCons, h]

private theorem inc_eq (s : I64) (t : List I64) (r : Rng) (rs : List Rng)
    (ht : t.length = rs.length) (h : s = r.last) :
    opt (increment (s :: t) (r :: rs)) = (opt (increment t rs)).map (r.start :: ·) := by
  subst h
  cases t with
  | nil =>
    cases rs with
    | nil => simp [increment, incSingle, incEmpty, opt]
    | cons => simp at ht
  | cons s' ss =>
    cases rs with
    | nil => simp at ht
    | cons r' rs =>
      simp only [increment, incCons, opt]
      split <;> simp_all

private theorem dec_ne (s : I64) (t : List I64) (r : Rng) (rs : List Rng)
    (ht : t.length = rs.length) (h : s ≠ r.start) :
    decrement (s :: t) (r :: rs) = (true, (s - r.step) :: t) := by
  cases t with
  | nil =>
    cases rs with
    | nil => simp [decrement, decSingle, h]
    | cons => simp at ht
  | cons s' ss =>
    cases rs with
    | nil => simp at ht
    | cons r' rs => simp [decrement, decCons, h]

private theorem dec_eq (s : I64) (t : List I64) (r : Rng) (rs : List Rng)
    (ht : t.length = rs.length) (h : s = r.start) :
    opt (decrement (s :: t) (r :: rs)) = (opt (decrement t rs)).map (r.last :: ·) := by
  subst h
  cases t with
  | nil =>
    cases rs with
    | nil => simp [decrement, decSingle, decEmpty, opt]
    | cons => simp at ht
  | cons s' ss =>
    cases rs with
    | nil => simp at ht
    | cons r' rs =>
      simp only [decrement, decCons, opt]
      split <;> simp_all

/-! ## Forward and reverse steps -/

private theorem fw : ∀ (R : List Rng), (∀ r ∈ R, r.WF) → ∀ (k : Nat) (s : List I64),
    (elems R)[k]? = some s → opt (increment s R) = (elems R)[k + 1]?
  | [], _, k, s, h => by
    cases k with
    | zero => simp [elems] at h; subst h; simp [elems, increment, incEmpty, opt]
    | succ k => simp [elems] at h
  | r :: rs, hR, k, s, h => by
    have hr : r.WF := hR r (by simp)
    have hrs : ∀ r ∈ rs, r.WF := fun r' h' => hR r' (by simp [h'])
    obtain ⟨hn, q, j, t, hj, rfl, ht, rfl, htl⟩ := elems_cons_decomp h
    by_cases hj1 : j + 1 < r.len
    · have hne : ge r j ≠ r.last := by
        rw [last_eq hn]; intro he; have := ge_inj hr hj (by omega) he; omega
      rw [inc_ne _ _ _ _ htl hne, ge_succ hr hj, Nat.add_assoc,
        elems_cons_getElem? r rs q hj1, ht]
      rfl
    · have heq : ge r j = r.last := by
        rw [last_eq hn, show j = r.len - 1 by omega]
      rw [inc_eq _ _ _ _ htl heq, fw rs hrs q t ht,
        show q * r.len + j + 1 = (q + 1) * r.len + 0 by rw [Nat.succ_mul]; omega,
        elems_cons_getElem? r rs (q + 1) hn, ge_zero]

private theorem bw : ∀ (R : List Rng), (∀ r ∈ R, r.WF) → ∀ (k : Nat) (s : List I64),
    (elems R)[k]? = some s → opt (decrement s R) = if k = 0 then none else (elems R)[k - 1]?
  | [], _, k, s, h => by
    cases k with
    | zero => simp [elems] at h; subst h; simp [decrement, decEmpty, opt]
    | succ k => simp [elems] at h
  | r :: rs, hR, k, s, h => by
    have hr : r.WF := hR r (by simp)
    have hrs : ∀ r ∈ rs, r.WF := fun r' h' => hR r' (by simp [h'])
    obtain ⟨hn, q, j, t, hj, rfl, ht, rfl, htl⟩ := elems_cons_decomp h
    by_cases hj0 : 0 < j
    · have hne : ge r j ≠ r.start := by
        rw [← ge_zero]; intro he; have := ge_inj hr hj hn he; omega
      rw [dec_ne _ _ _ _ htl hne, ge_pred hr hj hj0,
        ite_eq_right (show ¬(q * r.len + j = 0) by omega),
        show q * r.len + j - 1 = q * r.len + (j - 1) by omega,
        elems_cons_getElem? r rs q (by omega : j - 1 < r.len), ht]
      rfl
    · obtain rfl : j = 0 := by omega
      rw [dec_eq _ _ _ _ htl (ge_zero r), bw rs hrs q t ht]
      cases q with
      | zero => simp
      | succ q =>
        rw [ite_eq_right (show ¬(q + 1 = 0) by omega),
          ite_eq_right (show ¬((q + 1) * r.len + 0 = 0) by rw [Nat.succ_mul]; omega),
          show (q + 1) * r.len + 0 - 1 = q * r.len + (r.len - 1) by rw [Nat.succ_mul]; omega,
          elems_cons_getElem? r rs q (by omega : r.len - 1 < r.len), Nat.add_sub_cancel,
          last_eq hn]

private theorem zipWith_map_self {A B C : Type} (f : A → B) (g : B → A → C) (xs : List A) :
    List.zipWith g (xs.map f) xs = xs.map (fun x => g (f x) x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem next_eq_opt (ranges : CIs) (state : CI) :
    cartesianIterateNext increment ranges state = (opt (increment state ranges)).map (fun x => (x, x)) := by
  simp only [cartesianIterateNext, opt]
  cases increment state ranges with
  | mk valid value => cases valid <;> rfl

private theorem reverse_next_eq_opt (ranges : CIs) (state : CI) :
    reverseIterateNext decrement ranges state = (opt (decrement state ranges)).map (fun x => (x, x)) := by
  simp only [reverseIterateNext, opt]
  cases decrement state ranges with
  | mk valid value => cases valid <;> rfl

/-- Forward iteration has the documented nested-loop order, including exhaustion. -/
def CartesianIterOrder : Prop :=
  ∀ ranges : CIs, (∀ r ∈ ranges, r.WF) →
    cartesianIterateFirst ranges = (elems ranges).head?.map (fun x => (x, x)) ∧
    ∀ k, k < (elems ranges).length →
      cartesianIterateNext increment ranges ((elems ranges).getD k []) =
        ((elems ranges)[k + 1]?).map (fun x => (x, x))

theorem cartesianIterOrder : CartesianIterOrder := by
  intro R hR
  refine ⟨?_, fun k hk => ?_⟩
  · simp only [cartesianIterateFirst, zipWith_map_self, List.all_map, Function.comp_def, id_eq]
    by_cases hp : ∀ r ∈ R, 0 < r.len
    · have hall : R.all (fun r => r.contains r.start) = true := List.all_eq_true.mpr fun r hr => by
        rw [← ge_zero r]; exact contains_ge r (hp r hr)
      rw [hall, List.head?_eq_getElem?, first_elem R fun r hr => ⟨hR r hr, hp r hr⟩]
      rfl
    · have hall : R.all (fun r => r.contains r.start) = false := by
        cases h : R.all (fun r => r.contains r.start) with
        | false => rfl
        | true => exact absurd (fun r hr => contains_pos (List.all_eq_true.mp h r hr)) hp
      have hnil : elems R = [] := by
        cases h : elems R with
        | nil => rfl
        | cons a l => exact absurd (elems_pos R (by simp [h])) hp
      rw [hall, hnil]
      rfl
  · rw [next_eq_opt, show (elems R).getD k [] = (elems R)[k] by simp [hk],
      fw R hR k _ (List.getElem?_eq_getElem hk)]

/-- Reverse iteration visits the same indices in the opposite order. -/
def CartesianRevOrder : Prop :=
  ∀ ranges : CIs, (∀ r ∈ ranges, r.WF) →
    reverseIterateFirst ranges = (elems ranges).reverse.head?.map (fun x => (x, x)) ∧
    ∀ k, k < (elems ranges).length →
      reverseIterateNext decrement ranges ((elems ranges).reverse.getD k []) =
        ((elems ranges).reverse[k + 1]?).map (fun x => (x, x))

theorem cartesianRevOrder : CartesianRevOrder := by
  intro R hR
  refine ⟨?_, fun k hk => ?_⟩
  · simp only [reverseIterateFirst, cartesianIndicesLast, zipWith_map_self, List.all_map, Function.comp_def, id_eq]
    rw [List.head?_reverse, List.getLast?_eq_getElem?]
    by_cases hp : ∀ r ∈ R, 0 < r.len
    · have hall : R.all (fun r => r.contains r.last) = true := List.all_eq_true.mpr fun r hr => by
        rw [last_eq (hp r hr)]; exact contains_ge r (by have := hp r hr; omega)
      rw [hall, last_elem R fun r hr => ⟨hR r hr, hp r hr⟩]
      rfl
    · have hall : R.all (fun r => r.contains r.last) = false := by
        cases h : R.all (fun r => r.contains r.last) with
        | false => rfl
        | true => exact absurd (fun r hr => contains_pos (List.all_eq_true.mp h r hr)) hp
      have hnil : elems R = [] := by
        cases h : elems R with
        | nil => rfl
        | cons a l => exact absurd (elems_pos R (by simp [h])) hp
      rw [hall, hnil]
      rfl
  · rw [reverse_next_eq_opt, show (elems R).reverse.getD k [] = (elems R)[(elems R).length - 1 - k] by
      simp [hk]]
    rw [bw R hR _ _ (List.getElem?_eq_getElem
      (show (elems R).length - 1 - k < (elems R).length by omega))]
    by_cases hk1 : k + 1 < (elems R).length
    · rw [ite_eq_right (show ¬((elems R).length - 1 - k = 0) by omega),
        List.getElem?_reverse (show k + 1 < (elems R).length by omega),
        show (elems R).length - 1 - k - 1 = (elems R).length - 1 - (k + 1) by omega]
    · rw [ite_eq_left (show (elems R).length - 1 - k = 0 by omega),
        List.getElem?_eq_none (show (elems R).reverse.length ≤ k + 1 by simp; omega)]

/-- The documented strict-total-order law for tuples of machine integers. -/
def TupleIntegerOrder (less : CI → CI → Bool) : Prop :=
  ∀ a b c : CI, a.length = b.length → b.length = c.length →
    less a a = false ∧ (less a b = true → less b c = true → less a c = true) ∧
      (less a b = true ∨ a = b ∨ less b a = true)

/-- Cartesian comparison preserves the integer-tuple order interface. -/
def CartesianIslessOrder : Prop :=
  ∀ tupleLess : CI → CI → Bool, TupleIntegerOrder tupleLess →
  ∀ a b c : CI, a.length = b.length → b.length = c.length →
    cartesianIsless tupleLess a a = false ∧
    (cartesianIsless tupleLess a b = true → cartesianIsless tupleLess b c = true →
      cartesianIsless tupleLess a c = true) ∧
    (cartesianIsless tupleLess a b = true ∨ a = b ∨ cartesianIsless tupleLess b a = true)

theorem cartesianIslessOrder : CartesianIslessOrder := by
  intro tupleLess law a b c hab hbc
  have ordered := law a.reverse b.reverse c.reverse (by simpa using hab) (by simpa using hbc)
  refine ⟨ordered.1, ordered.2.1, ?_⟩
  rcases ordered.2.2 with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (List.reverse_inj.mp h))
  · exact Or.inr (Or.inr h)

private theorem nodup_iff_count (l : List Int) : l.Nodup ↔ ∀ a, l.count a ≤ 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.nodup_cons, ih]
    constructor
    · rintro ⟨hb, h⟩ a
      rw [List.count_cons]
      by_cases hab : b = a
      · subst hab; rw [List.count_eq_zero_of_not_mem hb]; simp
      · have := h a
        rw [ite_eq_right (by simpa using hab)]; omega
    · intro h
      refine ⟨fun hb => ?_, fun a => ?_⟩
      · have h1 := h b
        have h2 := List.count_pos_iff.mpr hb
        rw [List.count_cons, ite_eq_left (beq_self_eq_true b)] at h1
        omega
      · have h1 := h a
        rw [List.count_cons] at h1
        split at h1 <;> omega

private theorem filter_len_succ (l : List Int) (N : Nat) :
    (l.filter fun d => decide (1 ≤ d ∧ d ≤ ((N + 1 : Nat) : Int))).length =
      (l.filter fun d => decide (1 ≤ d ∧ d ≤ (N : Int))).length + l.count ((N : Int) + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.count_cons, decide_eq_true_eq, beq_iff_eq]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

private theorem filter_length_eq_iff {α : Type} (p : α → Bool) : ∀ l : List α,
    (l.filter p).length ≤ l.length ∧ ((l.filter p).length = l.length ↔ ∀ x ∈ l, p x = true)
  | [] => by simp
  | a :: l => by
    obtain ⟨h1, h2⟩ := filter_length_eq_iff p l
    by_cases ha : p a = true
    · rw [List.filter_cons_of_pos ha, List.forall_mem_cons]
      simp only [List.length_cons, ha, true_and]
      refine ⟨by omega, ?_⟩
      rw [← h2]
      constructor <;> intro h <;> omega
    · rw [List.filter_cons_of_neg ha, List.forall_mem_cons]
      simp only [List.length_cons]
      exact ⟨by omega, fun h => by omega, fun h => absurd h.1 ha⟩

private theorem once_le (dims : List Int) : ∀ N : Nat,
    ((List.range N).map fun (i : Nat) => decide (dims.count ((i : Int) + 1) = 1)).count true ≤
      (dims.filter fun d => decide (1 ≤ d ∧ d ≤ (N : Int))).length ∧
    (((List.range N).map fun (i : Nat) => decide (dims.count ((i : Int) + 1) = 1)).count true =
      (dims.filter fun d => decide (1 ≤ d ∧ d ≤ (N : Int))).length ↔
      ∀ i < N, dims.count ((i : Int) + 1) ≤ 1)
  | 0 => by
    have h0 : (dims.filter fun d => decide (1 ≤ d ∧ d ≤ ((0 : Nat) : Int))) = [] :=
      List.filter_eq_nil_iff.mpr fun a _ => by simp only [decide_eq_true_eq]; omega
    rw [h0]; simp
  | N + 1 => by
    obtain ⟨ih1, ih2⟩ := once_le dims N
    have hA : ((List.range (N + 1)).map fun (i : Nat) =>
          decide (dims.count ((i : Int) + 1) = 1)).count true =
        ((List.range N).map fun (i : Nat) => decide (dims.count ((i : Int) + 1) = 1)).count true +
          (if dims.count ((N : Int) + 1) = 1 then 1 else 0) := by
      by_cases hc : dims.count ((N : Int) + 1) = 1 <;>
        simp [List.range_succ, List.count_append, hc]
    rw [hA, filter_len_succ]
    refine ⟨by split <;> omega, ⟨fun h i hi => ?_, fun h => ?_⟩⟩
    · rcases Nat.lt_or_ge i N with hi' | hi'
      · exact ih2.mp (by split at h <;> omega) i hi'
      · have : i = N := by omega
        subst this
        split at h <;> omega
    · have e1 := ih2.mpr (fun i hi => h i (by omega))
      have e2 := h N (by omega)
      split <;> omega

private theorem filter_value_eq_count {Z : Type} (value : Z → Int) (xs : List Z) (x : Int) :
    (xs.filter (fun d => value d == x)).length = (xs.map value).count x := by
  induction xs with
  | nil => rfl
  | cons a xs ih => by_cases h : value a = x <;> simp_all

private theorem count_eq_one_iff_contains {l : List Int} (hnd : l.Nodup) (x : Int) :
    decide (l.count x = 1) = l.contains x := by
  have hle : l.count x ≤ 1 := (nodup_iff_count l).mp hnd x
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, List.contains_iff_mem, ← List.count_pos_iff]
  omega

private theorem zipWith_ite_all_true (reverse : Rng → Rng) :
    ∀ (ranges : CIs) (flags : List Bool),
      flags.length = ranges.length → (∀ b ∈ flags, b = true) →
      List.zipWith (fun r f => if f then reverse r else r) ranges flags = ranges.map reverse
  | [], [], _, _ => rfl
  | _ :: _, [], h, _ | [], _ :: _, h, _ => by simp at h
  | r :: rs, b :: bs, hlen, hall => by
    have hb : b = true := hall b (by simp)
    subst hb
    simp [zipWith_ite_all_true reverse rs bs (Nat.succ.inj hlen) (fun b' hb' => hall b' (by simp [hb']))]

private theorem zipWith_map_decide_contains (reverse : Rng → Rng) (l : List Int) :
    ∀ (ranges : CIs) (idxs : List Nat),
      List.zipWith (fun r f => if f then reverse r else r) ranges
        (idxs.map fun (i : Nat) => l.contains ((i : Int) + 1)) =
      List.zipWith (fun r (i : Nat) => if l.contains ((i : Int) + 1) then reverse r else r) ranges idxs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | r :: rs, i :: is => by
    simp only [List.map_cons, List.zipWith_cons_cons, zipWith_map_decide_contains reverse l rs is]

def returns (result : Result A) : Bool := match result with
  | .ok _ => true
  | .error _ => false

private theorem foldl_add_ite_eq_filter_length {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (acc : Nat),
      xs.foldl (fun a x => a + if p x then 1 else 0) acc = acc + (xs.filter p).length
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.filter_cons, foldl_add_ite_eq_filter_length p xs]
    cases p x <;> simp <;> omega

private theorem foldl_bool_eq_count_true :
    ∀ (bs : List Bool) (acc : Nat),
      bs.foldl (fun a b => a + if b then 1 else 0) acc = acc + bs.count true
  | [], acc => by simp
  | b :: bs, acc => by
    simp only [List.foldl_cons, List.count_cons, foldl_bool_eq_count_true bs]
    cases b <;> simp <;> omega

/-- Full specification of `_reverse` on `CartesianIndices` across colon, single-dimension,
1D tuple, and multi-dimension overloads for any `Integer` dimension type `Z`:
multi-dimension `_reverse` succeeds with the selected axes reversed iff the dimensions are
distinct and in `1:ndims(iter)` (throwing `ArgumentError` otherwise), and single-dimension
`_reverse` reverses the selected axis iff `1 <= dim <= ndims(iter)`. -/
def ReverseDimsCheck : Prop :=
  ∀ (Z : Type) (value : Z → Int) (reverse : Rng → Rng) (ranges : CIs)
    (showDim : Z → String) (showDims : List Z → String),
    reverseCartesianAll reverse ranges = ranges.map reverse ∧
    (∀ dim : Z,
      reverseCartesianOneDimension
          (fun rs d => reverseCartesianDimension value reverse rs d (showDim := showDim)) ranges dim =
        reverseCartesianDimension value reverse ranges dim (showDim := showDim) ∧
      (¬ (1 ≤ value dim ∧ value dim ≤ ranges.length) →
        reverseCartesianDimension value reverse ranges dim (showDim := showDim) =
          .error (.argumentError ("invalid dimension " ++ showDim dim ++ " in reverse"))) ∧
      (∀ (h : 1 ≤ value dim ∧ value dim ≤ ranges.length), (ranges.length : Int) ≤ IntTy.max .i64 →
        reverseCartesianDimension value reverse ranges dim (showDim := showDim) =
          .ok (ranges.set ((value dim).toNat - 1)
            (reverse (ranges[(value dim).toNat - 1]'(by omega)))))) ∧
    (∀ dims : List Z,
      (((dims.map value).Nodup ∧ ∀ d ∈ dims, 1 ≤ value d ∧ value d ≤ ranges.length) →
        reverseCartesianDimensions value reverse ranges dims showDims =
          .ok (List.zipWith (fun r (i : Nat) =>
            if (dims.map value).contains ((i : Int) + 1) then reverse r else r)
            ranges (List.range ranges.length))) ∧
      (¬ ((dims.map value).Nodup ∧ ∀ d ∈ dims, 1 ≤ value d ∧ value d ≤ ranges.length) →
        reverseCartesianDimensions value reverse ranges dims showDims =
          .error (.argumentError ("invalid dimensions " ++ showDims dims ++ " in reverse"))))

theorem reverseDimsCheck : ReverseDimsCheck := by
  intro Z value reverse ranges showDim showDims
  refine ⟨rfl, fun dim => ⟨rfl, fun hbad => ?_, fun hgood hmax => ?_⟩, fun dims => ?_⟩
  · unfold reverseCartesianDimension
    have hnot : (!(1 ≤ value dim ∧ value dim ≤ (ranges.length : Int))) = true := by simp [hbad]
    rw [ite_eq_left hnot]; rfl
  · unfold reverseCartesianDimension
    have hmax' := le_i64Max_of_le_max hmax
    have hnot : ¬ (!(1 ≤ value dim ∧ value dim ≤ (ranges.length : Int))) = true := by simp [hgood]
    dsimp (config := { proj := false, iota := false }) only
    rw [ite_eq_right hnot]
    have hval : (int (value dim)).val = value dim := int_val (value dim) (by omega) (by omega)
    have hk : (value dim).toNat - 1 < ranges.length := by omega
    by_cases h1 : (ranges.length == 1) = true
    · rw [ite_eq_left h1]
      rcases ranges with _ | ⟨r, _ | _⟩
      · simp at h1
      · have h0 : (value dim).toNat - 1 = 0 := by simp at hgood; omega
        simp [reverseCartesianAll, h0, pure, Except.pure]
      · simp at h1
    · rw [ite_eq_right h1]
      have htup : tupleGet ranges (int (value dim)) = .ok (ranges[(value dim).toNat - 1]'hk) := by
        unfold tupleGet
        rw [hval, ite_eq_left (by omega), List.getElem?_eq_getElem hk]
      rw [htup, bind_ok]; rfl
  · let l := dims.map value
    obtain ⟨hle, heq⟩ := once_le l ranges.length
    obtain ⟨fle, feq⟩ := filter_length_eq_iff (fun d => decide (1 ≤ d ∧ d ≤ (ranges.length : Int))) l
    have flags : ((List.range ranges.length).map fun (i : Nat) =>
        (dims.foldl (fun acc d => acc + if value d == (Int.ofNat i) + 1 then 1 else 0) (0 : Nat)) == 1) =
        ((List.range ranges.length).map fun (i : Nat) => decide (l.count ((i : Int) + 1) = 1)) := by
      apply List.map_congr_left
      intro i _
      rw [foldl_add_ite_eq_filter_length, Nat.zero_add, filter_value_eq_count]
      apply Bool.eq_iff_iff.mpr
      simp [l]
    have hiff : dims.length =
        (((List.range ranges.length).map fun (i : Nat) => decide (l.count ((i : Int) + 1) = 1)).count true) ↔
        (l.Nodup ∧ ∀ d ∈ dims, 1 ≤ value d ∧ value d ≤ ranges.length) := by
      have hlen_l : l.length = dims.length := List.length_map _
      constructor
      · intro h
        have hA := heq.mp (by omega)
        have hF := feq.mp (by omega)
        have hR : ∀ x ∈ l, 1 ≤ x ∧ x ≤ (ranges.length : Int) := fun x hx => by simpa using hF x hx
        refine ⟨(nodup_iff_count l).mpr fun a => ?_, fun d hd => hR (value d) (List.mem_map_of_mem hd)⟩
        by_cases ha : a ∈ l
        · have h1 := hR a ha
          have h2 := hA (a.toNat - 1) (by omega)
          have e : ((a.toNat - 1 : Nat) : Int) + 1 = a := by omega
          rwa [e] at h2
        · rw [List.count_eq_zero_of_not_mem ha]; omega
      · rintro ⟨hnd, hR⟩
        have hR' : ∀ x ∈ l, decide (1 ≤ x ∧ x ≤ (ranges.length : Int)) = true := by
          intro x hx
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
          simpa using hR d hd
        have hF := feq.mpr hR'
        have hA := heq.mpr (fun i _ => (nodup_iff_count l).mp hnd _)
        omega
    constructor
    · intro hgood
      have hcnt : dims.length =
          (((List.range ranges.length).map fun (i : Nat) => decide (l.count ((i : Int) + 1) = 1)).count true) :=
        hiff.mpr hgood
      have hflags_contains : ((List.range ranges.length).map fun (i : Nat) =>
          decide (l.count ((i : Int) + 1) = 1)) =
          ((List.range ranges.length).map fun (i : Nat) => l.contains ((i : Int) + 1)) := by
        apply List.map_congr_left
        intro i _
        exact count_eq_one_iff_contains hgood.1 _
      unfold reverseCartesianDimensions
      dsimp (config := { proj := false, iota := false }) only
      rw [foldl_bool_eq_count_true, Nat.zero_add, flags]
      have hne : ¬ (dims.length !=
          ((List.range ranges.length).map fun (i : Nat) => decide (l.count ((i : Int) + 1) = 1)).count true) = true := by
        simp [hcnt]
      rw [ite_eq_right hne]
      by_cases hfull : (dims.length == ranges.length) = true
      · rw [ite_eq_left hfull]
        have hfull_eq : dims.length = ranges.length := beq_iff_eq.mp hfull
        have hall : ∀ b ∈ (List.range ranges.length).map (fun (i : Nat) => l.contains ((i : Int) + 1)), b = true := by
          have h1 := hcnt
          rw [hflags_contains, hfull_eq] at h1
          have hlen_m : ((List.range ranges.length).map (fun (i : Nat) => l.contains ((i : Int) + 1))).length = ranges.length := by simp
          intro b hb
          exact (List.count_eq_length.mp (by rw [hlen_m]; exact h1.symm) b hb).symm
        rw [← zipWith_map_decide_contains reverse l ranges (List.range ranges.length),
          zipWith_ite_all_true reverse ranges _ (by simp) hall]
        rfl
      · rw [ite_eq_right hfull, hflags_contains, zipWith_map_decide_contains]
        rfl
    · intro hbad
      have hcnt : dims.length ≠
          (((List.range ranges.length).map fun (i : Nat) => decide (l.count ((i : Int) + 1) = 1)).count true) :=
        fun hc => hbad (hiff.mp hc)
      unfold reverseCartesianDimensions
      dsimp (config := { proj := false, iota := false }) only
      rw [foldl_bool_eq_count_true, Nat.zero_add, flags]
      have hne : (dims.length !=
          ((List.range ranges.length).map fun (i : Nat) => decide (l.count ((i : Int) + 1) = 1)).count true) = true := by
        simp [hcnt]
      rw [ite_eq_left hne]; rfl
/-! ## Conservative overlap detection (`mightalias` and `_indicesmightoverlap`) -/

open AliasData

/-- Paired index slots either are both `CartesianIndex{n}` arrays of the same rank `n`,
hit the conservative `.other` fallback, or are scalar/range/integer-array indices. -/
def slotCompat : Idx → Idx → Prop
  | .carts n xs, .carts m ys =>
    n = m ∧ (∀ s ∈ xs, s.length = n) ∧ (∀ s' ∈ ys, s'.length = m)
  | .carts _ _, .other _ => True
  | .other _, .carts _ _ => True
  | .carts _ _, _ => False
  | _, .carts _ _ => False
  | _, _ => True

inductive SlotsCompat : List Idx → List Idx → Prop
  | nil : SlotsCompat [] []
  | cons {a b : Idx} {as bs : List Idx} :
      slotCompat a b → SlotsCompat as bs → SlotsCompat (a :: as) (b :: bs)

private theorem mem_positions_cons {p : List Int} {i : Idx} {is : List Idx} :
    p ∈ positions (i :: is) → ∃ s ∈ i.subs, ∃ q ∈ positions is, p = s ++ q := by
  intro h
  simp only [positions, List.mem_flatMap, List.mem_map] at h
  obtain ⟨q, hq, s, hs, rfl⟩ := h
  exact ⟨s, hs, q, hq, rfl⟩

private theorem subs_noncart {i : Idx} (hi : ∀ n xs, i ≠ .carts n xs)
    (ho : ∀ subs, i ≠ .other subs) {s : List Int} (hs : s ∈ i.subs) :
    ∃ k, s = [k] ∧ Elem.int k ∈ i.elems := by
  have hsub : i.subs = i.elems.filterMap (fun | .int k => some [k] | .cart _ => none) := by
    cases i with
    | carts n xs => exact absurd rfl (hi n xs)
    | other subs => exact absurd rfl (ho subs)
    | _ => rfl
  rw [hsub, List.mem_filterMap] at hs
  obtain ⟨e, he, hes⟩ := hs
  cases e with
  | int k => simp at hes; exact ⟨k, hes.symm, he⟩
  | cart _ => simp at hes

private theorem eqb_refl (x : Elem) : x.eqb x = true := by
  cases x <;> simp [Elem.eqb]

private theorem inIdx_of_mem {x : Elem} {A : Idx} (h : x ∈ A.elems) : inIdx x A = true := by
  unfold inIdx
  exact List.any_eq_true.mpr ⟨x, h, eqb_refl x⟩

private theorem mem_urange {k lo hi : Int} (h : Elem.int k ∈ (Idx.urange lo hi).elems) : lo ≤ k ∧ k ≤ hi := by
  simp only [Idx.elems, List.map_map, List.mem_map, List.mem_range, Function.comp_def, Elem.int.injEq] at h
  obtain ⟨m, hm, rfl⟩ := h
  omega

private theorem mem_scalar {k x : Int} (h : Elem.int k ∈ (Idx.scalar x).elems) : k = x := by
  simpa [Idx.elems] using h

private theorem eq_singleton_of_mem_len_one {α : Type} {xs : List α} {x : α}
    (hx : x ∈ xs) (hl : (xs.length == 1) = true) : xs = [x] := by
  rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩
  · cases hx
  · simp only [List.mem_singleton] at hx; subst hx; rfl
  · simp at hl

private theorem arr_branch_elem {e : Elem} {A B : Idx} {left right : List Idx}
    (hA : e ∈ A.elems) (hB : e ∈ B.elems) (hn : Alias.overlap left right = .ok true) :
    indicesOverlapArrays (fun i : Idx => i.elems.length) (fun i n => vectorRead i.elems n)
      inIdx (fun _ _ => Alias.overlap left right) A B left right = .ok true := by
  have hB' : inIdx e B = true := inIdx_of_mem hB
  have hA' : inIdx e A = true := inIdx_of_mem hA
  unfold indicesOverlapArrays
  dsimp only
  by_cases h1A : (A.elems.length == 1) = true
  · have hea := eq_singleton_of_mem_len_one hA h1A
    have hv : vectorRead [e] (int 1) = .ok e := vectorRead_one _
    rw [ite_eq_left h1A, hea, hv]
    simp [hB', hn, bind, Except.bind]
  · rw [ite_eq_right h1A]
    by_cases h1B : (B.elems.length == 1) = true
    · have heb := eq_singleton_of_mem_len_one hB h1B
      have hv : vectorRead [e] (int 1) = .ok e := vectorRead_one _
      rw [ite_eq_left h1B, heb, hv]
      simp [hA', hn, bind, Except.bind]
    · rw [ite_eq_right h1B]; rfl

private theorem overlap_conservative {I J : List Idx} (hcompat : SlotsCompat I J)
    {p : List Int} (hpI : p ∈ positions I) (hpJ : p ∈ positions J) :
    Alias.overlap I J = .ok true := by
  induction hcompat generalizing p with
  | nil => rfl
  | @cons a b as bs hab hrest ih =>
    obtain ⟨s, hs, q, hq, rfl⟩ := mem_positions_cons hpI
    obtain ⟨s', hs', q', hq', heq⟩ := mem_positions_cons hpJ
    cases a with
    | other _ => rfl
    | carts n xs =>
      cases b with
      | other _ => rfl
      | carts m ys =>
        rcases hab with ⟨rfl, hxs, hys⟩
        simp only [Idx.subs] at hs hs'
        have hslen : s.length = s'.length := by rw [hxs s hs, hys s' hs']
        obtain ⟨rfl, rfl⟩ := List.append_inj heq hslen
        have hn := ih hq hq'
        have hA : Elem.cart s ∈ (Idx.carts n xs).elems := by simp [Idx.elems, hs]
        have hB : Elem.cart s ∈ (Idx.carts n ys).elems := by simp [Idx.elems, hs']
        exact arr_branch_elem hA hB hn
      | _ => exact False.elim hab
    | scalar x =>
      cases b with
      | other _ => rfl
      | carts _ _ => exact False.elim hab
      | scalar y =>
        obtain ⟨k, rfl, hk⟩ := subs_noncart (by intro _ _ h; cases h) (by intro _ h; cases h) hs
        obtain ⟨k', rfl, hk'⟩ := subs_noncart (by intro _ _ h; cases h) (by intro _ h; cases h) hs'
        simp only [List.singleton_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have hx := mem_scalar hk; subst hx
        have hy := mem_scalar hk'; subst hy
        simp [Alias.overlap, indicesOverlapScalars, ih hq hq']
      | urange _ _ | srange _ _ _ | ints _ =>
        obtain ⟨k, rfl, hk⟩ := subs_noncart (by intro _ _ h; cases h) (by intro _ h; cases h) hs
        obtain ⟨k', rfl, hk'⟩ := subs_noncart (by intro _ _ h; cases h) (by intro _ h; cases h) hs'
        simp only [List.singleton_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have hx := mem_scalar hk; subst hx
        simp [Alias.overlap, indicesOverlapScalarArray, inIdx_of_mem hk', ih hq hq']
    | urange alo ahi =>
      cases b with
      | other _ => rfl
      | carts _ _ => exact False.elim hab
      | scalar y =>
        obtain ⟨k, rfl, hk⟩ := subs_noncart (by intro _ _ h; cases h) (by intro _ h; cases h) hs
        obtain ⟨k', rfl, hk'⟩ := subs_noncart (by intro _ _ h; cases h) (by intro _ h; cases h) hs'
        simp only [List.singleton_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have hy := mem_scalar hk'; subst hy
        simp [Alias.overlap, indicesOverlapArrayScalar, inIdx_of_mem hk, ih hq hq']
      | urange blo bhi =>
        obtain ⟨k, rfl, hk⟩ := subs_noncart (by intro _ _ h; cases h) (by intro _ h; cases h) hs
        obtain ⟨k', rfl, hk'⟩ := subs_noncart (by intro _ _ h; cases h) (by intro _ h; cases h) hs'
        simp only [List.singleton_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have h1 := mem_urange hk
        have h2 := mem_urange hk'
        simp only [Alias.overlap, indicesOverlapUnitRanges]
        rw [ite_eq_left (by simp; omega), ih hq hq']
      | srange _ _ _ =>
        obtain ⟨k, rfl, hk⟩ := subs_noncart (by intro _ _ h; cases h) (by intro _ h; cases h) hs
        obtain ⟨k', rfl, hk'⟩ := subs_noncart (by intro _ _ h; cases h) (by intro _ h; cases h) hs'
        simp only [List.singleton_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        simp [Alias.overlap, indicesOverlapRanges, ih hq hq', bind, Except.bind, pure, Except.pure]
        exact ⟨.int k, hk, .int k, hk', eqb_refl _⟩
      | ints _ =>
        obtain ⟨k, rfl, hk⟩ := subs_noncart (by intro _ _ h; cases h) (by intro _ h; cases h) hs
        obtain ⟨k', rfl, hk'⟩ := subs_noncart (by intro _ _ h; cases h) (by intro _ h; cases h) hs'
        simp only [List.singleton_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact arr_branch_elem hk hk' (ih hq hq')
    | srange _ _ _ =>
      cases b with
      | other _ => rfl
      | carts _ _ => exact False.elim hab
      | scalar y =>
        obtain ⟨k, rfl, hk⟩ := subs_noncart (by intro _ _ h; cases h) (by intro _ h; cases h) hs
        obtain ⟨k', rfl, hk'⟩ := subs_noncart (by intro _ _ h; cases h) (by intro _ h; cases h) hs'
        simp only [List.singleton_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have hy := mem_scalar hk'; subst hy
        simp [Alias.overlap, indicesOverlapArrayScalar, inIdx_of_mem hk, ih hq hq']
      | urange _ _ | srange _ _ _ =>
        obtain ⟨k, rfl, hk⟩ := subs_noncart (by intro _ _ h; cases h) (by intro _ h; cases h) hs
        obtain ⟨k', rfl, hk'⟩ := subs_noncart (by intro _ _ h; cases h) (by intro _ h; cases h) hs'
        simp only [List.singleton_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        simp [Alias.overlap, indicesOverlapRanges, ih hq hq', bind, Except.bind, pure, Except.pure]
        exact ⟨.int k, hk, .int k, hk', eqb_refl _⟩
      | ints _ =>
        obtain ⟨k, rfl, hk⟩ := subs_noncart (by intro _ _ h; cases h) (by intro _ h; cases h) hs
        obtain ⟨k', rfl, hk'⟩ := subs_noncart (by intro _ _ h; cases h) (by intro _ h; cases h) hs'
        simp only [List.singleton_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact arr_branch_elem hk hk' (ih hq hq')
    | ints _ =>
      cases b with
      | other _ => rfl
      | carts _ _ => exact False.elim hab
      | scalar y =>
        obtain ⟨k, rfl, hk⟩ := subs_noncart (by intro _ _ h; cases h) (by intro _ h; cases h) hs
        obtain ⟨k', rfl, hk'⟩ := subs_noncart (by intro _ _ h; cases h) (by intro _ h; cases h) hs'
        simp only [List.singleton_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have hy := mem_scalar hk'; subst hy
        simp [Alias.overlap, indicesOverlapArrayScalar, inIdx_of_mem hk, ih hq hq']
      | urange _ _ | srange _ _ _ | ints _ =>
        obtain ⟨k, rfl, hk⟩ := subs_noncart (by intro _ _ h; cases h) (by intro _ h; cases h) hs
        obtain ⟨k', rfl, hk'⟩ := subs_noncart (by intro _ _ h; cases h) (by intro _ h; cases h) hs'
        simp only [List.singleton_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact arr_branch_elem hk hk' (ih hq hq')

/-- Generic and multi-dimensional overlap and parent-matching specification:
`parentsMatchAbstract`, `parentsMatchDense`, and `parentsMatchStrided` check identity or
`elsize`/`pointer`/`size` (or `strides`) equality across arbitrary parent types; the
`_indicesmightoverlap` methods (`indicesOverlapEmpty`, `indicesOverlapLeftEmpty`,
`indicesOverlapRightEmpty`, `indicesOverlapRanges`, `indicesOverlapUnitRanges`,
`indicesOverlapScalars`, `indicesOverlapScalarArray`, `indicesOverlapArrayScalar`,
`indicesOverlapArrays`, `indicesOverlapFallback`) and `mightaliasSubarray` are conservative
across scalar, `UnitRange`, `StepRange`, scalar-array, `CartesianIndex{n}`-array, and fallback
index types over any coordinate type `Z`, and reject mismatched index-tuple lengths with
`"malformed subarray"`. -/
def OverlapConservativeNoCarts : Prop :=
  (∀ (Z Par Ptr SZ ST ID : Type) [BEq Ptr] [BEq SZ] [BEq ST]
    (val : Z → Int) (I J : List (IdxZ Z))
    (parentA parentB : Par) (idEq : Par → Par → Bool)
    (elsize : Par → I64) (ptr : Par → Ptr) (sz : Par → SZ) (st : Par → ST)
    (dataids : Par → ID) (splatIds : List Idx → ID)
    (isdisjoint : ID → ID → Bool),
    let I' := I.map (IdxZ.toIdx val)
    let J' := J.map (IdxZ.toIdx val)
    SlotsCompat I' J' →
    ∀ p, p ∈ positions I' → p ∈ positions J' →
      Alias.overlap I' J' = .ok true ∧
      (idEq parentA parentB = true →
        mightaliasSubarray Prod.fst Prod.snd (fun _ => false) (parentsMatchAbstract idEq)
          Alias.overlap dataids splatIds isdisjoint (parentA, I') (parentB, J') = .ok true) ∧
      (elsize parentA = elsize parentB → (ptr parentA == ptr parentB) = true → (sz parentA == sz parentB) = true →
        mightaliasSubarray Prod.fst Prod.snd (fun _ => false) (parentsMatchDense elsize ptr sz)
          Alias.overlap dataids splatIds isdisjoint (parentA, I') (parentB, J') = .ok true) ∧
      (elsize parentA = elsize parentB → (ptr parentA == ptr parentB) = true → (st parentA == st parentB) = true →
        mightaliasSubarray Prod.fst Prod.snd (fun _ => false) (parentsMatchStrided elsize ptr st)
          Alias.overlap dataids splatIds isdisjoint (parentA, I') (parentB, J') = .ok true)) ∧
  (∀ (V : Type) (parent : CellArray V) (I J : List Idx),
    SlotsCompat I J →
    ∀ p, p ∈ positions I → p ∈ positions J →
      Alias.overlap I J = .ok true ∧ Alias.mightalias (parent, I) (parent, J) = .ok true) ∧
  (∀ (b : Idx) (bs : List Idx),
    Alias.overlap [] (b :: bs) = .error (.errorException "malformed subarray") ∧
    Alias.overlap (b :: bs) [] = .error (.errorException "malformed subarray"))

theorem overlapConservativeNoCarts : OverlapConservativeNoCarts := by
  refine ⟨?_, fun V parent I J hcompat p hpI hpJ => ?_, fun _ _ => ⟨rfl, rfl⟩⟩
  · intro Z Par Ptr SZ ST ID _ _ _ val I J parentA parentB idEq elsize ptr sz st
      dataids splatIds isdisjoint
    dsimp only
    intro hcompat p hpI hpJ
    have hov := overlap_conservative hcompat hpI hpJ
    refine ⟨hov, fun hid => ?_, fun he hp hs => ?_, fun he hp hst => ?_⟩
    · simp [mightaliasSubarray, parentsMatchAbstract, hid, hov]
    · simp [mightaliasSubarray, parentsMatchDense, he, hp, hs, hov]
    · simp [mightaliasSubarray, parentsMatchStrided, he, hp, hst, hov]
  · have hov := overlap_conservative hcompat hpI hpJ
    exact ⟨hov, by simp [Alias.mightalias, mightaliasSubarray, parentsMatchAbstract, hov]⟩
/-! ## `diff` on vectors, ranges, and multidimensional arrays -/

private theorem unitRange_len_of_lt (n : Nat) (hn : (n : Int) ≤ IntTy.max .i64) :
    (unitRange (int 1) (int n)).len = n ∧
    (unitRange (int 1) (int n - int 1)).len = n - 1 ∧
    (unitRange (int 2) (int n)).len = n - 1 ∧
    (unitRange (int 1) (int n)).last = int n := by
  have hn62 : (n : Int) ≤ I64Max := le_i64Max_of_le_max hn
  have h1 : (int 1).val = 1 := int_one
  have h2 : (int 2).val = 2 := int_two
  have hn' : (int n).val = (n : Int) := int_val n (by omega) (by omega)
  have hm1 : (int n - int 1).val = (n : Int) - 1 := by
    change wrapInt .i64 ((int n).val - (int 1).val) = (n : Int) - 1
    rw [hn', h1]
    exact wrapInt_of_inRange .i64 _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)
  have hlen1 : (unitRange (int 1) (int n)).len = n := by
    simp only [unitRange, hn', h1]; omega
  refine ⟨hlen1, ?_, ?_, ?_⟩
  · simp only [unitRange, hm1, h1]; omega
  · simp only [unitRange, hn', h2]; omega
  · unfold Rng.last Rng.elem
    apply congrArg (JInt.wrap .i64)
    have hst : (unitRange (int 1) (int n)).start = int 1 := rfl
    have hsp : (unitRange (int 1) (int n)).step = int 1 := rfl
    rw [hlen1, hst, hsp, h1]
    omega

/-- `diff(A; dims)` has the size of `A` with `size(A, dims)` reduced by one (not below zero),
and throws `ArgumentError` for `dims` outside `1:ndims(A)`, for any `Integer` dimension type `Z`. -/
def DiffSize : Prop :=
  ∀ (Z : Type) (value : Z → Int) (showDims : Z → String) (sz : List Nat) (dims : Z),
    (∀ n ∈ sz, (n : Int) ≤ IntTy.max .i64) →
    diffArray (fun _ => .ok ())
      (fun sz : List Nat => sz.map (fun (n : Nat) => unitRange (int 1) (int n)))
      Rng.last unitRange id
      (fun _ rs => .ok (cartesianIndicesSize (fun r => int r.len) rs))
      (fun r1 r0 => if r1 == r0 then .ok r1 else .error .dimensionMismatch)
      value showDims sz.length sz dims =
      if 1 ≤ value dims ∧ value dims ≤ sz.length then
        .ok ((sz.set ((value dims).toNat - 1) (sz.getD ((value dims).toNat - 1) 0 - 1)).map
          (fun (n : Nat) => int n))
      else .error (.argumentError ("dimension " ++ showDims dims ++ " out of range (1:" ++ toString sz.length ++ ")"))

theorem diffSize_proven : DiffSize := by
  intro Z value showDims sz d_arg hsz
  let dims := value d_arg
  change diffArray (fun _ => .ok ())
      (fun sz : List Nat => sz.map (fun (n : Nat) => unitRange (int 1) (int n)))
      Rng.last unitRange id
      (fun _ rs => .ok (cartesianIndicesSize (fun r => int r.len) rs))
      (fun r1 r0 => if r1 == r0 then .ok r1 else .error .dimensionMismatch)
      id (fun _ => showDims d_arg) sz.length sz dims =
      if 1 ≤ dims ∧ dims ≤ sz.length then
        .ok ((sz.set (dims.toNat - 1) (sz.getD (dims.toNat - 1) 0 - 1)).map
          (fun (n : Nat) => int n))
      else .error (.argumentError ("dimension " ++ showDims d_arg ++ " out of range (1:" ++ toString sz.length ++ ")"))
  unfold diffArray
  dsimp only [id_eq, bind, Except.bind, pure, Except.pure]
  by_cases h : 1 ≤ dims ∧ dims ≤ (sz.length : Int)
  · rw [ite_eq_left h]
    have hnot : (!(1 ≤ dims ∧ dims ≤ (sz.length : Int))) = false := by simp [h]
    rw [ite_eq_right (by rw [hnot]; decide)]
    let target : CI := (sz.set (dims.toNat - 1) (sz.getD (dims.toNat - 1) 0 - 1)).map (fun (n : Nat) => int n)
    have hr0 : cartesianIndicesSize (fun r => int r.len)
        (List.map (fun (range, i) =>
          if (Int.ofNat i) + 1 == dims then unitRange (int 1) (range.last - int 1) else range)
          (sz.map (fun (n : Nat) => unitRange (int 1) (int n))).zipIdx) = target := by
      apply List.ext_getElem
      · simp [cartesianIndicesSize, target]
      · intro k hk1 hk2
        have hk : k < sz.length := by simpa [cartesianIndicesSize] using hk1
        have hlen := unitRange_len_of_lt sz[k] (hsz sz[k] (List.getElem_mem hk))
        simp only [cartesianIndicesSize, List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
          target, List.getElem_set, List.getD_eq_getElem?_getD]
        by_cases hd : (k : Int) + 1 = dims
        · have hd' : dims.toNat - 1 = k := by omega
          simp [hd, hd', List.getElem?_eq_getElem hk, hlen.2.2.2, hlen.2.1]
        · have hd' : dims.toNat - 1 ≠ k := by omega
          simp [hd, hd', hlen.1]
    have hr1 : cartesianIndicesSize (fun r => int r.len)
        (List.map (fun (range, i) =>
          if (Int.ofNat i) + 1 == dims then unitRange (int 2) range.last else range)
          (sz.map (fun (n : Nat) => unitRange (int 1) (int n))).zipIdx) = target := by
      apply List.ext_getElem
      · simp [cartesianIndicesSize, target]
      · intro k hk1 hk2
        have hk : k < sz.length := by simpa [cartesianIndicesSize] using hk1
        have hlen := unitRange_len_of_lt sz[k] (hsz sz[k] (List.getElem_mem hk))
        simp only [cartesianIndicesSize, List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
          target, List.getElem_set, List.getD_eq_getElem?_getD]
        by_cases hd : (k : Int) + 1 = dims
        · have hd' : dims.toNat - 1 = k := by omega
          simp [hd, hd', List.getElem?_eq_getElem hk, hlen.2.2.2, hlen.2.2.1]
        · have hd' : dims.toNat - 1 ≠ k := by omega
          simp [hd, hd', hlen.1]
    rw [hr1, hr0]
    simp only [beq_self_eq_true, ↓reduceIte]
    rfl
  · rw [ite_eq_right h]
    have hnot : (!(1 ≤ dims ∧ dims ≤ (sz.length : Int))) = true := by simp [h]
    rw [ite_eq_left hnot]
    rfl

private theorem vectorRead_getElem {α : Type} (v : List α) (hn : (v.length : Int) ≤ IntTy.max .i64)
    (k : Nat) (hk : k < v.length) : vectorRead v (int ((k + 1 : Nat) : Int)) = .ok (v[k]'hk) := by
  have hn62 : (v.length : Int) ≤ I64Max := le_i64Max_of_le_max hn
  have hv : (int ((k + 1 : Nat) : Int)).val = (k : Int) + 1 := by
    rw [int_val ((k + 1 : Nat) : Int) (by omega) (by omega)]; omega
  unfold vectorRead JuliaLean.base.array.vectorGet
  rw [hv, ite_eq_left (by omega), show ((k : Int) + 1 - 1).toNat = k by omega,
    List.getElem?_eq_getElem hk]
  rfl

private theorem mapM_range_eq {α β : Type} (m : Nat) (f : Nat → α) (g : α → Result β) (h : Nat → β)
    (hfg : ∀ k < m, g (f k) = .ok (h k)) :
    ((List.range m).map f).mapM g = .ok ((List.range m).map h) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [List.range_succ, ih (fun k hk => hfg k (by omega)), hfg m (by omega),
      bind, Except.bind, pure, Except.pure]

private theorem zipWith_map_range {α β γ : Type} (m : Nat) (f : α → β → γ) (g1 : Nat → α) (g2 : Nat → β) :
    List.zipWith f ((List.range m).map g1) ((List.range m).map g2) =
      (List.range m).map (fun k => f (g1 k) (g2 k)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [List.range_succ, List.zipWith_append, ih]

/-- `diff(v)` on a vector or range has `length(v) - 1` entries (`0` for empty `v`) equal to
`v[i+1] - v[i]` in the element type `JInt t`, and `diff(r; dims)` accepts `dims == 1` and
throws `ArgumentError` for `dims != 1` across any `Integer` dimension type `Z`. -/
def ArrayDiffSpec : Prop :=
  ∀ (t : IntTy) (Z : Type) (value : Z → Int) (showDims : Z → String) (v : List (JInt t)),
    (v.length : Int) ≤ IntTy.max .i64 →
    (∃ out,
      diffVector (diffArray (fun _ => .ok ()) (fun xs => [unitRange (int 1) (int xs.length)])
        Rng.last unitRange id vectorSlice
        (fun hi lo => if hi.length == lo.length then .ok (List.zipWith JuliaLean.base.int.sub hi lo)
                      else .error .dimensionMismatch)
        (fun d : I64 => d.val) (fun d : I64 => toString d.val) 1) v = .ok out ∧
      (∀ dims : Z, value dims = 1 →
        diffRange value showDims (fun _ => int 1) (fun xs => int xs.length) vectorRead
          (fun a b => .ok (JuliaLean.base.int.sub a b)) (fun lo hi => (unitRange lo hi).elems) v dims = .ok out) ∧
      out.length = v.length - 1 ∧
      ∀ k (hk : k + 1 < v.length),
        out[k]? = some (JInt.wrap t (v[k + 1].val - v[k].val))) ∧
    ∀ dims : Z, value dims ≠ 1 →
      diffRange value showDims (fun _ => int 1) (fun xs => int xs.length) vectorRead
        (fun a b => .ok (JuliaLean.base.int.sub a b)) (fun lo hi => (unitRange lo hi).elems) v dims =
          .error (.argumentError ("dimension " ++ showDims dims ++ " out of range (1:1)"))
private def zeroElem (t : IntTy) : JInt t := JInt.lit t 0

private def diffOut {t : IntTy} (v : List (JInt t)) : List (JInt t) :=
  (List.range (v.length - 1)).map fun k =>
    JuliaLean.base.int.sub (v.getD (k + 1) (zeroElem t)) (v.getD k (zeroElem t))

private theorem helem0_eq (hi : I64) (k : Nat) :
    JInt.wrap .i64 ((unitRange (int 1) hi).elem k) = int ((k + 1 : Nat) : Int) := by
  unfold Rng.elem
  apply congrArg (JInt.wrap .i64)
  have hst : (unitRange (int 1) hi).start = int 1 := rfl
  have hsp : (unitRange (int 1) hi).step = int 1 := rfl
  rw [hst, hsp, int_one]; omega

private theorem helem2_eq (hi : I64) (k : Nat) :
    JInt.wrap .i64 ((unitRange (int 2) hi).elem k) = int (((k + 1) + 1 : Nat) : Int) := by
  unfold Rng.elem
  apply congrArg (JInt.wrap .i64)
  have hst : (unitRange (int 2) hi).start = int 2 := rfl
  have hsp : (unitRange (int 2) hi).step = int 1 := rfl
  rw [hst, hsp, int_two, int_one]; omega

private theorem hr0_slice_eq {t : IntTy} (v : List (JInt t)) (hn : (v.length : Int) ≤ IntTy.max .i64) :
    ((unitRange (int 1) (int v.length - int 1)).elems).mapM (vectorRead v) =
      .ok ((List.range (v.length - 1)).map (fun k => v.getD k (zeroElem t))) := by
  have hlen := unitRange_len_of_lt v.length hn
  unfold Rng.elems
  rw [hlen.2.1]
  apply mapM_range_eq
  intro k hk
  have hk' : k < v.length := by omega
  rw [helem0_eq, vectorRead_getElem v hn k hk',
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]

private theorem hr1_slice_eq {t : IntTy} (v : List (JInt t)) (hn : (v.length : Int) ≤ IntTy.max .i64) :
    ((unitRange (int 2) (int v.length)).elems).mapM (vectorRead v) =
      .ok ((List.range (v.length - 1)).map (fun k => v.getD (k + 1) (zeroElem t))) := by
  have hlen := unitRange_len_of_lt v.length hn
  unfold Rng.elems
  rw [hlen.2.2.1]
  apply mapM_range_eq
  intro k hk
  have hk' : k + 1 < v.length := by omega
  rw [helem2_eq, vectorRead_getElem v hn (k + 1) hk',
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]


private theorem diffArray_hcond (dims : I64) (hdims : dims.val = 1) :
    ¬ (!(decide (1 ≤ dims.val ∧ dims.val ≤ ((1 : Nat) : Int)))) = true := by
  rw [hdims]; decide

private theorem diffArray_heq1 (dims : I64) (hdims : dims.val = 1) :
    ((Int.ofNat 0) + 1 == dims.val) = true := by
  rw [hdims]; rfl

private theorem rangeDiff_hcond {Z : Type} (value : Z → Int) (dims : Z) (hdims : value dims = 1) :
    ¬ (value dims != 1) = true := by
  rw [hdims]; decide

private theorem helem1_eq (n : Nat) (hn : (n : Int) ≤ IntTy.max .i64) (k : Nat) (hk : k < n - 1) :
    int ((k + 1 : Nat) : Int) + int 1 = int (((k + 1) + 1 : Nat) : Int) := by
  have hn62 : (n : Int) ≤ I64Max := le_i64Max_of_le_max hn
  apply congrArg (JInt.wrap .i64)
  rw [int_val ((k + 1 : Nat) : Int) (by omega) (by omega), int_one]
  omega

private theorem vectorSlice_r1 {t : IntTy} (v : List (JInt t)) (hn : (v.length : Int) ≤ IntTy.max .i64)
    (dims : I64) (hdims : dims.val = 1) :
    vectorSlice v (List.map (fun (range, i) =>
      if (Int.ofNat i) + 1 == dims.val then unitRange (int 2) range.last else range)
      [unitRange (int 1) (int v.length)].zipIdx) =
      .ok ((List.range (v.length - 1)).map (fun k => v.getD (k + 1) (zeroElem t))) := by
  have hlen := unitRange_len_of_lt v.length hn
  have hzip : [unitRange (int 1) (int v.length)].zipIdx = [(unitRange (int 1) (int v.length), 0)] := rfl
  have htup1 : tupleGet [unitRange (int 2) (int v.length)] (int 1) = .ok (unitRange (int 2) (int v.length)) :=
    tupleGet_one _ []
  unfold vectorSlice
  simp only [hzip, List.map, diffArray_heq1 dims hdims, hlen.2.2.2, ite_true]
  rw [htup1, bind_ok, hr1_slice_eq v hn]

private theorem vectorSlice_r0 {t : IntTy} (v : List (JInt t)) (hn : (v.length : Int) ≤ IntTy.max .i64)
    (dims : I64) (hdims : dims.val = 1) :
    vectorSlice v (List.map (fun (range, i) =>
      if (Int.ofNat i) + 1 == dims.val then unitRange (int 1) (range.last - int 1) else range)
      [unitRange (int 1) (int v.length)].zipIdx) =
      .ok ((List.range (v.length - 1)).map (fun k => v.getD k (zeroElem t))) := by
  have hlen := unitRange_len_of_lt v.length hn
  have hzip : [unitRange (int 1) (int v.length)].zipIdx = [(unitRange (int 1) (int v.length), 0)] := rfl
  have htup0 : tupleGet [unitRange (int 1) (int v.length - int 1)] (int 1) = .ok (unitRange (int 1) (int v.length - int 1)) :=
    tupleGet_one _ []
  unfold vectorSlice
  simp only [hzip, List.map, diffArray_heq1 dims hdims, hlen.2.2.2, ite_true]
  rw [htup0, bind_ok, hr0_slice_eq v hn]

private theorem diffArray_vector_eq {t : IntTy} (v : List (JInt t)) (hn : (v.length : Int) ≤ IntTy.max .i64)
    (dims : I64) (hdims : dims.val = 1) :
    diffArray (fun _ => .ok ()) (fun xs : List (JInt t) => [unitRange (int 1) (int xs.length)])
      Rng.last unitRange id vectorSlice
      (fun hi lo => if hi.length == lo.length then .ok (List.zipWith JuliaLean.base.int.sub hi lo)
                    else .error .dimensionMismatch)
      (fun d : I64 => d.val) (fun d : I64 => toString d.val) 1 v dims = .ok (diffOut v) := by
  unfold diffArray
  rw [bind_ok, ite_eq_right (diffArray_hcond dims hdims)]
  dsimp (config := { proj := false, iota := false }) only [id_eq]
  rw [vectorSlice_r1 v hn dims hdims, bind_ok,
    vectorSlice_r0 v hn dims hdims, bind_ok, zipWith_map_range]
  have hlen_eq : (List.map (fun k => v.getD (k + 1) (zeroElem t)) (List.range (v.length - 1))).length ==
      (List.map (fun k => v.getD k (zeroElem t)) (List.range (v.length - 1))).length := by
    simp only [List.length_map, List.length_range, beq_self_eq_true]
  rw [ite_eq_left hlen_eq]
  rfl

private theorem vectorDiff_eq {t : IntTy} (v : List (JInt t)) (hn : (v.length : Int) ≤ IntTy.max .i64) :
    vectorDiff v = .ok (diffOut v) :=
  diffArray_vector_eq v hn (int 1) int_one

private theorem rangeDiff_eq_of_val {t : IntTy} {Z : Type} (value : Z → Int) (showDims : Z → String)
    (v : List (JInt t)) (hn : (v.length : Int) ≤ IntTy.max .i64)
    (dims : Z) (hdims : value dims = 1) :
    rangeDiff value showDims v dims = .ok (diffOut v) := by
  have hlen := unitRange_len_of_lt v.length hn
  unfold rangeDiff diffRange diffOut
  rw [ite_eq_right (rangeDiff_hcond value dims hdims)]
  dsimp (config := { proj := false, iota := false }) only
  unfold Rng.elems
  rw [hlen.2.1]
  apply mapM_range_eq
  intro k hk
  have hk0 : k < v.length := by omega
  have hk1 : k + 1 < v.length := by omega
  rw [helem0_eq, helem1_eq v.length hn k hk, vectorRead_getElem v hn (k + 1) hk1, bind_ok,
    vectorRead_getElem v hn k hk0, bind_ok,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk0,
    Option.getD_some, Option.getD_some]

private theorem diffOut_getElem? {t : IntTy} (v : List (JInt t)) (k : Nat) (hk : k + 1 < v.length) :
    (diffOut v)[k]? = some (JuliaLean.base.int.sub (v[k + 1]'hk) (v[k]'(by omega))) := by
  unfold diffOut
  have hk' : k < v.length - 1 := by omega
  have hk0 : k < v.length := by omega
  rw [List.getElem?_map, List.getElem?_range hk', Option.map_some,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk0,
    Option.getD_some, Option.getD_some]

theorem arrayDiffSpec : ArrayDiffSpec := by
  intro t Z value showDims v hn
  refine ⟨⟨diffOut v, vectorDiff_eq v hn, fun dims hdims => rangeDiff_eq_of_val value showDims v hn dims hdims,
    by simp [diffOut], fun k hk => ?_⟩, fun dims hdims => ?_⟩
  · rw [diffOut_getElem? v k hk]
    apply congrArg some
    apply Subtype.ext
    exact sub_int_val (v[k + 1]'hk) (v[k]'(by omega))
  · unfold diffRange
    dsimp only [bind, Except.bind, pure, Except.pure]
    have hne : (value dims != 1) = true := by simp [hdims]
    rw [ite_eq_left hne]; rfl

/-! ## `circshift!` and `circcopy!` on `GridArray` -/

local notation "Bnd" => (9223372036854775807 : Int)

private theorem int_zero : (int 0).val = 0 := int_val 0 (by omega) (by omega)

private theorem unitRange_start_val (lo hi : Int) (h1 : I64Min ≤ lo) (h2 : lo ≤ I64Max) :
    (unitRange (int lo) (int hi)).start.val = lo := int_val lo h1 h2

private theorem unitRange_step_val (lo hi : Int) : (unitRange (int lo) (int hi)).step.val = 1 := int_one

private theorem unitRange_len_eq (lo hi : Int)
    (h1 : I64Min ≤ lo) (h2 : lo ≤ I64Max) (h3 : I64Min ≤ hi) (h4 : hi ≤ I64Max) :
    (unitRange (int lo) (int hi)).len = (hi - lo + 1).toNat := by
  unfold unitRange
  rw [int_val lo h1 h2, int_val hi h3 h4]

private theorem unitRange_elem_eq (lo hi k : Int) (h1 : I64Min ≤ lo) (h2 : lo ≤ I64Max) :
    (unitRange (int lo) (int hi)).elem k = lo + k := by
  unfold Rng.elem
  rw [unitRange_start_val lo hi h1 h2, unitRange_step_val, Int.mul_one]

private theorem unitRange_last_eq (lo hi : Int) (h1 : I64Min ≤ lo) (hle : lo ≤ hi) (h4 : hi ≤ I64Max) :
    (unitRange (int lo) (int hi)).last = int hi := by
  unfold Rng.last
  apply congrArg (JInt.wrap .i64)
  rw [unitRange_elem_eq lo hi _ h1 (by omega), unitRange_len_eq lo hi h1 (by omega) (by omega) h4]
  omega

private theorem unitRange_contains_iff (lo hi : Int) (x : I64)
    (h1 : I64Min ≤ lo) (h2 : lo ≤ I64Max) (h3 : I64Min ≤ hi) (h4 : hi ≤ I64Max) :
    (unitRange (int lo) (int hi)).contains x = true ↔ lo ≤ x.val ∧ x.val ≤ hi := by
  unfold Rng.contains Rng.elems
  rw [List.contains_iff_mem, List.mem_map, unitRange_len_eq lo hi h1 h2 h3 h4]
  constructor
  · rintro ⟨k, hk, hkx⟩
    rw [List.mem_range] at hk
    rw [unitRange_elem_eq lo hi k h1 h2] at hkx
    have hval : (JInt.wrap .i64 (lo + (k : Int))).val = lo + k := int_val _ (by omega) (by omega)
    have hx : x.val = lo + k := by rw [← hkx, hval]
    omega
  · rintro ⟨hx1, hx2⟩
    refine ⟨(x.val - lo).toNat, ?_, ?_⟩
    · rw [List.mem_range]; omega
    · rw [unitRange_elem_eq lo hi _ h1 h2]
      apply Subtype.ext
      change wrapInt .i64 (lo + ↑(x.val - lo).toNat) = x.val
      rw [show lo + ↑(x.val - lo).toNat = x.val by omega]
      exact wrapInt_of_inRange .i64 x.val x.property

private def inRegion (ranges : CIs) (J : CI) : Bool :=
  J.length == ranges.length && cartesianIndicesContains J ranges

private theorem inRegion_nil_nil : inRegion [] [] = true := rfl
private theorem inRegion_nil_cons (j : I64) (js : CI) : inRegion [] (j :: js) = false := rfl
private theorem inRegion_cons_nil (r : Rng) (rs : CIs) : inRegion (r :: rs) [] = false := rfl

private theorem inRegion_cons (r : Rng) (rs : CIs) (j : I64) (js : CI) :
    inRegion (r :: rs) (j :: js) = (r.contains j && inRegion rs js) := by
  have hlen : ((j :: js).length == (r :: rs).length) = (js.length == rs.length) := by simp
  unfold inRegion cartesianIndicesContains
  rw [hlen, List.zipWith_cons_cons, List.all_cons, id_eq]
  cases js.length == rs.length <;> cases r.contains j <;>
    cases (List.zipWith (fun i r => r.contains i) js rs).all id <;> rfl

private theorem inRegion_split (rd1 rd2 ind1 : Rng)
    (hcov : ∀ j : I64, (rd1.contains j || rd2.contains j) = ind1.contains j) :
    ∀ (rdest ti : CIs) (J : CI),
      (inRegion (rdest ++ rd1 :: ti) J || inRegion (rdest ++ rd2 :: ti) J) =
        inRegion (rdest ++ ind1 :: ti) J
  | [], ti, [] => rfl
  | [], ti, j :: js => by
    simp only [List.nil_append, inRegion_cons, ← hcov j]
    cases rd1.contains j <;> cases rd2.contains j <;> cases inRegion ti js <;> rfl
  | r :: rs, ti, [] => rfl
  | r :: rs, ti, j :: js => by
    simp only [List.cons_append, inRegion_cons, ← inRegion_split rd1 rd2 ind1 hcov rs ti js]
    cases r.contains j <;> rfl

private theorem mem_columnMajor_iff_inRegion : ∀ (ranges : CIs) (I : CI),
    I ∈ columnMajor (ranges.map Rng.elems) ↔ inRegion ranges I = true
  | [], [] => by simp [columnMajor, inRegion_nil_nil]
  | [], j :: js => by simp [columnMajor, inRegion_nil_cons]
  | r :: rs, [] => by simp [columnMajor, inRegion_cons_nil]
  | r :: rs, j :: js => by
    simp only [List.map_cons, columnMajor, List.mem_flatMap, List.mem_map, inRegion_cons,
      Bool.and_eq_true]
    have hj_iff : j ∈ r.elems ↔ r.contains j = true := List.contains_iff_mem.symm
    constructor
    · rintro ⟨t, ht, x, hx, hcons⟩
      injection hcons with hj ht'
      subst hj ht'
      exact ⟨hj_iff.mp hx, (mem_columnMajor_iff_inRegion rs t).mp ht⟩
    · rintro ⟨hj, hjs⟩
      exact ⟨js, (mem_columnMajor_iff_inRegion rs js).mpr hjs, j, hj_iff.mpr hj, rfl⟩

private theorem inRegion_of_any_empty : ∀ (ranges : CIs) (J : CI),
    ranges.any (·.len == 0) = true → inRegion ranges J = false
  | [], _, h => by simp at h
  | _ :: _, [], _ => rfl
  | r :: rs, j :: js, h => by
    rw [inRegion_cons]
    simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h0 | h0
    · have hc : r.contains j = false := by
        cases hc' : r.contains j with
        | false => rfl
        | true => have := contains_pos hc'; omega
      rw [hc]; rfl
    · rw [inRegion_of_any_empty rs js h0, Bool.and_false]

private def regionPoint1 (r : Rng) (i : I64) : I64 :=
  JInt.wrap .i64 (r.elem (i.val - 1).toNat)

private def regionPoint (ranges : CIs) (I : CI) : CI :=
  List.zipWith regionPoint1 ranges I

private theorem vectorRead_regionPoint1 (r : Rng) (hr : (r.len : Int) ≤ Bnd) (i : I64)
    (hi : (unitRange (int 1) (int r.len)).contains i = true) :
    vectorRead r.elems i = .ok (regionPoint1 r i) := by
  rw [unitRange_contains_iff 1 r.len i (by omega) (by omega) (by omega) (by omega)] at hi
  have hk : (i.val - 1).toNat < r.elems.length := by simp [Rng.elems]; omega
  have hr2 : (r.elems.length : Int) ≤ IntTy.max .i64 := by
    simp only [Rng.elems, List.length_map, List.length_range, IntTy.max, IntTy.signed, IntTy.bits]
    omega
  have hi_eq : i = int (((i.val - 1).toNat + 1 : Nat) : Int) := by
    apply Subtype.ext
    rw [int_val _ (by omega) (by omega)]
    omega
  conv => lhs; rw [hi_eq]
  rw [vectorRead_getElem r.elems hr2 (i.val - 1).toNat hk]
  simp [Rng.elems, regionPoint1]

private theorem map_regionPoint1_elems (r : Rng) (hr : (r.len : Int) ≤ Bnd) :
    ((unitRange (int 1) (int r.len)).elems).map (regionPoint1 r) = r.elems := by
  have hr2 : (r.len : Int) ≤ IntTy.max .i64 := by
    simp only [IntTy.max, IntTy.signed, IntTy.bits]; omega
  have hlen := (unitRange_len_of_lt r.len hr2).1
  unfold Rng.elems
  rw [hlen, List.map_map]
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  simp only [Function.comp_apply, helem0_eq, regionPoint1]
  have hv : (int ((k + 1 : Nat) : Int)).val = (k : Int) + 1 := by
    rw [int_val ((k + 1 : Nat) : Int) (by omega) (by omega)]; omega
  rw [show ((int ((k + 1 : Nat) : Int)).val - 1).toNat = k by rw [hv]; omega]

private theorem mapTupleM_regionPoint (ranges : CIs) : ∀ (I : CI),
    (∀ r ∈ ranges, (r.len : Int) ≤ Bnd) →
    inRegion (regionIndexAxes ranges) I = true →
    mapTupleM (fun range i => vectorRead range.elems i) ranges I = .ok (regionPoint ranges I) := by
  induction ranges with
  | nil =>
    intro I _ h
    cases I with
    | nil => rfl
    | cons _ _ => simp [regionIndexAxes, cartesianIndicesAxes, inRegion_nil_cons] at h
  | cons r rs ih =>
    intro I hb h
    cases I with
    | nil => simp [regionIndexAxes, cartesianIndicesAxes, inRegion_cons_nil] at h
    | cons i is =>
      simp only [regionIndexAxes, cartesianIndicesAxes, List.map_cons, inRegion_cons, Bool.and_eq_true] at h
      have hr : (r.len : Int) ≤ Bnd := hb r (by simp)
      have hrs : ∀ r' ∈ rs, (r'.len : Int) ≤ Bnd := fun r' hr' => hb r' (by simp [hr'])
      simp only [mapTupleM, regionPoint, List.zipWith_cons_cons]
      rw [vectorRead_regionPoint1 r hr i h.1, bind_ok, ih is hrs h.2, bind_ok]
      rfl

private theorem regionGet_eq_regionPoint (ranges : CIs) (hb : ∀ r ∈ ranges, (r.len : Int) ≤ Bnd)
    (I : CI) (hI : I ∈ columnMajor ((regionIndexAxes ranges).map Rng.elems)) :
    regionGet ranges I = .ok (regionPoint ranges I) := by
  have hin : inRegion (regionIndexAxes ranges) I = true :=
    (mem_columnMajor_iff_inRegion (regionIndexAxes ranges) I).mp hI
  have hcheck : (I.length == ranges.length && cartesianIndicesContains I (regionIndexAxes ranges)) = true := by
    simpa [inRegion, regionIndexAxes, cartesianIndicesAxes] using hin
  unfold regionGet cartesianIndicesGetindex
  dsimp (config := { proj := false, iota := false }) only
  rw [ite_eq_left hcheck, bind_ok, mapTupleM_regionPoint ranges I hb hin]

private theorem map_regionPoint_columnMajor : ∀ (ranges : CIs),
    (∀ r ∈ ranges, (r.len : Int) ≤ Bnd) →
    (columnMajor ((regionIndexAxes ranges).map Rng.elems)).map (regionPoint ranges) =
      columnMajor (ranges.map Rng.elems)
  | [], _ => rfl
  | r :: rs, hb => by
    unfold regionIndexAxes cartesianIndicesAxes
    simp only [List.map_cons, columnMajor, List.map_flatMap]
    rw [← map_regionPoint_columnMajor rs (fun r' hr' => hb r' (by simp [hr'])), List.flatMap_map]
    apply congrArg (List.flatMap · (columnMajor (List.map Rng.elems (regionIndexAxes rs))))
    funext t
    rw [List.map_map, ← map_regionPoint1_elems r (hb r (by simp)), List.map_map]
    rfl

private theorem sub_self_i64 (x : I64) : x - x = int 0 := by
  apply congrArg (JInt.wrap .i64); omega

private theorem add_int_zero (x : I64) : x + int 0 = x := by
  apply Subtype.ext
  change wrapInt .i64 (x.val + (int 0).val) = x.val
  rw [int_zero, Int.add_zero]
  exact wrapInt_of_inRange .i64 x.val x.property

private theorem cartesianAdd_sub_self (I : CI) : ∀ (F : CI),
    I.length = F.length → cartesianAdd I (cartesianSub F F) = I := by
  induction I with
  | nil =>
    intro F h
    cases F with
    | nil => rfl
    | cons _ _ => simp at h
  | cons i is ih =>
    intro F h
    cases F with
    | nil => simp at h
    | cons f fs =>
      simp only [cartesianSub, cartesianAdd, List.zipWith_cons_cons, sub_self_i64, add_int_zero]
      exact congrArg (i :: ·) (ih fs (Nat.succ.inj h))

private theorem regionIndexAxes_eq_of_len_eq : ∀ (Rd Rs : CIs),
    Rd.map Rng.len = Rs.map Rng.len → regionIndexAxes Rd = regionIndexAxes Rs
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | rd :: rds, rs :: rss, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := regionIndexAxes_eq_of_len_eq rds rss h.2
    unfold regionIndexAxes cartesianIndicesAxes at ih ⊢
    simp only [List.map_cons, h.1, ih]

private theorem forIn_copy_grid {VD VS : Type} (conv : VS → VD) (Rdest Rsrc : CIs) (delta : CI)
    (src : GridArray VS) (srcFn : CI → VS) (mapIdx : CI → CI) (xs : List CI)
    (hstep : ∀ I ∈ xs, ∃ K,
      regionGet Rsrc I = .ok K ∧
      regionGet Rdest (cartesianAdd I delta) = .ok (mapIdx I) ∧
      src.cells K = some (srcFn (mapIdx I)))
    (dest : GridArray VD) :
    ∃ out : GridArray VD,
      (do
        let mut d := dest
        for I in xs do
          let value ← GridArray.get src (← regionGet Rsrc I)
          d ← GridArray.set d (conv value) (← regionGet Rdest (cartesianAdd I delta))
        return d) = .ok out ∧
      out.identity = dest.identity ∧
      out.axes = dest.axes ∧
      ∀ J : CI, out.cells J =
        if J ∈ xs.map mapIdx then some (conv (srcFn J)) else dest.cells J := by
  induction xs generalizing dest with
  | nil =>
    exact ⟨dest, rfl, rfl, rfl, fun J => by simp⟩
  | cons I rest ih =>
    obtain ⟨K, hKs, hJd, hcell⟩ := hstep I (by simp)
    have hget : GridArray.get src K = .ok (srcFn (mapIdx I)) := by
      unfold GridArray.get; rw [hcell]
    let dest1 : GridArray VD :=
      { dest with cells := fun j => if j == mapIdx I then some (conv (srcFn (mapIdx I))) else dest.cells j }
    obtain ⟨out, hout, hid, hax, hcells⟩ :=
      ih (fun I' hI' => hstep I' (by simp [hI'])) dest1
    refine ⟨out, ?_, hid, hax, fun J => ?_⟩
    · simp only [List.forIn_cons, hKs, bind_ok, hget, hJd, GridArray.set]
      exact hout
    · rw [hcells J]
      simp only [dest1, List.map_cons, List.mem_cons]
      by_cases hmem : J ∈ rest.map mapIdx
      · simp [hmem]
      · by_cases heq : J = mapIdx I
        · subst heq; simp [hmem]
        · simp [hmem, heq]

private structure DimSpec where
  ad : Int
  as_ : Int
  l : Nat
  f : Int → Int

private def SubBlockOK (p : DimSpec) (rd rs : Rng) : Prop :=
  ∃ d_lo d_hi : Int,
    rd = unitRange (int d_lo) (int d_hi) ∧
    I64Min < p.ad ∧ p.ad + (p.l : Int) - 1 ≤ Bnd ∧
    I64Min < p.as_ ∧ p.as_ + (p.l : Int) - 1 ≤ Bnd ∧
    1 ≤ (p.l : Int) ∧ (p.l : Int) ≤ Bnd ∧
    p.ad ≤ d_lo ∧ d_lo ≤ p.ad + (p.l : Int) - 1 ∧ d_hi ≤ p.ad + (p.l : Int) - 1 ∧
    d_lo - 1 ≤ d_hi ∧
    (d_lo ≤ d_hi →
      ∃ s_lo s_hi : Int,
        rs = unitRange (int s_lo) (int s_hi) ∧
        p.as_ ≤ s_lo ∧ s_hi ≤ p.as_ + (p.l : Int) - 1 ∧
        d_hi - d_lo = s_hi - s_lo ∧
        ∀ j : Int, d_lo ≤ j → j ≤ d_hi → s_lo + (j - d_lo) = p.f j)

private def SubBlocksOK : List DimSpec → CIs → CIs → Prop
  | p :: ps, rd :: rds, rs :: rss => SubBlockOK p rd rs ∧ SubBlocksOK ps rds rss
  | [], [], [] => True
  | _, _, _ => False

private def destAxesOf (ps : List DimSpec) : CIs :=
  ps.map fun p => unitRange (int p.ad) (int (p.ad + (p.l : Int) - 1))

private def srcAxesOf (ps : List DimSpec) : CIs :=
  ps.map fun p => unitRange (int p.as_) (int (p.as_ + (p.l : Int) - 1))

private def applyFs (ps : List DimSpec) (J : CI) : CI :=
  List.zipWith (fun p (j : I64) => int (p.f j.val)) ps J

private theorem subBlocksOK_append : ∀ (ps1 ps2 : List DimSpec) (Rd1 Rd2 Rs1 Rs2 : CIs),
    SubBlocksOK ps1 Rd1 Rs1 → SubBlocksOK ps2 Rd2 Rs2 →
    SubBlocksOK (ps1 ++ ps2) (Rd1 ++ Rd2) (Rs1 ++ Rs2)
  | [], ps2, [], Rd2, [], Rs2, _, h2 => h2
  | p :: ps1, ps2, rd :: Rd1, Rd2, rs :: Rs1, Rs2, ⟨h, h1⟩, h2 =>
    ⟨h, subBlocksOK_append ps1 ps2 Rd1 Rd2 Rs1 Rs2 h1 h2⟩
  | _ :: _, _, [], _, _, _, h1, _ => by simp [SubBlocksOK] at h1
  | _ :: _, _, _ :: _, _, [], _, h1, _ => by simp [SubBlocksOK] at h1
  | [], _, _ :: _, _, _, _, h1, _ => by simp [SubBlocksOK] at h1
  | [], _, [], _, _ :: _, _, h1, _ => by simp [SubBlocksOK] at h1

private theorem subBlocksOK_lens : ∀ (ps : List DimSpec) (Rd Rs : CIs),
    SubBlocksOK ps Rd Rs → Rd.any (·.len == 0) = false →
    Rd.map Rng.len = Rs.map Rng.len ∧
    (∀ r ∈ Rd, (r.len : Int) ≤ Bnd) ∧ (∀ r ∈ Rs, (r.len : Int) ≤ Bnd)
  | [], [], [], _, _ => ⟨rfl, by simp, by simp⟩
  | p :: ps, rd :: Rd, rs :: Rs, ⟨h, hrest⟩, hany => by
    simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hany
    obtain ⟨d_lo, d_hi, rfl, had1, had2, has1, has2, hl1, hl2, hd1, hd1', hd2, hdle, hs_imp⟩ := h
    have hlen_d := unitRange_len_eq d_lo d_hi (by omega) (by omega) (by omega) (by omega)
    have hd_le : d_lo ≤ d_hi := by have := hany.1; rw [hlen_d] at this; omega
    obtain ⟨s_lo, s_hi, rfl, hs1, hs2, hdiff, _⟩ := hs_imp hd_le
    obtain ⟨heq, hb1, hb2⟩ := subBlocksOK_lens ps Rd Rs hrest hany.2
    have hlen_s := unitRange_len_eq s_lo s_hi (by omega) (by omega) (by omega) (by omega)
    refine ⟨by simp [hlen_d, hlen_s, hdiff, heq], ?_, ?_⟩
    · intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · rw [hlen_d]; omega
      · exact hb1 r hr
    · intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · rw [hlen_s]; omega
      · exact hb2 r hr
  | _ :: _, [], _, h, _ | _ :: _, _ :: _, [], h, _ | [], _ :: _, _, h, _ | [], [], _ :: _, h, _ => by
    simp [SubBlocksOK] at h

private theorem subBlocksOK_corners : ∀ (ps : List DimSpec) (Rd Rs : CIs),
    SubBlocksOK ps Rd Rs → Rd.any (·.len == 0) = false →
    inRegion (destAxesOf ps) (cartesianIndicesFirst Rd) = true ∧
    inRegion (destAxesOf ps) (cartesianIndicesLast Rd) = true ∧
    inRegion (srcAxesOf ps) (cartesianIndicesFirst Rs) = true ∧
    inRegion (srcAxesOf ps) (cartesianIndicesLast Rs) = true
  | [], [], [], _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | p :: ps, rd :: Rd, rs :: Rs, ⟨h, hrest⟩, hany => by
    simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hany
    obtain ⟨d_lo, d_hi, rfl, had1, had2, has1, has2, hl1, hl2, hd1, hd1', hd2, hdle, hs_imp⟩ := h
    have hlen_d := unitRange_len_eq d_lo d_hi (by omega) (by omega) (by omega) (by omega)
    have hd_le : d_lo ≤ d_hi := by have := hany.1; rw [hlen_d] at this; omega
    obtain ⟨s_lo, s_hi, rfl, hs1, hs2, hdiff, _⟩ := hs_imp hd_le
    have hs_le : s_lo ≤ s_hi := by omega
    obtain ⟨c1, c2, c3, c4⟩ := subBlocksOK_corners ps Rd Rs hrest hany.2
    simp only [destAxesOf, srcAxesOf, cartesianIndicesFirst, cartesianIndicesLast,
      List.map_cons, inRegion_cons, Bool.and_eq_true]
    have hst_d : (unitRange (int d_lo) (int d_hi)).start = int d_lo := rfl
    have hst_s : (unitRange (int s_lo) (int s_hi)).start = int s_lo := rfl
    have hls_d := unitRange_last_eq d_lo d_hi (by omega) hd_le (by omega)
    have hls_s := unitRange_last_eq s_lo s_hi (by omega) hs_le (by omega)
    rw [hst_d, hst_s, hls_d, hls_s]
    rw [unitRange_contains_iff p.ad (p.ad + p.l - 1) (int d_lo) (by omega) (by omega) (by omega) (by omega),
      unitRange_contains_iff p.ad (p.ad + p.l - 1) (int d_hi) (by omega) (by omega) (by omega) (by omega),
      unitRange_contains_iff p.as_ (p.as_ + p.l - 1) (int s_lo) (by omega) (by omega) (by omega) (by omega),
      unitRange_contains_iff p.as_ (p.as_ + p.l - 1) (int s_hi) (by omega) (by omega) (by omega) (by omega),
      int_val d_lo (by omega) (by omega), int_val d_hi (by omega) (by omega),
      int_val s_lo (by omega) (by omega), int_val s_hi (by omega) (by omega)]
    exact ⟨⟨⟨hd1, by omega⟩, c1⟩, ⟨⟨by omega, hd2⟩, c2⟩,
      ⟨⟨hs1, by omega⟩, c3⟩, ⟨⟨by omega, hs2⟩, c4⟩⟩
  | _ :: _, [], _, h, _ | _ :: _, _ :: _, [], h, _ | [], _ :: _, _, h, _ | [], [], _ :: _, h, _ => by
    simp [SubBlocksOK] at h

private theorem subBlocksOK_regionPoint (ps : List DimSpec) : ∀ (Rd Rs : CIs) (I : CI),
    SubBlocksOK ps Rd Rs →
    inRegion (regionIndexAxes Rd) I = true →
    regionPoint Rs I = applyFs ps (regionPoint Rd I) := by
  induction ps with
  | nil =>
    intro Rd Rs I hok hI
    rcases Rd with _ | ⟨rd, Rd⟩ <;> rcases Rs with _ | ⟨rs, Rs⟩ <;> rcases I with _ | ⟨i, is⟩
    · rfl
    · simp [regionIndexAxes, cartesianIndicesAxes, inRegion_nil_cons] at hI
    · simp [SubBlocksOK] at hok
    · simp [SubBlocksOK] at hok
    · simp [SubBlocksOK] at hok
    · simp [SubBlocksOK] at hok
    · simp [SubBlocksOK] at hok
    · simp [SubBlocksOK] at hok
  | cons p ps ih =>
    intro Rd Rs I hok hI
    rcases Rd with _ | ⟨rd, Rd⟩ <;> rcases Rs with _ | ⟨rs, Rs⟩
    · simp [SubBlocksOK] at hok
    · simp [SubBlocksOK] at hok
    · simp [SubBlocksOK] at hok
    · rcases I with _ | ⟨i, is⟩
      · simp [regionIndexAxes, cartesianIndicesAxes, inRegion_cons_nil] at hI
      · obtain ⟨h, hrest⟩ := hok
        simp only [regionIndexAxes, cartesianIndicesAxes, List.map_cons, inRegion_cons, Bool.and_eq_true] at hI
        obtain ⟨d_lo, d_hi, rfl, had1, had2, has1, has2, hl1, hl2, hd1, hd1', hd2, hdle, hs_imp⟩ := h
        have hlen_d := unitRange_len_eq d_lo d_hi (by omega) (by omega) (by omega) (by omega)
        have hi_rng := hI.1
        rw [unitRange_contains_iff 1 (unitRange (int d_lo) (int d_hi)).len i
          (by omega) (by omega) (by omega) (by rw [hlen_d]; omega)] at hi_rng
        rw [hlen_d] at hi_rng
        obtain ⟨s_lo, s_hi, rfl, hs1, hs2, hdiff, hmap⟩ := hs_imp (by omega)
        simp only [regionPoint, applyFs, List.zipWith_cons_cons, List.cons.injEq]
        refine ⟨?_, ih Rd Rs is hrest hI.2⟩
        unfold regionPoint1
        rw [unitRange_elem_eq s_lo s_hi (i.val - 1).toNat (by omega) (by omega),
          unitRange_elem_eq d_lo d_hi (i.val - 1).toNat (by omega) (by omega)]
        have hd_val : (JInt.wrap .i64 (d_lo + ↑(i.val - 1).toNat)).val = d_lo + (i.val - 1) := by
          rw [show d_lo + ↑(i.val - 1).toNat = d_lo + (i.val - 1) by omega]
          exact int_val _ (by omega) (by omega)
        rw [hd_val]
        apply congrArg (JInt.wrap .i64)
        have hfj := hmap (d_lo + (i.val - 1)) (by omega) (by omega)
        omega

private theorem copyRegion_of_subBlocksOK {VD VS : Type} (conv : VS → VD) (ps : List DimSpec) (Rd Rs : CIs)
    (hok : SubBlocksOK ps Rd Rs) (dest : GridArray VD) (src : GridArray VS) (srcFn : CI → VS)
    (hdest_ax : dest.axes = destAxesOf ps) (hsrc_ax : src.axes = srcAxesOf ps)
    (hsrc_cells : ∀ K : CI, src.cells K = some (srcFn K)) :
    ∃ out : GridArray VD,
      GridArray.copyRegion conv dest Rd src Rs = .ok out ∧
      out.identity = dest.identity ∧
      out.axes = dest.axes ∧
      ∀ J : CI, out.cells J =
        if inRegion Rd J then some (conv (srcFn (applyFs ps J))) else dest.cells J := by
  unfold GridArray.copyRegion copytoCartesian
  by_cases he : Rd.any (·.len == 0) = true
  · rw [ite_eq_left he]
    refine ⟨dest, rfl, rfl, rfl, fun J => ?_⟩
    rw [inRegion_of_any_empty Rd J he]; rfl
  · have he' : Rd.any (·.len == 0) = false := Bool.eq_false_iff.mpr he
    rw [ite_eq_right he]
    obtain ⟨hlens, hbd, hbs⟩ := subBlocksOK_lens ps Rd Rs hok he'
    have hsize : ¬ (cartesianIndicesSize (fun r => int r.len) Rd !=
        cartesianIndicesSize (fun r => int r.len) Rs) = true := by
      have : cartesianIndicesSize (fun r => int r.len) Rd =
          cartesianIndicesSize (fun r => int r.len) Rs := by
        have hmap := congrArg (List.map (fun (n : Nat) => int (n : Int))) hlens
        rw [List.map_map, List.map_map] at hmap
        exact hmap
      simp [this]
    rw [ite_eq_right hsize, bind_ok]
    obtain ⟨c1, c2, c3, c4⟩ := subBlocksOK_corners ps Rd Rs hok he'
    have hcb1 : GridArray.checkbounds dest (cartesianIndicesFirst Rd) = .ok () := by
      unfold GridArray.checkbounds; rw [hdest_ax]; exact ite_eq_left c1
    have hcb2 : GridArray.checkbounds dest (cartesianIndicesLast Rd) = .ok () := by
      unfold GridArray.checkbounds; rw [hdest_ax]; exact ite_eq_left c2
    have hcb3 : GridArray.checkbounds src (cartesianIndicesFirst Rs) = .ok () := by
      unfold GridArray.checkbounds; rw [hsrc_ax]; exact ite_eq_left c3
    have hcb4 : GridArray.checkbounds src (cartesianIndicesLast Rs) = .ok () := by
      unfold GridArray.checkbounds; rw [hsrc_ax]; exact ite_eq_left c4
    dsimp (config := { proj := false, iota := false }) only
    rw [hcb1, bind_ok, hcb2, bind_ok, hcb3, bind_ok, hcb4, bind_ok]
    have hax_eq : regionIndexAxes Rs = regionIndexAxes Rd :=
      (regionIndexAxes_eq_of_len_eq Rd Rs hlens).symm
    let delta := cartesianSub (cartesianIndicesFirst (regionIndexAxes Rd))
      (cartesianIndicesFirst (regionIndexAxes Rs))
    obtain ⟨out, hout, hid, hax, hcells⟩ :=
      forIn_copy_grid conv Rd Rs delta src (fun J => srcFn (applyFs ps J)) (regionPoint Rd)
        (columnMajor ((regionIndexAxes Rs).map Rng.elems))
        (fun I hI => by
          have hI_d : I ∈ columnMajor ((regionIndexAxes Rd).map Rng.elems) := by
            rwa [← hax_eq]
          have hin_d : inRegion (regionIndexAxes Rd) I = true :=
            (mem_columnMajor_iff_inRegion (regionIndexAxes Rd) I).mp hI_d
          have hlen_I : I.length = (cartesianIndicesFirst (regionIndexAxes Rd)).length := by
            simp only [inRegion, Bool.and_eq_true, beq_iff_eq] at hin_d
            simp [cartesianIndicesFirst, hin_d.1]
          have hdelta : cartesianAdd I delta = I := by
            dsimp only [delta]
            rw [hax_eq]
            exact cartesianAdd_sub_self I _ hlen_I
          refine ⟨regionPoint Rs I, regionGet_eq_regionPoint Rs hbs I hI, ?_, ?_⟩
          · rw [hdelta, regionGet_eq_regionPoint Rd hbd I hI_d]
          · rw [hsrc_cells, subBlocksOK_regionPoint ps Rd Rs I hok hin_d])
        dest
    refine ⟨out, hout, hid, hax, fun J => ?_⟩
    rw [hcells J, hax_eq, map_regionPoint_columnMajor Rd hbd]
    by_cases hJ : inRegion Rd J = true
    · have hmem : J ∈ columnMajor (Rd.map Rng.elems) :=
        (mem_columnMajor_iff_inRegion Rd J).mpr hJ
      simp [hJ, hmem]
    · have hmem : J ∉ columnMajor (Rd.map Rng.elems) :=
        fun hm => hJ ((mem_columnMajor_iff_inRegion Rd J).mp hm)
      simp [hJ, hmem]

private theorem emod_of_eq (a t n q : Int) (h : a = t + n * q) (h0 : 0 ≤ t) (h1 : t < n) :
    a % n = t := by
  subst h; rw [Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt h0 h1

private def AxisOK (p : Int × Int) : Prop :=
  p.1 ≤ p.2 ∧ I64Min < p.1 ∧ p.2 ≤ I64Max ∧ p.2 - p.1 + 1 ≤ I64Max

private def circSpec (ax : Int × Int) (d : Int) : DimSpec :=
  ⟨ax.1, ax.1, (ax.2 - ax.1 + 1).toNat, fun j => ax.1 + (j - ax.1 - d) % (ax.2 - ax.1 + 1)⟩

private def circSpecs (axs : List (Int × Int)) (sh : List Int) : List DimSpec :=
  List.zipWith circSpec axs sh

private theorem circshiftCons_step (ax : Int × Int) (d : Int) (hax : AxisOK ax) :
    let p := circSpec ax d
    let ind1 := unitRange (int p.ad) (int (p.ad + (p.l : Int) - 1))
    let s := int (d % (ax.2 - ax.1 + 1))
    let sf := ind1.start + s
    let sl := ind1.last - s
    let r1 := unitRange ind1.start (sf - int 1)
    let r2 := unitRange sf ind1.last
    let r3 := unitRange ind1.start sl
    let r4 := unitRange (sl + int 1) ind1.last
    (if (int ind1.len).val == 0 then (Except.error .divideError : Result I64)
     else .ok (int (d % (int ind1.len).val))) = .ok s ∧
    SubBlockOK p r1 r4 ∧
    SubBlockOK p r2 r3 ∧
    (∀ j : I64, (r1.contains j || r2.contains j) = ind1.contains j) := by
  intro p ind1 s sf sl r1 r2 r3 r4
  obtain ⟨hax1, hax2, hax3, hax4⟩ := hax
  let L := ax.2 - ax.1 + 1
  have hlen_nat : ((ax.2 - ax.1 + 1).toNat : Int) = L := by omega
  have hlen : ind1.len = (ax.2 - ax.1 + 1).toNat := by
    dsimp only [ind1, p, circSpec]
    rw [unitRange_len_eq ax.1 (ax.1 + ↑(ax.2 - ax.1 + 1).toNat - 1) (by omega) (by omega) (by omega) (by omega)]
    omega
  have hlen_val : (int ind1.len).val = L := by
    rw [hlen, int_val _ (by omega) (by omega)]; omega
  have hs0 : 0 ≤ d % L := Int.emod_nonneg _ (by omega)
  have hs1 : d % L < L := Int.emod_lt_of_pos _ (by omega)
  have hmod : (if (int ind1.len).val == 0 then (Except.error .divideError : Result I64)
      else .ok (int (d % (int ind1.len).val))) = .ok s := by
    rw [hlen_val, ite_eq_right (by simp [beq_iff_eq]; omega)]
  have hlast : ind1.last = int (ax.1 + L - 1) := by
    dsimp only [ind1, p, circSpec]
    rw [unitRange_last_eq _ _ (by omega) (by omega) (by omega), hlen_nat]
  have hsf : sf = int (ax.1 + d % L) := by
    dsimp only [sf, ind1, p, circSpec, s, L]
    change JInt.wrap .i64 ((int ax.1).val + (int (d % L)).val) = int (ax.1 + d % L)
    rw [int_val ax.1 (by omega) (by omega), int_val (d % L) (by omega) (by omega)]; rfl
  have hsf1 : sf - int 1 = int (ax.1 + d % L - 1) := by
    rw [hsf]
    change JInt.wrap .i64 ((int (ax.1 + d % L)).val - (int 1).val) = int (ax.1 + d % L - 1)
    rw [int_val (ax.1 + d % L) (by omega) (by omega), int_one]; rfl
  have hsl : sl = int (ax.1 + L - 1 - d % L) := by
    dsimp only [sl, s, L]
    rw [hlast]
    change JInt.wrap .i64 ((int (ax.1 + L - 1)).val - (int (d % L)).val) =
      int (ax.1 + L - 1 - d % L)
    rw [int_val (ax.1 + L - 1) (by omega) (by omega), int_val (d % L) (by omega) (by omega)]; rfl
  have hr1 : r1 = unitRange (int ax.1) (int (ax.1 + d % L - 1)) := by
    dsimp only [r1, ind1, p, circSpec]; rw [hsf1]; rfl
  have hr2 : r2 = unitRange (int (ax.1 + d % L)) (int (ax.1 + L - 1)) := by
    dsimp only [r2]; rw [hsf, hlast]
  have hr3 : r3 = unitRange (int ax.1) (int (ax.1 + L - 1 - d % L)) := by
    dsimp only [r3, ind1, p, circSpec]; rw [hsl]; rfl
  have hd := Int.mul_ediv_add_emod d L
  refine ⟨hmod, ?_, ?_, ?_⟩
  · unfold SubBlockOK
    refine ⟨ax.1, ax.1 + d % L - 1, hr1, ?_⟩
    dsimp only [p, circSpec, L] at hd hs0 hs1 ⊢
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, fun hd_le => ?_⟩
    have hsl1 : sl + int 1 = int (ax.1 + (ax.2 - ax.1 + 1) - d % (ax.2 - ax.1 + 1)) := by
      rw [hsl]
      change JInt.wrap .i64 ((int (ax.1 + (ax.2 - ax.1 + 1) - 1 - d % (ax.2 - ax.1 + 1))).val + (int 1).val) =
        int (ax.1 + (ax.2 - ax.1 + 1) - d % (ax.2 - ax.1 + 1))
      rw [int_val (ax.1 + (ax.2 - ax.1 + 1) - 1 - d % (ax.2 - ax.1 + 1)) (by omega) (by omega), int_one]
      exact congrArg (JInt.wrap .i64) (by omega)
    have hr4 : r4 = unitRange (int (ax.1 + (ax.2 - ax.1 + 1) - d % (ax.2 - ax.1 + 1)))
        (int (ax.1 + (ax.2 - ax.1 + 1) - 1)) := by
      dsimp only [r4]; rw [hsl1, hlast]
    refine ⟨ax.1 + (ax.2 - ax.1 + 1) - d % (ax.2 - ax.1 + 1),
      ax.1 + (ax.2 - ax.1 + 1) - 1, hr4, ?_⟩
    generalize d % (ax.2 - ax.1 + 1) = rem at *
    generalize d / (ax.2 - ax.1 + 1) = Q at *
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro j hj1 hj2
    rw [emod_of_eq (j - ax.1 - d) (j - ax.1 - rem + (ax.2 - ax.1 + 1)) (ax.2 - ax.1 + 1) (-(Q + 1))
      (by rw [Int.mul_neg, Int.mul_add, Int.mul_one]; omega) (by omega) (by omega)]
    omega
  · unfold SubBlockOK
    refine ⟨ax.1 + d % L, ax.1 + L - 1, hr2, ?_⟩
    dsimp only [p, circSpec, L] at hd hs0 hs1 ⊢
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, fun _ =>
        ⟨ax.1, ax.1 + (ax.2 - ax.1 + 1) - 1 - d % (ax.2 - ax.1 + 1), hr3, ?_⟩⟩
    generalize d % (ax.2 - ax.1 + 1) = rem at *
    generalize d / (ax.2 - ax.1 + 1) = Q at *
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro j hj1 hj2
    rw [emod_of_eq (j - ax.1 - d) (j - ax.1 - rem) (ax.2 - ax.1 + 1) (-Q)
      (by rw [Int.mul_neg]; omega) (by omega) (by omega)]
    omega
  · intro j
    rw [hr1, hr2]
    dsimp only [ind1, p, circSpec]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true,
      unitRange_contains_iff ax.1 (ax.1 + d % L - 1) j (by omega) (by omega) (by omega) (by omega),
      unitRange_contains_iff (ax.1 + d % L) (ax.1 + L - 1) j (by omega) (by omega) (by omega) (by omega),
      unitRange_contains_iff ax.1 (ax.1 + ↑(ax.2 - ax.1 + 1).toNat - 1) j (by omega) (by omega) (by omega) (by omega)]
    omega

private theorem circshiftDispatch_spec {VD VS : Type} (conv : VS → VD) (sufAx : List (Int × Int))
    (hax_ok : ∀ p ∈ sufAx, AxisOK p) :
    ∀ (prePs : List DimSpec) (rdest rsrc : CIs) (sh : List Int)
      (dest : GridArray VD) (src : GridArray VS) (srcFn : CI → VS),
      sh.length = sufAx.length →
      SubBlocksOK prePs rdest rsrc →
      dest.axes = destAxesOf (prePs ++ circSpecs sufAx sh) →
      src.axes = srcAxesOf (prePs ++ circSpecs sufAx sh) →
      (∀ K : CI, src.cells K = some (srcFn K)) →
      ∃ out : GridArray VD,
        circshiftDispatch
          (fun (d : Int) l => if l.val == 0 then .error .divideError else .ok (int (d % l.val)))
          (fun r => int r.len) unitRange (GridArray.copyRegion conv)
          dest rdest src rsrc (destAxesOf (circSpecs sufAx sh)) sh = .ok out ∧
        out.identity = dest.identity ∧
        out.axes = dest.axes ∧
        ∀ J : CI, out.cells J =
          if inRegion (rdest ++ destAxesOf (circSpecs sufAx sh)) J
          then some (conv (srcFn (applyFs (prePs ++ circSpecs sufAx sh) J)))
          else dest.cells J := by
  induction sufAx with
  | nil =>
    intro prePs rdest rsrc sh dest src srcFn hsh hok hdest_ax hsrc_ax hsrc_cells
    cases sh with
    | nil =>
      simp only [circSpecs, List.zipWith_nil_left, destAxesOf, List.map_nil, List.append_nil] at hdest_ax hsrc_ax ⊢
      unfold circshiftDispatch circshiftBase
      exact copyRegion_of_subBlocksOK conv prePs rdest rsrc hok dest src srcFn hdest_ax hsrc_ax hsrc_cells
    | cons _ _ => simp at hsh
  | cons ax axs ih =>
    intro prePs rdest rsrc sh dest src srcFn hsh hok hdest_ax hsrc_ax hsrc_cells
    cases sh with
    | nil => simp at hsh
    | cons d ds =>
      have hax1 : AxisOK ax := hax_ok ax (by simp)
      have haxs : ∀ p ∈ axs, AxisOK p := fun p hp => hax_ok p (by simp [hp])
      have hds : ds.length = axs.length := Nat.succ.inj hsh
      let p := circSpec ax d
      obtain ⟨hmod, hok1, hok2, hcov⟩ := circshiftCons_step ax d hax1
      let ind1 := unitRange (int p.ad) (int (p.ad + (p.l : Int) - 1))
      let s := int (d % (ax.2 - ax.1 + 1))
      let sf := ind1.start + s
      let sl := ind1.last - s
      let r1 := unitRange ind1.start (sf - int 1)
      let r2 := unitRange sf ind1.last
      let r3 := unitRange ind1.start sl
      let r4 := unitRange (sl + int 1) ind1.last
      have hap : (prePs ++ [p]) ++ circSpecs axs ds = prePs ++ circSpecs (ax :: axs) (d :: ds) := by
        simp [circSpecs, p]
      have hok_1 : SubBlocksOK (prePs ++ [p]) (rdest ++ [r1]) (rsrc ++ [r4]) :=
        subBlocksOK_append prePs [p] rdest [r1] rsrc [r4] hok ⟨hok1, trivial⟩
      have hok_2 : SubBlocksOK (prePs ++ [p]) (rdest ++ [r2]) (rsrc ++ [r3]) :=
        subBlocksOK_append prePs [p] rdest [r2] rsrc [r3] hok ⟨hok2, trivial⟩
      obtain ⟨dest1, hrun1, hid1, hax_d1, hcells1⟩ :=
        ih haxs (prePs ++ [p]) (rdest ++ [r1]) (rsrc ++ [r4]) ds dest src srcFn hds hok_1
          (by rw [hap]; exact hdest_ax) (by rw [hap]; exact hsrc_ax) hsrc_cells
      obtain ⟨dest2, hrun2, hid2, hax_d2, hcells2⟩ :=
        ih haxs (prePs ++ [p]) (rdest ++ [r2]) (rsrc ++ [r3]) ds dest1 src srcFn hds hok_2
          (by rw [hax_d1, hap]; exact hdest_ax) (by rw [hap]; exact hsrc_ax) hsrc_cells
      refine ⟨dest2, ?_, by rw [hid2, hid1], by rw [hax_d2, hax_d1], fun J => ?_⟩
      · have hcons_ax : destAxesOf (circSpecs (ax :: axs) (d :: ds)) =
            ind1 :: destAxesOf (circSpecs axs ds) := rfl
        rw [hcons_ax, circshiftDispatch]
        unfold circshiftCons
        dsimp (config := { proj := false, iota := false }) only
        rw [hmod, bind_ok, hrun1, bind_ok, hrun2]
      · rw [hcells2 J, hcells1 J, hap]
        simp only [List.append_assoc, List.singleton_append]
        have hsp := inRegion_split r1 r2 ind1 hcov rdest (destAxesOf (circSpecs axs ds)) J
        change _ = if inRegion (rdest ++ ind1 :: destAxesOf (circSpecs axs ds)) J
          then some (conv (srcFn (applyFs (prePs ++ circSpecs (ax :: axs) (d :: ds)) J))) else dest.cells J
        rw [← hsp]
        cases inRegion (rdest ++ r1 :: destAxesOf (circSpecs axs ds)) J <;>
          cases inRegion (rdest ++ r2 :: destAxesOf (circSpecs axs ds)) J <;> rfl

private theorem destAxesOf_circSpecs : ∀ (axs : List (Int × Int)) (sh : List Int),
    (∀ p ∈ axs, AxisOK p) →
    sh.length = axs.length →
    destAxesOf (circSpecs axs sh) = axs.map (fun p => unitRange (int p.1) (int p.2)) ∧
    srcAxesOf (circSpecs axs sh) = axs.map (fun p => unitRange (int p.1) (int p.2))
  | [], [], _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | ax :: axs, d :: ds, hax, h => by
    obtain ⟨h1, h2, h3, h4⟩ := hax ax (by simp)
    obtain ⟨hd, hs⟩ := destAxesOf_circSpecs axs ds (fun p hp => hax p (by simp [hp])) (Nat.succ.inj h)
    have he : int (ax.1 + ↑(ax.2 - ax.1 + 1).toNat - 1) = int ax.2 :=
      congrArg (JInt.wrap .i64) (by omega)
    unfold destAxesOf circSpecs at hd
    unfold srcAxesOf circSpecs at hs
    unfold destAxesOf srcAxesOf circSpecs
    simp only [List.zipWith_cons_cons, List.map_cons, circSpec, he, hd, hs, and_self]

private theorem applyFs_circSpecs (axs : List (Int × Int)) : ∀ (sh : List Int) (J : CI),
    applyFs (circSpecs axs sh) J =
      (J.zip (axs.zip sh)).map fun (j, ax, s) => int (ax.1 + (j.val - ax.1 - s) % (ax.2 - ax.1 + 1)) := by
  induction axs with
  | nil => intro sh J; cases J <;> rfl
  | cons ax axs ih =>
    intro sh J
    cases sh with
    | nil => cases J <;> rfl
    | cons d ds =>
      cases J with
      | nil => rfl
      | cons j js =>
        have ih' := ih ds js
        unfold circSpecs applyFs at ih' ⊢
        simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, circSpec, ih']

private theorem mapM_ok_eq_map {α β : Type} (f : α → β) : ∀ (xs : List α),
    (xs.mapM (fun x => (.ok (f x) : Result β))) = .ok (xs.map f)
  | [] => rfl
  | x :: xs => by
    simp only [List.mapM_cons, bind_ok, mapM_ok_eq_map f xs, List.map_cons]
    rfl

/-- The documented result of `circshift!`: `circshift!(dest, src, s)[J] == src[K]` where
each coordinate `K_d = first(ax_d) + mod(J_d - first(ax_d) - s_d, length(ax_d))`
(missing shifts are zero), across `circshiftEmpty`, `circshiftConvert`, `circshift`,
`circshiftCons`, and `circshiftBase`, for every `GridArray` with `Int64`-representable
unit-range axes (including offset axes), independent destination/source element types
`VD`/`VS`, and every tuple of shift amounts of any `Integer` type `S` no longer than `ndims(src)`. -/
def CircshiftFormula : Prop :=
  ∀ (VD VS S : Type) (conv : VS → VD) (showAxes : CIs → String) (toInt : S → Int)
    (axs : List (Int × Int)) (shifts : List S)
    (srcFn : CI → VS) (destCells : CI → Option VD),
    (∀ p ∈ axs, p.1 ≤ p.2 ∧ IntTy.min .i64 < p.1 ∧ p.2 ≤ IntTy.max .i64 ∧
      p.2 - p.1 + 1 ≤ IntTy.max .i64) →
    shifts.length ≤ axs.length →
    let axes := axs.map (fun p => unitRange (int p.1) (int p.2))
    let dest : GridArray VD := ⟨0, axes, destCells⟩
    let src : GridArray VS := ⟨1, axes, fun K => some (srcFn K)⟩
    let sh := shifts.map toInt
    circshiftEmpty (GridArray.copy conv) dest src = GridArray.copy conv dest src ∧
    circshiftConvert (fun s => .ok (toInt s)) (GridArray.circshift conv showAxes) dest src shifts =
      GridArray.circshift conv showAxes dest src sh ∧
    ∃ out : GridArray VD,
      GridArray.circshift conv showAxes dest src sh = .ok out ∧
      ∀ J : CI, (J.length == axes.length && cartesianIndicesContains J axes) = true →
        out.cells J = some (conv (srcFn
          ((J.zip (axs.zip (sh ++ List.replicate (axs.length - sh.length) 0))).map
            fun (j, ax, s) => int (ax.1 + (j.val - ax.1 - s) % (ax.2 - ax.1 + 1)))))

theorem circshiftFormula : CircshiftFormula := by
  intro VD VS S conv showAxes toInt axs shiftsRaw srcFn destCells haxs hlenRaw axes dest src shifts
  have hconv : circshiftConvert (fun s => .ok (toInt s)) (GridArray.circshift conv showAxes) dest src
      shiftsRaw = GridArray.circshift conv showAxes dest src shifts := by
    unfold circshiftConvert
    rw [mapM_ok_eq_map toInt shiftsRaw, bind_ok]
  refine ⟨rfl, hconv, ?_⟩
  have haxs_ok : ∀ p ∈ axs, AxisOK p := by
    intro p hp; obtain ⟨h1, h2, h3, h4⟩ := haxs p hp
    refine ⟨h1, ?_, le_i64Max_of_le_max h3, le_i64Max_of_le_max h4⟩
    revert h2; simp [IntTy.min, IntTy.signed, IntTy.bits]
  have hlen : shifts.length ≤ axs.length := by simp [shifts, hlenRaw]
  unfold GridArray.circshift JuliaLean.base.multidimensional.circshift
  dsimp (config := { proj := false, iota := false }) only
  have hid : (dest.identity == src.identity) = false := rfl
  have hax : (!(dest.axes == src.axes)) = false := by simp [dest, src]
  have haxes_len : src.axes.length = axs.length := by simp [src, axes]
  rw [ite_eq_right (by rw [hid]; decide), ite_eq_right (by rw [hax]; decide)]
  by_cases hempty : (src.axes.any (·.len == 0)) = true
  · rw [ite_eq_left hempty]
    refine ⟨dest, rfl, fun J hJ => ?_⟩
    exfalso
    have hfalse := inRegion_of_any_empty axes J hempty
    unfold inRegion at hfalse
    rw [hJ] at hfalse
    contradiction
  · rw [ite_eq_right hempty]
    have hgt : ¬ (shifts.length > axs.length) := by omega
    rw [haxes_len, ite_eq_right hgt, bind_ok]
    let sh := shifts ++ List.replicate (axs.length - shifts.length) 0
    have hsh_len : sh.length = axs.length := by simp [sh]; omega
    obtain ⟨hd_ax, hs_ax⟩ := destAxesOf_circSpecs axs sh haxs_ok hsh_len
    obtain ⟨out, hout, _, _, hcells⟩ :=
      circshiftDispatch_spec conv axs haxs_ok [] [] [] sh dest src srcFn hsh_len trivial
        (by simp [dest, axes, hd_ax]) (by simp [src, axes, hs_ax]) (fun K => rfl)
    simp only [hd_ax] at hout
    refine ⟨out, hout, fun J hJ => ?_⟩
    have hJ' := hcells J
    simp only [List.nil_append, hd_ax] at hJ'
    unfold inRegion at hJ'
    simp only [List.length_map] at hJ'
    rw [hJ, applyFs_circSpecs] at hJ'
    exact hJ'
private theorem fdiv_pos_eq_ediv (a : Int) : ∀ {b : Int}, 0 < b → a.fdiv b = a / b
  | .ofNat (n + 1), _ => by
    rcases a with (_ | m) | m
    · simp [Int.fdiv, Int.zero_ediv]
    · rfl
    · rfl
  | .ofNat 0, hb => by cases hb
  | .negSucc _, hb => by cases hb

private theorem intMod_pos (a b : I64) (hb : 0 < b.val) :
    intMod a b = .ok (int (a.val % b.val)) := by
  have hm1 : (JInt.lit IntTy.i64 (-1)).val = -1 := int_val (-1) (by omega) (by omega)
  have hne1 : ¬ JuliaLean.base.int.eq b (JuliaLean.base.int.lit IntTy.i64 (-1)) = true := by
    have hfst : (JuliaLean.base.int.promoteSameSign b (JuliaLean.base.int.lit IntTy.i64 (-1))).fst.val = b.val :=
      wrapInt_of_inRange .i64 b.val b.property
    have hsnd : (JuliaLean.base.int.promoteSameSign b (JuliaLean.base.int.lit IntTy.i64 (-1))).snd.val = -1 := by
      change wrapInt .i64 (JInt.lit .i64 (-1)).val = -1
      rw [hm1]; exact hm1
    unfold JuliaLean.base.int.eq JuliaLean.base.int.eqPromote JuliaLean.base.int.eqSame
    rw [ite_eq_left rfl, eq_int_eq, hfst, hsnd]; simp [show b.val ≠ -1 by omega]
  have hne0 : ¬ b.val = 0 := by omega
  unfold intMod JuliaLean.base.int.mod_BitSigned intFld
  rw [ite_eq_right hne1, ite_eq_right hne0]
  dsimp (config := { proj := false, iota := false }) only [bind, Except.bind, pure, Except.pure, Except.mapError]
  apply congrArg Except.ok
  apply Subtype.ext
  change (JuliaLean.base.int.sub a (JuliaLean.base.int.mul (JInt.lit .i64 (a.val.fdiv b.val)) b)).val =
    (int (a.val % b.val)).val
  rw [sub_int_val, mul_int_val]
  change wrapInt .i64 (a.val - wrapInt .i64 (wrapInt .i64 (a.val.fdiv b.val) * b.val)) =
    wrapInt .i64 (a.val % b.val)
  rw [wrapInt_mul_left, wrapInt_sub_right, fdiv_pos_eq_ediv a.val hb]
  have he := Int.mul_ediv_add_emod a.val b.val
  rw [show a.val - a.val / b.val * b.val = a.val % b.val by rw [Int.mul_comm]; omega]

private def copySpec (pd ps : Int × Int) : DimSpec :=
  ⟨pd.1, ps.1, (pd.2 - pd.1 + 1).toNat, fun j => ps.1 + (j - ps.1) % (ps.2 - ps.1 + 1)⟩

private def copySpecs (axd axs : List (Int × Int)) : List DimSpec :=
  List.zipWith copySpec axd axs

private theorem circcopyCons_step (pd ps : Int × Int)
    (hpd : AxisOK pd) (hps : AxisOK ps)
    (hdiff_i64 : I64Min ≤ ps.1 - pd.1 ∧ ps.1 - pd.1 ≤ I64Max)
    (hlen_eq : pd.2 - pd.1 + 1 = ps.2 - ps.1 + 1) :
    let p := copySpec pd ps
    let indd1 := unitRange (int p.ad) (int (p.ad + (p.l : Int) - 1))
    let inds1 := unitRange (int p.as_) (int (p.as_ + (p.l : Int) - 1))
    let l := int indd1.len
    let s := int ((ps.1 - pd.1) % (pd.2 - pd.1 + 1))
    let sdf := indd1.start + s
    let rd1 := unitRange indd1.start (sdf - int 1)
    let rd2 := unitRange sdf indd1.last
    let ssf := inds1.last - s
    let rs1 := unitRange inds1.start ssf
    let rs2 := unitRange (ssf + int 1) inds1.last
    intMod (inds1.start - indd1.start) l = .ok s ∧
    SubBlockOK p rd1 rs2 ∧
    SubBlockOK p rd2 rs1 ∧
    (∀ j : I64, (rd1.contains j || rd2.contains j) = indd1.contains j) := by
  intro p indd1 inds1 l s sdf rd1 rd2 ssf rs1 rs2
  obtain ⟨hpd1, hpd2, hpd3, hpd4⟩ := hpd
  obtain ⟨hps1, hps2, hps3, hps4⟩ := hps
  have hlen_nat : ((pd.2 - pd.1 + 1).toNat : Int) = pd.2 - pd.1 + 1 := by omega
  have hindd_len : indd1.len = (pd.2 - pd.1 + 1).toNat := by
    dsimp only [indd1, p, copySpec]
    rw [unitRange_len_eq pd.1 (pd.1 + ↑(pd.2 - pd.1 + 1).toNat - 1) (by omega) (by omega) (by omega) (by omega)]
    omega
  have hl_val : l.val = pd.2 - pd.1 + 1 := by
    dsimp only [l]; rw [hindd_len, int_val _ (by omega) (by omega)]; omega
  have hsub_val : (inds1.start - indd1.start).val = ps.1 - pd.1 := by
    dsimp only [inds1, indd1, p, copySpec]
    change (JInt.wrap .i64 ((int ps.1).val - (int pd.1).val)).val = ps.1 - pd.1
    rw [int_val ps.1 (by omega) (by omega), int_val pd.1 (by omega) (by omega)]
    exact int_val (ps.1 - pd.1) hdiff_i64.1 hdiff_i64.2
  have hmod : intMod (inds1.start - indd1.start) l = .ok s := by
    rw [intMod_pos _ _ (by rw [hl_val]; omega), hsub_val, hl_val]
  let L := pd.2 - pd.1 + 1
  have hs0 : 0 ≤ (ps.1 - pd.1) % L := Int.emod_nonneg _ (by omega)
  have hs1 : (ps.1 - pd.1) % L < L := Int.emod_lt_of_pos _ (by omega)
  have hlast_d : indd1.last = int (pd.1 + L - 1) := by
    dsimp only [indd1, p, copySpec, L]
    rw [unitRange_last_eq _ _ (by omega) (by omega) (by omega), hlen_nat]
  have hlast_s : inds1.last = int (ps.1 + L - 1) := by
    dsimp only [inds1, p, copySpec, L]
    rw [unitRange_last_eq _ _ (by omega) (by omega) (by omega), hlen_nat]
  have hsdf : sdf = int (pd.1 + (ps.1 - pd.1) % L) := by
    dsimp only [sdf, indd1, p, copySpec, s, L]
    change JInt.wrap .i64 ((int pd.1).val + (int ((ps.1 - pd.1) % L)).val) = int (pd.1 + (ps.1 - pd.1) % L)
    rw [int_val pd.1 (by omega) (by omega), int_val ((ps.1 - pd.1) % L) (by omega) (by omega)]; rfl
  have hsdf1 : sdf - int 1 = int (pd.1 + (ps.1 - pd.1) % L - 1) := by
    rw [hsdf]
    change JInt.wrap .i64 ((int (pd.1 + (ps.1 - pd.1) % L)).val - (int 1).val) =
      int (pd.1 + (ps.1 - pd.1) % L - 1)
    rw [int_val (pd.1 + (ps.1 - pd.1) % L) (by omega) (by omega), int_one]; rfl
  have hssf : ssf = int (ps.1 + L - 1 - (ps.1 - pd.1) % L) := by
    dsimp only [ssf, s, L]
    rw [hlast_s]
    change JInt.wrap .i64 ((int (ps.1 + L - 1)).val - (int ((ps.1 - pd.1) % L)).val) =
      int (ps.1 + L - 1 - (ps.1 - pd.1) % L)
    rw [int_val (ps.1 + L - 1) (by omega) (by omega),
      int_val ((ps.1 - pd.1) % L) (by omega) (by omega)]; rfl
  have hrd1 : rd1 = unitRange (int pd.1) (int (pd.1 + (ps.1 - pd.1) % L - 1)) := by
    dsimp only [rd1, indd1, p, copySpec]; rw [hsdf1]; rfl
  have hrd2 : rd2 = unitRange (int (pd.1 + (ps.1 - pd.1) % L)) (int (pd.1 + L - 1)) := by
    dsimp only [rd2]; rw [hsdf, hlast_d]
  have hrs1 : rs1 = unitRange (int ps.1) (int (ps.1 + L - 1 - (ps.1 - pd.1) % L)) := by
    dsimp only [rs1, inds1, p, copySpec]; rw [hssf]; rfl
  have hd := Int.mul_ediv_add_emod (ps.1 - pd.1) L
  refine ⟨hmod, ?_, ?_, ?_⟩
  · unfold SubBlockOK
    refine ⟨pd.1, pd.1 + (ps.1 - pd.1) % L - 1, hrd1, ?_⟩
    dsimp only [p, copySpec, L] at hd hs0 hs1 ⊢
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, fun hd_le => ?_⟩
    have hssf1 : ssf + int 1 = int (ps.1 + (pd.2 - pd.1 + 1) - (ps.1 - pd.1) % (pd.2 - pd.1 + 1)) := by
      rw [hssf]
      change JInt.wrap .i64 ((int (ps.1 + (pd.2 - pd.1 + 1) - 1 - (ps.1 - pd.1) % (pd.2 - pd.1 + 1))).val + (int 1).val) =
        int (ps.1 + (pd.2 - pd.1 + 1) - (ps.1 - pd.1) % (pd.2 - pd.1 + 1))
      rw [int_val (ps.1 + (pd.2 - pd.1 + 1) - 1 - (ps.1 - pd.1) % (pd.2 - pd.1 + 1)) (by omega) (by omega), int_one]
      exact congrArg (JInt.wrap .i64) (by omega)
    have hrs2 : rs2 = unitRange (int (ps.1 + (pd.2 - pd.1 + 1) - (ps.1 - pd.1) % (pd.2 - pd.1 + 1)))
        (int (ps.1 + (pd.2 - pd.1 + 1) - 1)) := by
      dsimp only [rs2]; rw [hssf1, hlast_s]
    refine ⟨ps.1 + (pd.2 - pd.1 + 1) - (ps.1 - pd.1) % (pd.2 - pd.1 + 1),
      ps.1 + (pd.2 - pd.1 + 1) - 1, hrs2, ?_⟩
    generalize (ps.1 - pd.1) % (pd.2 - pd.1 + 1) = rem at *
    generalize (ps.1 - pd.1) / (pd.2 - pd.1 + 1) = Q at *
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro j hj1 hj2
    rw [← hlen_eq, emod_of_eq (j - ps.1) (j - pd.1 - rem + (pd.2 - pd.1 + 1)) (pd.2 - pd.1 + 1) (-(Q + 1))
      (by rw [Int.mul_neg, Int.mul_add, Int.mul_one]; omega) (by omega) (by omega)]
    omega
  · unfold SubBlockOK
    refine ⟨pd.1 + (ps.1 - pd.1) % L, pd.1 + L - 1, hrd2, ?_⟩
    dsimp only [p, copySpec, L] at hd hs0 hs1 ⊢
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, fun _ =>
        ⟨ps.1, ps.1 + (pd.2 - pd.1 + 1) - 1 - (ps.1 - pd.1) % (pd.2 - pd.1 + 1), hrs1, ?_⟩⟩
    generalize (ps.1 - pd.1) % (pd.2 - pd.1 + 1) = rem at *
    generalize (ps.1 - pd.1) / (pd.2 - pd.1 + 1) = Q at *
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro j hj1 hj2
    rw [← hlen_eq, emod_of_eq (j - ps.1) (j - pd.1 - rem) (pd.2 - pd.1 + 1) (-Q)
      (by rw [Int.mul_neg]; omega) (by omega) (by omega)]
    omega
  · intro j
    rw [hrd1, hrd2]
    dsimp only [indd1, p, copySpec]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true,
      unitRange_contains_iff pd.1 (pd.1 + (ps.1 - pd.1) % L - 1) j (by omega) (by omega) (by omega) (by omega),
      unitRange_contains_iff (pd.1 + (ps.1 - pd.1) % L) (pd.1 + L - 1) j
        (by omega) (by omega) (by omega) (by omega),
      unitRange_contains_iff pd.1 (pd.1 + ↑(pd.2 - pd.1 + 1).toNat - 1) j
        (by omega) (by omega) (by omega) (by omega)]
    omega

private theorem circcopyDispatch_spec {VD VS : Type} (conv : VS → VD) (axd : List (Int × Int)) :
    ∀ (axs : List (Int × Int)) (prePs : List DimSpec) (rdest rsrc : CIs)
      (dest : GridArray VD) (src : GridArray VS) (srcFn : CI → VS),
      (∀ p ∈ axd, AxisOK p) →
      (∀ p ∈ axs, AxisOK p) →
      (∀ pd ps, (pd, ps) ∈ axd.zip axs → I64Min ≤ ps.1 - pd.1 ∧ ps.1 - pd.1 ≤ I64Max) →
      axd.map (fun p => p.2 - p.1 + 1) = axs.map (fun p => p.2 - p.1 + 1) →
      SubBlocksOK prePs rdest rsrc →
      dest.axes = destAxesOf (prePs ++ copySpecs axd axs) →
      src.axes = srcAxesOf (prePs ++ copySpecs axd axs) →
      (∀ K : CI, src.cells K = some (srcFn K)) →
      ∃ out : GridArray VD,
        circcopyDispatch (fun r => int r.len) intMod unitRange (GridArray.copyRegion conv)
          dest rdest (destAxesOf (copySpecs axd axs))
          src rsrc (srcAxesOf (copySpecs axd axs)) = .ok out ∧
        out.identity = dest.identity ∧
        out.axes = dest.axes ∧
        ∀ J : CI, out.cells J =
          if inRegion (rdest ++ destAxesOf (copySpecs axd axs)) J
          then some (conv (srcFn (applyFs (prePs ++ copySpecs axd axs) J)))
          else dest.cells J := by
  induction axd with
  | nil =>
    intro axs prePs rdest rsrc dest src srcFn haxd haxs hdiff hlen hok hdest_ax hsrc_ax hsrc_cells
    cases axs with
    | nil =>
      simp only [copySpecs, List.zipWith_nil_left, destAxesOf, srcAxesOf, List.map_nil,
        List.append_nil] at hdest_ax hsrc_ax ⊢
      unfold circcopyDispatch circcopyBase
      exact copyRegion_of_subBlocksOK conv prePs rdest rsrc hok dest src srcFn hdest_ax hsrc_ax hsrc_cells
    | cons _ _ => simp at hlen
  | cons pd axd ih =>
    intro axs prePs rdest rsrc dest src srcFn haxd haxs hdiff hlen hok hdest_ax hsrc_ax hsrc_cells
    cases axs with
    | nil => simp at hlen
    | cons ps axs =>
      simp only [List.map_cons, List.cons.injEq] at hlen
      have hpd := haxd pd (by simp)
      have hps := haxs ps (by simp)
      have hps_pd := hdiff pd ps (by simp)
      have haxd' : ∀ p ∈ axd, AxisOK p := fun p hp => haxd p (by simp [hp])
      have haxs' : ∀ p ∈ axs, AxisOK p := fun p hp => haxs p (by simp [hp])
      have hdiff' : ∀ pd' ps', (pd', ps') ∈ axd.zip axs → I64Min ≤ ps'.1 - pd'.1 ∧ ps'.1 - pd'.1 ≤ I64Max :=
        fun pd' ps' hp => hdiff pd' ps' (by simp [hp])
      let p := copySpec pd ps
      obtain ⟨hmod, hok1, hok2, hcov⟩ := circcopyCons_step pd ps hpd hps hps_pd hlen.1
      let indd1 := unitRange (int p.ad) (int (p.ad + (p.l : Int) - 1))
      let inds1 := unitRange (int p.as_) (int (p.as_ + (p.l : Int) - 1))
      let l := int indd1.len
      let s := int ((ps.1 - pd.1) % (pd.2 - pd.1 + 1))
      let sdf := indd1.start + s
      let rd1 := unitRange indd1.start (sdf - int 1)
      let rd2 := unitRange sdf indd1.last
      let ssf := inds1.last - s
      let rs1 := unitRange inds1.start ssf
      let rs2 := unitRange (ssf + int 1) inds1.last
      have hap : (prePs ++ [p]) ++ copySpecs axd axs = prePs ++ copySpecs (pd :: axd) (ps :: axs) := by
        simp [copySpecs, p]
      have hok_1 : SubBlocksOK (prePs ++ [p]) (rdest ++ [rd1]) (rsrc ++ [rs2]) :=
        subBlocksOK_append prePs [p] rdest [rd1] rsrc [rs2] hok ⟨hok1, trivial⟩
      have hok_2 : SubBlocksOK (prePs ++ [p]) (rdest ++ [rd2]) (rsrc ++ [rs1]) :=
        subBlocksOK_append prePs [p] rdest [rd2] rsrc [rs1] hok ⟨hok2, trivial⟩
      obtain ⟨dest1, hrun1, hid1, hax1, hcells1⟩ :=
        ih axs (prePs ++ [p]) (rdest ++ [rd1]) (rsrc ++ [rs2]) dest src srcFn haxd' haxs' hdiff' hlen.2 hok_1
          (by rw [hap]; exact hdest_ax) (by rw [hap]; exact hsrc_ax) hsrc_cells
      obtain ⟨dest2, hrun2, hid2, hax2, hcells2⟩ :=
        ih axs (prePs ++ [p]) (rdest ++ [rd2]) (rsrc ++ [rs1]) dest1 src srcFn haxd' haxs' hdiff' hlen.2 hok_2
          (by rw [hax1, hap]; exact hdest_ax) (by rw [hap]; exact hsrc_ax) hsrc_cells
      refine ⟨dest2, ?_, by rw [hid2, hid1], by rw [hax2, hax1], fun J => ?_⟩
      · simp only [copySpecs, List.zipWith_cons_cons, destAxesOf, srcAxesOf, List.map_cons]
        rw [circcopyDispatch]
        unfold circcopyCons
        change (do
          let s ← intMod (inds1.start - indd1.start) l
          let sdf := indd1.start + s
          let rd1 := unitRange indd1.start (sdf - int 1)
          let rd2 := unitRange sdf indd1.last
          let ssf := inds1.last - s
          let rs1 := unitRange inds1.start ssf
          let rs2 := unitRange (ssf + int 1) inds1.last
          let dest ← circcopyDispatch _ _ _ _ dest (rdest ++ [rd1]) (destAxesOf (copySpecs axd axs))
            src (rsrc ++ [rs2]) (srcAxesOf (copySpecs axd axs))
          circcopyDispatch _ _ _ _ dest (rdest ++ [rd2]) (destAxesOf (copySpecs axd axs))
            src (rsrc ++ [rs1]) (srcAxesOf (copySpecs axd axs))) = .ok dest2
        rw [hmod, bind_ok]
        dsimp (config := { proj := false, iota := false }) only
        rw [hrun1, bind_ok, hrun2]
      · rw [hcells2 J, hcells1 J, hap]
        simp only [List.append_assoc, List.singleton_append]
        have hsp := inRegion_split rd1 rd2 indd1 hcov rdest (destAxesOf (copySpecs axd axs)) J
        change _ = if inRegion (rdest ++ indd1 :: destAxesOf (copySpecs axd axs)) J
          then some (conv (srcFn (applyFs (prePs ++ copySpecs (pd :: axd) (ps :: axs)) J))) else dest.cells J
        rw [← hsp]
        cases inRegion (rdest ++ rd1 :: destAxesOf (copySpecs axd axs)) J <;>
          cases inRegion (rdest ++ rd2 :: destAxesOf (copySpecs axd axs)) J <;> rfl

private theorem destAxesOf_copySpecs : ∀ (axd axs : List (Int × Int)),
    (∀ p ∈ axd, AxisOK p) →
    (∀ p ∈ axs, AxisOK p) →
    axd.map (fun p => p.2 - p.1 + 1) = axs.map (fun p => p.2 - p.1 + 1) →
    destAxesOf (copySpecs axd axs) = axd.map (fun p => unitRange (int p.1) (int p.2)) ∧
    srcAxesOf (copySpecs axd axs) = axs.map (fun p => unitRange (int p.1) (int p.2)) ∧
    (axd.map (fun p => unitRange (int p.1) (int p.2))).map (fun r => int r.len) =
      (axs.map (fun p => unitRange (int p.1) (int p.2))).map (fun r => int r.len)
  | [], [], _, _, _ => ⟨rfl, rfl, rfl⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | pd :: axd, ps :: axs, haxd, haxs, hlen => by
    simp only [List.map_cons, List.cons.injEq] at hlen
    obtain ⟨hpd1, hpd2, hpd3, hpd4⟩ := haxd pd (by simp)
    obtain ⟨hps1, hps2, hps3, hps4⟩ := haxs ps (by simp)
    obtain ⟨hd, hs, hl⟩ := destAxesOf_copySpecs axd axs
      (fun p hp => haxd p (by simp [hp])) (fun p hp => haxs p (by simp [hp])) hlen.2
    have h1 : int (pd.1 + ↑(pd.2 - pd.1 + 1).toNat - 1) = int pd.2 :=
      congrArg (JInt.wrap .i64) (by omega)
    have h2 : int (ps.1 + ↑(pd.2 - pd.1 + 1).toNat - 1) = int ps.2 :=
      congrArg (JInt.wrap .i64) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · unfold destAxesOf copySpecs at hd ⊢
      simp only [List.zipWith_cons_cons, List.map_cons, copySpec, h1, hd]
    · unfold srcAxesOf copySpecs at hs ⊢
      simp only [List.zipWith_cons_cons, List.map_cons, copySpec, h2, hs]
    · simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, hl⟩
      rw [unitRange_len_eq pd.1 pd.2 (by omega) (by omega) (by omega) (by omega),
        unitRange_len_eq ps.1 ps.2 (by omega) (by omega) (by omega) (by omega), hlen.1]

private theorem applyFs_copySpecs (axd : List (Int × Int)) : ∀ (axs : List (Int × Int)) (J : CI),
    axd.length = axs.length →
    applyFs (copySpecs axd axs) J =
      (J.zip axs).map fun (j, s) => int (s.1 + (j.val - s.1) % (s.2 - s.1 + 1)) := by
  induction axd with
  | nil =>
    intro axs J h
    cases axs with
    | nil => cases J <;> rfl
    | cons _ _ => simp at h
  | cons pd axd ih =>
    intro axs J h
    cases axs with
    | nil => simp at h
    | cons ps axs =>
      cases J with
      | nil => rfl
      | cons j js =>
        have ih' := ih axs js (Nat.succ.inj h)
        unfold copySpecs applyFs at ih' ⊢
        simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, copySpec, ih']

private theorem copy_fast_path_index (axd : List (Int × Int)) :
    ∀ (axs : List (Int × Int)) (J : CI),
      (∀ p ∈ axd, AxisOK p) →
      (∀ p ∈ axs, AxisOK p) →
      (∀ pd ps, (pd, ps) ∈ axd.zip axs → I64Min ≤ ps.1 - pd.1 ∧ ps.1 - pd.1 ≤ I64Max) →
      axd.map (fun p => p.2 - p.1 + 1) = axs.map (fun p => p.2 - p.1 + 1) →
      (List.zipWith (fun isrc idest => isrc.start - idest.start)
        (axs.map fun p => unitRange (int p.1) (int p.2))
        (axd.map fun p => unitRange (int p.1) (int p.2))).all (fun x => x == int 0) = true →
      inRegion (axd.map fun p => unitRange (int p.1) (int p.2)) J = true →
      (J.zip ((axs.map fun p => unitRange (int p.1) (int p.2)).zip
        (axd.map fun p => unitRange (int p.1) (int p.2)))).map
          (fun (j, s, d) => int (j.val - d.start.val + s.start.val)) =
      (J.zip axs).map (fun (j, s) => int (s.1 + (j.val - s.1) % (s.2 - s.1 + 1))) := by
  induction axd with
  | nil =>
    intro axs J _ _ _ hlen _ _
    cases axs with
    | nil => cases J <;> rfl
    | cons _ _ => simp at hlen
  | cons pd axd ih =>
    intro axs J haxd haxs hdiff hlen hall hin
    cases axs with
    | nil => simp at hlen
    | cons ps axs =>
      cases J with
      | nil => simp [inRegion_cons_nil] at hin
      | cons j js =>
        simp only [List.map_cons, List.cons.injEq] at hlen
        simp only [List.map_cons, List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true,
          beq_iff_eq] at hall
        simp only [List.map_cons, inRegion_cons, Bool.and_eq_true] at hin
        obtain ⟨hpd1, hpd2, hpd3, hpd4⟩ := haxd pd (by simp)
        obtain ⟨hps1, hps2, hps3, hps4⟩ := haxs ps (by simp)
        have hps_pd_b := hdiff pd ps (by simp)
        have hsub : (unitRange (int ps.1) (int ps.2)).start.val -
            (unitRange (int pd.1) (int pd.2)).start.val = 0 := by
          have h0 := congrArg Subtype.val hall.1
          change (int ((int ps.1).val - (int pd.1).val)).val = (int 0).val at h0
          rw [int_val ps.1 (by omega) (by omega), int_val pd.1 (by omega) (by omega),
            int_zero, int_val (ps.1 - pd.1) hps_pd_b.1 hps_pd_b.2] at h0
          rw [unitRange_start_val ps.1 ps.2 (by omega) (by omega),
            unitRange_start_val pd.1 pd.2 (by omega) (by omega)]
          omega
        have hj_rng := hin.1
        rw [unitRange_contains_iff pd.1 pd.2 j (by omega) (by omega) (by omega) (by omega)] at hj_rng
        have hst_d := unitRange_start_val pd.1 pd.2 (by omega) (by omega)
        have hst_s := unitRange_start_val ps.1 ps.2 (by omega) (by omega)
        simp only [List.map_cons, List.zip_cons_cons, List.cons.injEq]
        refine ⟨?_, ih axs js (fun p hp => haxd p (by simp [hp]))
          (fun p hp => haxs p (by simp [hp])) (fun pd' ps' hp => hdiff pd' ps' (by simp [hp]))
          hlen.2 hall.2 hin.2⟩
        rw [hst_d, hst_s]
        have hps_pd : ps.1 = pd.1 := by omega
        have hmod_eq : (j.val - ps.1) % (ps.2 - ps.1 + 1) = j.val - ps.1 :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rw [hmod_eq]
        exact congrArg (JInt.wrap .i64) (by omega)

/-- `circcopy!(dest, src)` on nonempty arrays of the same size copies `src` with each
dimension indexed modulo its length: `dest[J] == src[K]` where `K ≡ J (mod size)` lies in
the axes of `src`, for all `Int64`-representable unit-range axes and start-index offsets. -/
def CirccopyNonempty : Prop :=
  ∀ (VD VS : Type) (conv : VS → VD) (showSize : CI → String) (axd axs : List (Int × Int))
    (destCells : CI → Option VD) (srcFn : CI → VS),
    (∀ p ∈ axd, p.1 ≤ p.2 ∧ IntTy.min .i64 < p.1 ∧ p.2 ≤ IntTy.max .i64 ∧
      p.2 - p.1 + 1 ≤ IntTy.max .i64) →
    (∀ p ∈ axs, p.1 ≤ p.2 ∧ IntTy.min .i64 < p.1 ∧ p.2 ≤ IntTy.max .i64 ∧
      p.2 - p.1 + 1 ≤ IntTy.max .i64) →
    (∀ pd ps, (pd, ps) ∈ axd.zip axs →
      IntTy.min .i64 ≤ ps.1 - pd.1 ∧ ps.1 - pd.1 ≤ IntTy.max .i64) →
    axd.map (fun p => p.2 - p.1 + 1) = axs.map (fun p => p.2 - p.1 + 1) →
    let destAxes := axd.map (fun p => unitRange (int p.1) (int p.2))
    let srcAxes := axs.map (fun p => unitRange (int p.1) (int p.2))
    let dest : GridArray VD := ⟨0, destAxes, destCells⟩
    let src : GridArray VS := ⟨1, srcAxes, fun K => some (srcFn K)⟩
    ∃ out : GridArray VD,
      GridArray.circcopy conv showSize dest src = .ok out ∧
      ∀ J : CI, (J.length == destAxes.length && cartesianIndicesContains J destAxes) = true →
        out.cells J = some (conv (srcFn
          ((J.zip axs).map fun (j, s) => int (s.1 + (j.val - s.1) % (s.2 - s.1 + 1)))))

theorem circcopyNonempty : CirccopyNonempty := by
  intro VD VS conv showSize axd axs destCells srcFn haxd haxs hdiff hlen destAxes srcAxes dest src
  have haxd_ok : ∀ p ∈ axd, AxisOK p := by
    intro p hp; obtain ⟨h1, h2, h3, h4⟩ := haxd p hp
    refine ⟨h1, ?_, le_i64Max_of_le_max h3, le_i64Max_of_le_max h4⟩
    revert h2; simp [IntTy.min, IntTy.signed, IntTy.bits]
  have haxs_ok : ∀ p ∈ axs, AxisOK p := by
    intro p hp; obtain ⟨h1, h2, h3, h4⟩ := haxs p hp
    refine ⟨h1, ?_, le_i64Max_of_le_max h3, le_i64Max_of_le_max h4⟩
    revert h2; simp [IntTy.min, IntTy.signed, IntTy.bits]
  have hdiff_ok : ∀ pd ps, (pd, ps) ∈ axd.zip axs → I64Min ≤ ps.1 - pd.1 ∧ ps.1 - pd.1 ≤ I64Max := by
    intro pd ps hp; obtain ⟨h1, h2⟩ := hdiff pd ps hp
    exact ⟨i64Min_le_of_min_le h1, le_i64Max_of_le_max h2⟩
  obtain ⟨hd_ax, hs_ax, hl_ax⟩ := destAxesOf_copySpecs axd axs haxd_ok haxs_ok hlen
  unfold GridArray.circcopy JuliaLean.base.multidimensional.circcopy
  dsimp (config := { proj := false, iota := false }) only
  have hid : (dest.identity == src.identity) = false := rfl
  have hsz : ¬ (src.axes.map (fun r => int r.len) != dest.axes.map (fun r => int r.len)) = true := by
    simp [dest, src, destAxes, srcAxes, hl_ax]
  rw [ite_eq_right (by rw [hid]; decide), ite_eq_right hsz]
  by_cases hall : (List.zipWith (fun isrc idest => isrc.start - idest.start) src.axes dest.axes).all
      (fun x => x == int 0) = true
  · rw [ite_eq_left hall]
    unfold GridArray.copy
    dsimp (config := { proj := false, iota := false }) only [bind, Except.bind, pure, Except.pure]
    refine ⟨_, rfl, fun J hJ => ?_⟩
    dsimp only
    rw [show (J.length == dest.axes.length && cartesianIndicesContains J dest.axes) = true from hJ,
      copy_fast_path_index axd axs J haxd_ok haxs_ok hdiff_ok hlen hall hJ]
    rfl
  · rw [ite_eq_right hall]
    obtain ⟨out, hout, _, _, hcells⟩ :=
      circcopyDispatch_spec conv axd axs [] [] [] dest src srcFn haxd_ok haxs_ok hdiff_ok hlen trivial
        (by simp [dest, destAxes, hd_ax]) (by simp [src, srcAxes, hs_ax]) (fun K => rfl)
    simp only [hd_ax, hs_ax] at hout
    refine ⟨out, hout, fun J hJ => ?_⟩
    have hJ' := hcells J
    simp only [List.nil_append, hd_ax] at hJ'
    unfold inRegion at hJ'
    have hlen_ax : axd.length = axs.length := by
      have := congrArg List.length hlen; simpa using this
    rw [hJ, applyFs_copySpecs axd axs J hlen_ax] at hJ'
    exact hJ'
/-- Cartesian range equality agrees with shape-and-element array equality. -/
def CartesianEqArrays : Prop :=
  ∀ ranges other : CIs, ranges.length = other.length →
    (∀ r ∈ ranges, r.WF) → (∀ r ∈ other, r.WF) →
    cartesianIndicesEq ordinalRangeEq ranges other =
      (cartesianIndicesSize (fun r => int r.len) ranges ==
        cartesianIndicesSize (fun r => int r.len) other &&
        columnMajor (ranges.map Rng.elems) == columnMajor (other.map Rng.elems))

theorem cartesianEqArrays_refuted : ¬ CartesianEqArrays := by
  intro h
  let empty : Rng := ⟨int 1, int 1, 0⟩
  let two : Rng := ⟨int 1, int 1, 2⟩
  let other : Rng := ⟨int 3, int 1, 2⟩
  have bad := h [empty, two] [empty, other] rfl
    (by intro r hr; simp [empty, two] at hr; rcases hr with rfl | rfl <;>
        simp [JuliaLean.base.multidimensional.Rng.WF, JuliaLean.base.multidimensional.Rng.elem, int,
          JInt.wrap, wrapInt, IntTy.bits, IntTy.signed, IntTy.min, IntTy.max] <;> omega)
    (by intro r hr; simp [empty, other] at hr; rcases hr with rfl | rfl <;>
        simp [JuliaLean.base.multidimensional.Rng.WF, JuliaLean.base.multidimensional.Rng.elem, int,
          JInt.wrap, wrapInt, IntTy.bits, IntTy.signed, IntTy.min, IntTy.max] <;> omega)
  have counter : cartesianIndicesEq ordinalRangeEq [empty, two] [empty, other] = false := by decide +kernel
  have expected : ((cartesianIndicesSize (fun r => int r.len) [empty, two] ==
      cartesianIndicesSize (fun r => int r.len) [empty, other]) &&
      columnMajor ([empty, two].map Rng.elems) == columnMajor ([empty, other].map Rng.elems)) = true := by decide +kernel
  rw [counter, expected] at bad
  contradiction

/-- Shape mismatches must be rejected even if the destination region is empty. -/
def CopytoSizeChecked : Prop :=
  ∀ (V : Type) (dest src : CellArray V) (Rd Rs : CIs),
    Rd.length = Rs.length →
    cartesianIndicesSize (fun r => int r.len) Rd ≠ cartesianIndicesSize (fun r => int r.len) Rs →
    ∃ msg, CellArray.copyRegion dest Rd src Rs = .error (.argumentError msg)

theorem copytoSizeChecked_refuted : ¬ CopytoSizeChecked := by
  intro h
  let dest : CellArray I64 := ⟨0, [⟨int 1, int 1, 2⟩], [some (int 0), some (int 0)]⟩
  let src : CellArray I64 := ⟨1, [⟨int 1, int 1, 3⟩], [some (int 1), some (int 2), some (int 3)]⟩
  obtain ⟨msg, bad⟩ := h I64 dest src [⟨int 1, int 1, 0⟩] [⟨int 1, int 1, 3⟩] rfl (by decide)
  have counter : CellArray.copyRegion dest [⟨int 1, int 1, 0⟩] src [⟨int 1, int 1, 3⟩] = .ok dest := by
    decide +kernel
  rw [counter] at bad
  contradiction

/-- Addition of coordinates is commutative despite machine-integer wrapping. -/
def CartesianAddCommutes : Prop := ∀ a b : CI, cartesianAdd a b = cartesianAdd b a

theorem cartesianAddCommutes : CartesianAddCommutes := by
  intro a
  induction a with
  | nil => intro b; cases b <;> rfl
  | cons x xs ih =>
    intro b
    cases b with
    | nil => rfl
    | cons y ys =>
      have comm : x + y = y + x := by
        apply Subtype.ext
        change wrapInt .i64 (x.val + y.val) = wrapInt .i64 (y.val + x.val)
        rw [Int.add_comm]
      change (x + y) :: cartesianAdd xs ys = (y + x) :: cartesianAdd ys xs
      rw [comm, ih]

private theorem coordinate_neg_twice (x : I64) : -(-x) = x := by
  apply Subtype.ext
  have bounds := x.property
  change wrapInt .i64 (-wrapInt .i64 (-x.val)) = x.val
  simp [wrapInt, IntTy.signed, IntTy.bits, IntTy.min, IntTy.max] at bounds ⊢
  omega

/-- Negation is an involution, including the two's-complement minimum coordinate. -/
def CartesianNegInvolutive : Prop := ∀ index : CI, cartesianNeg (cartesianNeg index) = index

theorem cartesianNegInvolutive : CartesianNegInvolutive := by
  intro index
  induction index with
  | nil => rfl
  | cons x xs ih => simpa only [cartesianNeg, List.map_cons, coordinate_neg_twice] using congrArg (x :: ·) ih

private theorem zipWith_commutes (f : I64 → I64 → I64)
    (commutes : ∀ x y, f x y = f y x) (a b : CI) :
    List.zipWith f a b = List.zipWith f b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys => simp [commutes x y, ih]

/-- Coordinate-wise minimum and maximum are commutative. -/
def CartesianMinMaxCommutes : Prop := ∀ a b : CI,
  cartesianMin a b = cartesianMin b a ∧ cartesianMax a b = cartesianMax b a

theorem cartesianMinMaxCommutes : CartesianMinMaxCommutes := by
  intro a b
  constructor
  · apply zipWith_commutes
    intro x y
    by_cases h : x.val ≤ y.val <;> by_cases h' : y.val ≤ x.val
    · have equal : x = y := Subtype.ext (by omega)
      simp [equal]
    · simp [h, h']
    · simp [h, h']
    · omega
  · apply zipWith_commutes
    intro x y
    by_cases h : x.val ≤ y.val <;> by_cases h' : y.val ≤ x.val
    · have equal : x = y := Subtype.ext (by omega)
      simp [equal]
    · simp [h, h']
    · simp [h, h']
    · omega

/-! ## Generated traversal order -/

private theorem columnMajor_length (axes : List CI) :
    (columnMajor axes).length = (axes.map List.length).prod := by
  induction axes with
  | nil => rfl
  | cons axis rest ih =>
    have constantSum : ∀ xs : List CI,
        (xs.map (fun _ => axis.length)).sum = xs.length * axis.length := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]
    simp [columnMajor, List.length_flatMap, constantSum, ih, Nat.mul_comm]

private theorem repeat_flatMap {A B : Type} (xs : List A) (ys : List B) :
    ys.flatMap (fun _ => xs) = (List.replicate ys.length xs).flatten := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [ih, List.replicate_succ]

private theorem columnMajor_order (axis : CI) (rest : List CI) :
    (columnMajor (axis :: rest)).filterMap List.head? =
      (List.replicate (rest.map List.length).prod axis).flatten := by
  simp only [columnMajor, List.filterMap_flatMap, List.filterMap_map]
  simp only [Function.comp_def, List.head?_cons, List.filterMap_some]
  rw [repeat_flatMap, columnMajor_length]

private theorem gatherLoop_linear_trace {Dest Src V : Type} (D : List I64)
    (getindex : Src → CI → Result V) (setindex : Dest → V → I64 → Result Dest)
    (contents : Dest → List V) (valOf : CI → V)
    (hset : ∀ a v k, contents a = contents a → ∃ a', setindex a v k = .ok a' ∧ contents a' = contents a ++ [v])
    (src : Src) (trace : List CI)
    (hget : ∀ coords ∈ trace, getindex src coords = .ok (valOf coords))
    (dest : Dest) (idx state : I64) :
    ∃ out, gatherLoop (m := Result) D (fun D s => .ok (precheckedLinearNext D s))
      getindex setindex src trace dest (idx, state) = .ok out ∧
      contents out = contents dest ++ trace.map valOf := by
  induction trace generalizing dest idx state with
  | nil =>
    exact ⟨dest, by simp [gatherLoop, pure, Except.pure], by simp⟩
  | cons coords rest ih =>
    have hg : getindex src coords = .ok (valOf coords) := hget coords (by simp)
    obtain ⟨dest', hs, hc⟩ := hset dest (valOf coords) idx rfl
    obtain ⟨out, hout, hcout⟩ := ih (fun c hc' => hget c (by simp [hc'])) dest'
      (state + int 1) (state + int 1)
    refine ⟨out, ?_, ?_⟩
    · simp only [gatherLoop, hg, hs, bind, Except.bind]
      exact hout
    · rw [hcout, hc, List.append_assoc, List.singleton_append, List.map_cons]

/-- The generated gather visits the first coordinate fastest, and performs one
write for every combination of selector elements using `_prechecked_iterate` on `LinearIndices`. -/
def GeneratedTraversal : Prop :=
  ∀ (Dest Src V : Type) (getindex : Src → CI → Result V) (setindex : Dest → V → I64 → Result Dest)
    (contents : Dest → List V) (valOf : CI → V) (dest : Dest) (src : Src) (axes : List CI),
    (axes.length : Int) ≤ IntTy.max .i64 →
    contents dest = [] →
    (∀ coords ∈ columnMajor axes, getindex src coords = .ok (valOf coords)) →
    (∀ a v k, ∃ a', setindex a v k = .ok a' ∧ contents a' = contents a ++ [v]) →
    ∃ output : Dest,
      unsafeGetindexBang
        (generateUnsafeGetindexBody (m := Result)
          (fun _ => List.replicate (axes.map List.length).prod (int 1))
          (fun D => .ok (precheckedLinearFirst (fun _ => int 1) D))
          (fun D s => .ok (precheckedLinearNext D s)) id getindex setindex)
        (int axes.length) dest src axes = .ok output ∧
      (contents output).length = (axes.map List.length).prod ∧
      contents output = (columnMajor axes).map valOf ∧
      ∀ axis rest, axes = axis :: rest →
        ((columnMajor axes).filterMap List.head?) = (List.replicate (rest.map List.length).prod axis).flatten

private theorem takeN_length {α : Type} : ∀ (xs : List α), takeN xs xs.length = xs
  | [] => rfl
  | x :: xs => by dsimp [takeN]; rw [takeN_length xs]

private theorem toNat_ofNat (n : Nat) : (n : Int).toNat = n := rfl

private theorem takeN_int_length {α : Type} (xs : List α) (h : (xs.length : Int) ≤ I64Max) :
    takeN xs (int xs.length).val.toNat = xs := by
  rw [int_val xs.length (by omega) (by omega), toNat_ofNat, takeN_length]

theorem generatedTraversal : GeneratedTraversal := by
  intro Dest Src V getindex setindex contents valOf dest src axes hlen hdest hget hset
  have htake := takeN_int_length axes (le_i64Max_of_le_max hlen)
  obtain ⟨out, hout, hcout⟩ := gatherLoop_linear_trace
    (List.replicate (axes.map List.length).prod (int 1))
    getindex setindex contents valOf (fun a v k _ => hset a v k)
    src (columnMajor axes) hget dest (int 1) (int 1)
  rw [hdest, List.nil_append] at hcout
  refine ⟨out, ?_, ?_, hcout, ?_⟩
  · dsimp only [unsafeGetindexBang, generateUnsafeGetindexBody, precheckedLinearFirst,
      bind, Except.bind, pure, Except.pure]
    rw [htake, List.map_id]
    exact hout
  · rw [hcout, List.length_map, columnMajor_length]
  · intro axis rest h
    rw [h]
    exact columnMajor_order axis rest

/-! ## Additional Cartesian algebra, iteration, split, and index-trait invariants -/

private theorem map_const_range (c : I64) : ∀ n : Nat,
    (List.range n).map (fun _ => c) = List.replicate n c
  | 0 => rfl
  | n + 1 => by simp [List.range_succ, map_const_range c n, List.replicate_succ']

private theorem add_zero_type_and_sub_self (a : CI) :
    cartesianAdd a (cartesianZeroType a.length) = a ∧
    cartesianSub a a = cartesianZeroType a.length := by
  unfold cartesianZeroType
  rw [map_const_range]
  induction a with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    unfold cartesianAdd cartesianSub at ih ⊢
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons,
      add_int_zero, sub_self_i64, ih.1, ih.2, and_self]
private theorem flattenDispatch_eq : ∀ (xss : List CI),
    flattenDispatch xss = .ok xss.flatten
  | [] => by rw [flattenDispatch]; rfl
  | [x] => by rw [flattenDispatch]; simp [flattenSingle]
  | h :: x :: xs => by
    have ih := flattenDispatch_eq (x :: xs)
    rw [flattenDispatch]
    unfold flattenCons flattenSingle
    rw [bind_ok, ih, bind_ok]
    rfl

/-- `CartesianIndex` construction, padding, flattening, accessors, coordinate scaling,
Boolean equality, additive identity/inverse for `zero`/`oneunit`, display, disabled
iteration/range errors, and injectivity of 1D `CartesianIndex` hashing when the
coordinate hash is injective. -/
def CartesianAlgebraAndHash : Prop :=
  (∀ (Z : Type) (toI64 : Z → I64) (xs : List Z) (one : Z) (N : Nat)
    (xss : List CI) (v : I64) (j : I64) (a : CI)
    (setidx : CI → I64 → I64 → Result CI),
    cartesianInner (μ := Result) (fun z => .ok (toI64 z)) xs = .ok (xs.map toI64) ∧
    cartesianTuple (μ := Result) (cartesianInner (fun z => .ok (toI64 z))) xs = .ok (xs.map toI64) ∧
    cartesianVarargs (μ := Result) (cartesianInner (fun z => .ok (toI64 z))) xs = .ok (xs.map toI64) ∧
    cartesianSizedVarargs (cartesianInner (fun z => .ok (toI64 z))) xs = .ok (xs.map toI64) ∧
    cartesianSizedIntegers (cartesianInner (fun z => .ok (toI64 z))) xs = .ok (xs.map toI64) ∧
    cartesianPad (fun ys o M => .ok (ys ++ List.replicate (M - ys.length) o))
      (cartesianInner (fun z => .ok (toI64 z))) one N xs =
        .ok ((xs ++ List.replicate (N - xs.length) one).map toI64) ∧
    cartesianDefault (cartesianPad (fun ys o M => .ok (ys ++ List.replicate (M - ys.length) o))
      .ok (int 1) N) = .ok (List.replicate N (int 1)) ∧
    cartesianIdentity a = a ∧
    cartesianToTuple a = a ∧
    ind2subCartesian () a = a ∧
    cartesianPos a = a ∧
    flattenEmpty = ([] : CI) ∧
    flattenSingle (fun x : CI => .ok x) a = .ok a ∧
    cartesianMixed flattenDispatch (cartesianMixedTuple (cartesianTuple (μ := Result) (cartesianInner .ok))) xss =
      .ok xss.flatten ∧
    cartesianLength a = int a.length ∧
    cartesianTypeLength N = int N ∧
    cartesianGetindex tupleGet a j = tupleGet a j ∧
    cartesianFirstindex (fun _ => int 1) a = int 1 ∧
    cartesianLastindex cartesianLength a = int a.length ∧
    cartesianSetindex setidx (cartesianTuple (cartesianInner .ok)) a v j = setidx a v j ∧
    cartesianZeroValue cartesianZeroType a = cartesianZeroType a.length ∧
    cartesianOneValue cartesianOneType a = cartesianOneType a.length) ∧
  (∀ (h : CI) (t : List CI),
    flattenCons (flattenSingle .ok) (fun _ => flattenDispatch t) h t =
      .ok (h :: t).flatten) ∧
  (∀ (Z : Type) (mul : Z → I64 → I64) (s : Z) (a : CI),
    cartesianScaleLeft (fun c x => .ok (mul c x)) (cartesianInner (μ := Result) .ok) s a =
      .ok (a.map (mul s)) ∧
    cartesianScaleRight (cartesianScaleLeft (fun c x => .ok (mul c x)) (cartesianInner (μ := Result) .ok)) a s =
      .ok (a.map (mul s))) ∧
  (∀ (A V T F E : Type) (get : A → CI → V → Result V) (arr : A) (a : CI) (dflt : V)
    (fieldtype : T → String → F) (eltype : F → E) (t : T)
    (convNum : I64 → Result V) (convTup : CI → Result V) (x : I64),
    arrayGetCartesian get arr a dflt = get arr a dflt ∧
    cartesianEltype fieldtype eltype t = eltype (fieldtype t "I") ∧
    cartesianConvertNumber (cartesianGetindex tupleGet) convNum [x] = convNum x ∧
    cartesianConvertTuple convTup a = convTup a) ∧
  (∀ (IO R Z : Type) (print : IO → String → Result IO) (join : IO → CI → String → Result IO)
    (printStep : IO → String → CI → String → CI → String → I64 → String → Result IO)
    (first step : R → CI) (len : R → I64) (io : IO) (a b : CI) (r : R) (z : Z)
    (showIdx : CI → String) (showL : Z → String),
    showCartesian print join io a =
      (do let io ← print io "CartesianIndex("; let io ← join io a ", "; print io ")") ∧
    showCartesianStepRange printStep first step len io r =
      printStep io "StepRangeLen(" (first r) ", " (step r) ", " (len r) ")" ∧
    cartesianIterateDisabled (fun msg => (.error (.errorException msg) : Result CI)) a =
      .error (.errorException "iteration is deliberately unsupported for CartesianIndex. Use `I` rather than `I...`, or use `Tuple(I)...`") ∧
    (cartesianRangeLengthDisabled a b z showIdx showL : Result R) =
      .error (.errorException ("range with a specified length is deliberately unsupported for CartesianIndex arguments. Use StepRangeLen(" ++
        showIdx a ++ ", " ++ showIdx b ++ ", " ++ showL z ++ ") to construct this range")) ∧
    cartesianRangeContainsWrongRank a r = false) ∧
  (∀ a b : CI, cartesianEq a b = true ↔ a = b) ∧
  (∀ N : Nat, (cartesianZeroType N).length = N ∧ (cartesianOneType N).length = N) ∧
  (∀ a : CI, cartesianAdd a (cartesianZeroType a.length) = a ∧
    cartesianSub a a = cartesianZeroType a.length) ∧
  (∀ (hash : I64 → JInt .u64 → JInt .u64),
    (∀ x y s, hash x s = hash y s → x = y) →
    ∀ x y seed, cartesianHash hash [x] seed = cartesianHash hash [y] seed → x = y)

theorem cartesianAlgebraAndHash : CartesianAlgebraAndHash := by
  refine ⟨?_, ?_, ?_, ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
    fun a b => by simp [cartesianEq],
    fun N => by simp [cartesianZeroType, cartesianOneType],
    add_zero_type_and_sub_self, fun hash hinj x y seed h => hinj x y _ h⟩
  · intro Z toI64 xs one N xss v j a setidx
    have hm := mapM_ok_eq_map toI64 xs
    have hm_pad := mapM_ok_eq_map toI64 (xs ++ List.replicate (N - xs.length) one)
    have hm_fl : List.mapM (fun x => (.ok x : Result I64)) xss.flatten = .ok xss.flatten := by
      simpa using mapM_ok_eq_map id xss.flatten
    have hset_eq : cartesianSetindex setidx (cartesianTuple (cartesianInner .ok)) a v j = setidx a v j := by
      unfold cartesianSetindex cartesianTuple cartesianInner cartesianToTuple
      cases setidx a v j with
      | error _ => rfl
      | ok r => dsimp only [bind, Except.bind]; simpa using mapM_ok_eq_map id r
    rw [hset_eq]
    unfold cartesianTuple cartesianVarargs cartesianSizedVarargs cartesianSizedIntegers
      cartesianPad cartesianDefault cartesianInner cartesianIdentity
      ind2subCartesian cartesianPos flattenEmpty flattenSingle cartesianMixed cartesianMixedTuple
      cartesianLength cartesianTypeLength cartesianGetindex cartesianFirstindex
      cartesianLastindex cartesianZeroValue cartesianOneValue
    dsimp only
    simp [cartesianToTuple, List.nil_append, Nat.sub_zero, hm, hm_pad, flattenDispatch_eq, hm_fl,
      bind, Except.bind]
  · intro h t
    unfold flattenCons flattenSingle
    rw [bind_ok, flattenDispatch_eq, bind_ok]
    rfl
  · intro Z mul s a
    have hm := mapM_ok_eq_map (mul s) a
    have hm_id : List.mapM (fun x => (.ok x : Result I64)) (a.map (mul s)) = .ok (a.map (mul s)) := by
      simpa using mapM_ok_eq_map id (a.map (mul s))
    unfold cartesianScaleRight cartesianScaleLeft cartesianInner
    rw [hm, bind_ok, hm_id]
    exact ⟨rfl, rfl⟩
  · intro A V T F E get arr a dflt fieldtype eltype t convNum convTup x
    have ht1 : tupleGet [x] (int 1) = .ok x := tupleGet_one x []
    refine ⟨rfl, rfl, ?_, rfl⟩
    unfold cartesianConvertNumber cartesianGetindex
    rw [ht1, bind_ok]

private theorem mapTupleM_ok_iff {α β γ : Type} (f : α → β → γ) :
    ∀ (xs : List α) (ys : List β),
      mapTupleM (fun x y => (.ok (f x y) : Result γ)) xs ys =
        if xs.length = ys.length then .ok (List.zipWith f xs ys)
        else .error (.argumentError "tuple dimensions differ")
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [mapTupleM, bind_ok, mapTupleM_ok_iff f xs ys, List.length_cons, Nat.succ.injEq]
    by_cases h : xs.length = ys.length <;> simp [h, pure, Except.pure, bind, Except.bind]

private theorem subsetCartesian_refl (isempty : CIs → Bool) : ∀ (a : CIs),
    subsetCartesian isempty (· == ·) a a = true := by
  intro a
  unfold subsetCartesian
  cases isempty a with
  | true => rfl
  | false =>
    simp only [Bool.false_or]
    induction a with
    | nil => rfl
    | cons r rs ih => simp only [List.zipWith_cons_cons, List.all_cons, id_eq, beq_self_eq_true, Bool.true_and, ih]

private theorem split1_and_rest_eq {A : Type} (l : List A) : ∀ (r : List Bool),
    split1Dispatch l r = l.take r.length ∧ splitrestDispatch l r = l.drop r.length := by
  induction l with
  | nil => intro r; cases r <;> exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    intro r
    cases r with
    | nil => exact ⟨rfl, rfl⟩
    | cons b bs =>
      simp only [split1Dispatch, split1Cons, splitrestDispatch, splitrestCons,
        List.length_cons, List.take_succ_cons, List.drop_succ_cons, (ih bs).1, (ih bs).2, and_self]

/-- `CartesianIndices` constructors, `_convert2ind`, `show`, colon range construction,
conversions, rank-mismatch equality/membership, axes, scalar and range indexing, views,
`to_indices`, `in`, `intersect`, and `issubset`. -/
def CartesianIndicesAndRegions : Prop :=
  (∀ (I S J : CI) (iter a b : CIs) (subrange : Rng → I64 → Rng) (inter : Rng → Rng → Rng),
    cartesianColon (fun lo hi => .ok (unitRange lo hi)) I J =
      (if I.length = J.length then .ok (List.zipWith unitRange I J)
       else .error (.argumentError "tuple dimensions differ")) ∧
    (I.length = S.length →
      cartesianStepColon (fun lo st hi => .ok ({ start := lo, step := st, len := hi.val.toNat } : Rng)) I S J =
        (if I.length = J.length then
          .ok (List.zipWith (fun pair hi => ({ start := pair.1, step := pair.2, len := hi.val.toNat } : Rng)) (I.zip S) J)
         else .error (.argumentError "tuple dimensions differ"))) ∧
    cartesianIndicesGetindex (fun _ _ => .ok ()) (fun r i => .ok (r.start + (i - int 1) * r.step)) iter I =
      (if iter.length = I.length then .ok (List.zipWith (fun r i => r.start + (i - int 1) * r.step) iter I)
       else .error (.argumentError "tuple dimensions differ")) ∧
    cartesianIndicesGetindex (fun _ _ => .error .boundsError) (fun r i => .ok (r.start + (i - int 1) * r.step)) iter I =
      .error .boundsError ∧
    cartesianIndicesGetindexRanges (fun _ _ => .ok ()) (fun r i => .ok (subrange r i)) iter I =
      (if iter.length = I.length then .ok (List.zipWith subrange iter I)
       else .error (.argumentError "tuple dimensions differ")) ∧
    intersectCartesian (fun r1 r2 => .ok (inter r1 r2)) a b =
      (if a.length = b.length then .ok (List.zipWith inter a b)
       else .error (.argumentError "tuple dimensions differ")) ∧
    subsetCartesian (fun rs => rs.any (·.len == 0)) (· == ·) a a = true ∧
    subsetCartesian (fun rs => rs.any (·.len == 0)) (· == ·) a b =
      (a.any (·.len == 0) || (List.zipWith (· == ·) a b).all id) ∧
    cartesianIndicesContains [] [] = true ∧
    ∀ (i : I64) (is : CI) (r : Rng) (rs : CIs),
      cartesianIndicesContains (i :: is) (r :: rs) = (r.contains i && cartesianIndicesContains is rs)) ∧
  (∀ (A AX Tail O : Type) (toIdx : Rng → O) (toTail : List AX → List Tail → List O)
    (arr : A) (inds : List AX) (head : CIs) (head0 : O) (tail : List Tail),
    toIndicesCartesianRegion (splitTuple split1Dispatch splitrestDispatch)
      (fun _ r => .ok (toIdx r)) (fun _ rest tl => .ok (toTail rest tl)) arr inds head tail =
        .ok (head.map toIdx ++ toTail (inds.drop head.length) tail) ∧
    toIndicesCartesianRegionZero (fun _ rest tl => .ok (toTail rest tl)) arr inds head0 tail =
      .ok (head0 :: toTail inds tail)) ∧
  (∀ (R A U T IO : Type) (toRng : R → Rng) (rs : List R) (sz : CI) (arr : A) (axesOf : A → CIs)
    (toU : Rng → U) (prom : R → R → T) (r1 r2 : R) (r : Rng) (iter _C : CIs) (_I : CI)
    (_subR : Rng → Rng → Rng) (print : IO → String → Result IO) (showIO : IO → CIs → Result IO) (io : IO),
    cartesianIndicesEmpty = ([] : CIs) ∧
    cartesianIndicesRanges (fun x => .ok (toRng x)) rs = .ok (rs.map toRng) ∧
    cartesianIndicesMixed (convert2indInteger (fun n => .ok (unitRange (int 1) n)))
      (cartesianIndicesRanges .ok) sz = .ok (sz.map (unitRange (int 1))) ∧
    cartesianIndicesIndex (cartesianIndicesMixed
      (convert2indInteger (fun n => .ok (unitRange (int 1) n))) (cartesianIndicesRanges .ok)) sz =
      .ok (sz.map (unitRange (int 1))) ∧
    cartesianIndicesArray axesOf (cartesianIndicesRanges .ok) arr = .ok (axesOf arr) ∧
    convert2indBool (fun (b : JInt .i8) => unitRange (int 1) (int b.val)) true = unitRange (int 1) (int 1) ∧
    convert2indBool (fun (b : JInt .i8) => unitRange (int 1) (int b.val)) false = unitRange (int 1) (int 0) ∧
    convert2indUnitRange (·.start) Rng.last (fun lo hi => .ok (unitRange lo hi)) r =
      .ok (unitRange r.start r.last) ∧
    convert2indOrdinal (·.start) Rng.last (·.step)
      (fun lo st hi => .ok ({ start := lo, step := st, len := hi.val.toNat } : Rng)) r =
      .ok ({ start := r.start, step := r.step, len := r.last.val.toNat } : Rng) ∧
    xformIndex r = r ∧
    xformOneTo Rng.last r = r.last ∧
    showCartesianIndices print showIO xformIndex io iter =
      (do let io ← print io "CartesianIndices("; let io ← showIO io iter; print io ")") ∧
    showCartesianIndicesPlain showIO io iter = showIO io iter ∧
    cartesianIndicesPromote prom r1 r2 = prom r1 r2 ∧
    cartesianIndicesConvertEmpty iter = ([] : CIs) ∧
    cartesianIndicesConvertRanges (fun x => .ok (toU x)) iter = .ok (iter.map toU) ∧
    cartesianIndicesConvertAbstractUnit (cartesianIndicesConvertRanges .ok) iter = .ok iter ∧
    cartesianIndicesConvertUnitInt (cartesianIndicesConvertRanges .ok) (fun x => .ok (toU x)) iter =
      .ok (iter.map toU) ∧
    cartesianIndicesConvertUnit (cartesianIndicesConvertRanges .ok) (fun x => .ok (toU x)) iter =
      .ok (iter.map toU) ∧
    cartesianIndicesConvertVarargAbstractUnitInt (cartesianIndicesConvertRanges .ok) iter = .ok iter ∧
    cartesianIndicesConvertVarargAbstractUnit (cartesianIndicesConvertRanges .ok) iter = .ok iter ∧
    cartesianIndicesConvertVarargUnitInt (cartesianIndicesConvertRanges .ok) iter = .ok iter ∧
    cartesianIndicesConvertVarargUnit (cartesianIndicesConvertRanges .ok) iter = .ok iter ∧
    cartesianIndicesConvert (cartesianIndicesConvertRanges .ok) (cartesianIndicesRanges .ok) iter = .ok iter) ∧
  (∀ (A : Type) (arr : A) (axesOf : A → CIs) (iter C : CIs) (I : CI) (subR : Rng → Rng → Rng),
    cartesianIndicesEqWrongRank iter C = false ∧
    cartesianIndicesAxes (fun x => unitRange (int 1) (int x.len)) iter = regionIndexAxes iter ∧
    cartesianIndicesHasOffset (fun it => it.any (fun x => x.start != int 1)) iter =
      iter.any (fun x => x.start != int 1) ∧
    cartesianIndicesGetindexZero iter = ([] : CI) ∧
    cartesianIndicesGetindexRegion (cartesianIndicesGetindexRanges (fun _ _ => .ok ())
      (fun x c => .ok (subR x c))) iter C =
        (if iter.length = C.length then .ok (List.zipWith subR iter C)
         else .error (.argumentError "tuple dimensions differ")) ∧
    cartesianIndicesGetindexZeroRegion iter C = iter ∧
    cartesianIndicesViewRanges (cartesianIndicesGetindexRanges (fun _ _ => .ok ())
      (fun x _ => .ok x)) iter I =
        (if iter.length = I.length then .ok (List.zipWith (fun x _ => x) iter I)
         else .error (.argumentError "tuple dimensions differ")) ∧
    cartesianIndicesViewRegion (cartesianIndicesGetindexRegion
      (cartesianIndicesGetindexRanges (fun _ _ => .ok ()) (fun x c => .ok (subR x c)))) iter C =
        (if iter.length = C.length then .ok (List.zipWith subR iter C)
         else .error (.argumentError "tuple dimensions differ")) ∧
    eachindexCartesian axesOf arr = axesOf arr ∧
    cartesianIndicesSize (fun x => int x.len) iter = iter.map (fun x => int x.len) ∧
    cartesianIndicesStep iter = iter.map (·.step) ∧
    cartesianIndicesContainsWrongRank I iter = false ∧
    cartesianIndicesCopy iter = iter)

theorem cartesianIndicesAndRegions : CartesianIndicesAndRegions := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I S J iter a b subrange inter
    refine ⟨mapTupleM_ok_iff unitRange I J, fun hIS => ?_,
      by simpa [cartesianIndicesGetindex, bind_ok, pure, Except.pure] using
        mapTupleM_ok_iff (fun (r : Rng) (i : I64) => r.start + (i - int 1) * r.step) iter I,
      rfl,
      by simpa [cartesianIndicesGetindexRanges, bind_ok, pure, Except.pure] using
        mapTupleM_ok_iff subrange iter I,
      mapTupleM_ok_iff inter a b, subsetCartesian_refl _ a, rfl, rfl, fun _ _ _ _ => rfl⟩
    unfold cartesianStepColon
    have hlen : (I.zip S).length = I.length := by simp [hIS]
    dsimp only
    rw [mapTupleM_ok_iff (fun (pair : I64 × I64) (hi : I64) => ({ start := pair.1, step := pair.2, len := hi.val.toNat } : Rng)) (I.zip S) J, hlen]
  · intro A AX Tail O toIdx toTail arr inds head head0 tail
    have hsp := split1_and_rest_eq inds (List.replicate head.length true)
    simp only [List.length_replicate] at hsp
    unfold toIndicesCartesianRegion toIndicesCartesianRegionZero splitTuple
    dsimp only
    rw [hsp.2, mapM_ok_eq_map toIdx head, bind_ok]
    exact ⟨rfl, rfl⟩
  · intro R A U T IO toRng rs sz arr axesOf toU prom r1 r2 r iter C I subR print showIO io
    have hrs := mapM_ok_eq_map toRng rs
    have hsz := mapM_ok_eq_map (unitRange (int 1)) sz
    have hsz_ok : List.mapM (fun x => (.ok x : Result Rng)) (sz.map (unitRange (int 1))) =
        .ok (sz.map (unitRange (int 1))) := by simpa using mapM_ok_eq_map id (sz.map (unitRange (int 1)))
    have hit_ok : List.mapM (fun x => (.ok x : Result Rng)) iter = .ok iter := by
      simpa using mapM_ok_eq_map id iter
    have hit_u := mapM_ok_eq_map toU iter
    have hax_ok : List.mapM (fun x => (.ok x : Result Rng)) (axesOf arr) = .ok (axesOf arr) := by
      simpa using mapM_ok_eq_map id (axesOf arr)
    have hb1 : convert2indBool (fun (b : JInt .i8) => unitRange (int 1) (int b.val)) true =
        unitRange (int 1) (int 1) := by decide
    have hb0 : convert2indBool (fun (b : JInt .i8) => unitRange (int 1) (int b.val)) false =
        unitRange (int 1) (int 0) := by decide
    rw [hb1, hb0]
    unfold cartesianIndicesEmpty cartesianIndicesRanges cartesianIndicesMixed
      cartesianIndicesIndex cartesianIndicesArray convert2indInteger
      convert2indUnitRange convert2indOrdinal xformIndex xformOneTo showCartesianIndices
      showCartesianIndicesPlain cartesianIndicesPromote cartesianIndicesConvertEmpty
      cartesianIndicesConvertRanges cartesianIndicesConvertAbstractUnit
      cartesianIndicesConvertUnitInt cartesianIndicesConvertUnit
      cartesianIndicesConvertVarargAbstractUnitInt cartesianIndicesConvertVarargAbstractUnit
      cartesianIndicesConvertVarargUnitInt cartesianIndicesConvertVarargUnit
      cartesianIndicesConvert
    dsimp only
    simp [hrs, hsz, hsz_ok, hit_ok, hax_ok, hit_u, List.map_id', bind_ok]
  · intro A arr axesOf iter C I subR
    have hreg : cartesianIndicesGetindexRegion (cartesianIndicesGetindexRanges (fun _ _ => .ok ())
        (fun x c => .ok (subR x c))) iter C =
        (if iter.length = C.length then .ok (List.zipWith subR iter C)
         else .error (.argumentError "tuple dimensions differ")) := by
      simpa [cartesianIndicesGetindexRegion, cartesianIndicesGetindexRanges, bind_ok, pure, Except.pure] using
        mapTupleM_ok_iff subR iter C
    have hvreg : cartesianIndicesViewRegion (cartesianIndicesGetindexRegion
        (cartesianIndicesGetindexRanges (fun _ _ => .ok ()) (fun x c => .ok (subR x c)))) iter C =
        (if iter.length = C.length then .ok (List.zipWith subR iter C)
         else .error (.argumentError "tuple dimensions differ")) := hreg
    have hv : cartesianIndicesViewRanges (cartesianIndicesGetindexRanges (fun _ _ => .ok ())
        (fun x _ => .ok x)) iter I =
        (if iter.length = I.length then .ok (List.zipWith (fun x _ => x) iter I)
         else .error (.argumentError "tuple dimensions differ")) := by
      simpa [cartesianIndicesViewRanges, cartesianIndicesGetindexRanges, bind_ok, pure, Except.pure] using
        mapTupleM_ok_iff (fun (x : Rng) (_ : I64) => x) iter I
    rw [hreg, hvreg, hv]
    unfold cartesianIndicesEqWrongRank cartesianIndicesAxes
      cartesianIndicesHasOffset cartesianIndicesGetindexZero
      cartesianIndicesGetindexZeroRegion
      eachindexCartesian cartesianIndicesSize cartesianIndicesStep
      cartesianIndicesContainsWrongRank cartesianIndicesCopy regionIndexAxes
    simp [cartesianIndicesAxes]

/-- `Base.split` on tuples, `CartesianIndex`, and `CartesianIndices` partitions into `take N`
and `drop N`; zero-rank iteration yields `CartesianIndex()` once then stops; `inc`/`dec` and
`nextind`/`prevind` advance and invert coordinates along `CartesianIndices`; and partition
and SIMD iterators obey their exact step, boundary skip/length, and outer/inner range formulas. -/
def CartesianIterationAndSplit : Prop :=
  (∀ (A : Type) (xs : List A) (I : CI) (R : CIs) (n : Nat),
    splitTuple split1Dispatch splitrestDispatch xs n = (xs.take n, xs.drop n) ∧
    splitCartesian (splitTuple split1Dispatch splitrestDispatch) I n = (I.take n, I.drop n) ∧
    splitCartesianIndices (splitTuple split1Dispatch splitrestDispatch) R n = (R.take n, R.drop n)) ∧
  (cartesianIterateZero false = some ([], true) ∧ cartesianIterateZero true = none ∧
   reverseIterateZero false = some ([], true) ∧ reverseIterateZero true = none) ∧
  (∀ (state : CI) (indices : CIs),
    cartesianInc increment state indices = (increment state indices).2 ∧
    cartesianDec decrement state indices = (decrement state indices).2 ∧
    nextindCartesian id (cartesianInc increment) indices state = (increment state indices).2 ∧
    previndCartesian id (cartesianDec decrement) indices state = (decrement state indices).2) ∧
  (∀ (R : CIs), (∀ r ∈ R, r.WF) → ∀ k : Nat, k + 1 < (elems R).length →
    ∀ s s' : CI, (elems R)[k]? = some s → (elems R)[k + 1]? = some s' →
      nextindCartesian id (cartesianInc increment) R s = s' ∧
      previndCartesian id (cartesianDec decrement) R s' = s) ∧
  (∀ (iter : CIs) (state : CI) (n len : I64),
    partitionIterateFirst List.isEmpty cartesianIndicesFirst ([] : CIs) = none ∧
    (iter ≠ [] →
      partitionIterateFirst List.isEmpty cartesianIndicesFirst iter =
        some (cartesianIndicesFirst iter, (cartesianIndicesFirst iter, int 1))) ∧
    (n.val ≥ len.val →
      partitionIterateNext (fun _ => len) id (cartesianInc increment) iter state n = none) ∧
    (n.val < len.val →
      partitionIterateNext (fun _ => len) id (cartesianInc increment) iter state n =
        some ((increment state iter).2, ((increment state iter).2, n + int 1)))) ∧
  (∀ (q r axisFirst i mi : I64),
    partitionSplitdim1 (fun _ _ => .ok (q, r)) axisFirst i mi = .ok (q + int 1, r + axisFirst)) ∧
  (∀ (af al fl fr ol i : I64) (fO lO I : CI),
    partitionSkipLength af al fl fr ol i I =
      ((if i == int 1 then fl else af) - af,
       (if i == ol then fr else al) - (if i == int 1 then fl else af) + int 1, I) ∧
    partitionSkipLength2 af al fl fr fO lO I =
      ((if I == fO then fl else af) - af,
       (if I == lO then fr else al) - (if I == fO then fl else af) + int 1, I)) ∧
  (∀ (T E S R : Type) (elty itelty : T → E) (subty : E → T → Bool → S) (urty : E → R) (t : T)
    (r1 r2 : Rng) (oci : CIs) (I : CI) (i1 skip len n pf pl ol mi1 mi2 : I64)
    (enumF : CIs → List (I64 × CI)) (elemsF : CIs → List CI),
    simdOuterZero oci = oci ∧
    simdOuter (r1 :: oci) = oci ∧
    simdInnerZero oci I = int 1 ∧
    simdInner (fun r => int r.len) r1 oci I = int r1.len ∧
    simdIndexZero oci I i1 = cartesianIndicesFirst oci ∧
    simdIndex (fun r k => .ok (r.start + (k - int 1) * r.step)) (fun _ => int 1) r1 oci I i1 =
      .ok ((r1.start + ((i1 + int 1) - int 1) * r1.step) :: I) ∧
    partitionEltypeLinear elty subty t = subty (elty t) t true ∧
    partitionEltypeCartesian elty subty t = subty (elty t) t false ∧
    partitionIteratorEltype itelty t = itelty t ∧
    partitionEltypeOneTo elty urty t = urty (elty t) ∧
    partitionEltypeRange t = t ∧
    partitionRangeIteratorEltype itelty t = itelty t ∧
    partitionSimdInner () (skip, len, I) = len ∧
    partitionSimdIndex id (fun _ J k => simdIndex (fun r m => .ok (r.start + (m - int 1) * r.step)) (fun _ => int 1) r1 oci J k)
      (r1 :: oci) (skip, len, I) n = .ok ((r1.start + (((n + skip) + int 1) - int 1) * r1.step) :: I) ∧
    partitionSimdOuter (fun _ => [mi1]) (fun _ => r1 :: oci) (fun _ => r1) (·.start) Rng.last
      (fun _ => pf) (fun _ => pl) (fun x _ => .ok (x, int 0)) (fun _ => int 1)
      (fun rs _ _ => .ok rs) (fun rs _ _ => .ok rs) enumF (fun _ => ol) () =
        .ok ((enumF oci).map fun (i, J) =>
          partitionSkipLength r1.start r1.last (int 0 + r1.start) (int 0 + r1.start) ol i J) ∧
    partitionSimdOuter2 (fun _ => [mi1, mi2]) (fun _ => [r1, r2]) id (fun _ => r1) (·.start) Rng.last
      (fun _ => pf) (fun _ => pl) (fun _ _ x => .ok (x, x)) (fun r _ _ => .ok r) elemsF () =
        .ok ((elemsF [r2]).map fun J =>
          partitionSkipLength2 r1.start r1.last pf pl
            (cartesianIndicesFirst [r2]) (cartesianIndicesLast [r2]) J))

theorem cartesianIterationAndSplit : CartesianIterationAndSplit := by
  refine ⟨?_, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩, ?_⟩
  · intro A xs I R n
    have hxs := split1_and_rest_eq xs (List.replicate n true)
    have hI := split1_and_rest_eq I (List.replicate n true)
    have hR := split1_and_rest_eq R (List.replicate n true)
    simp only [List.length_replicate] at hxs hI hR
    unfold splitCartesian splitCartesianIndices splitTuple
    dsimp only
    rw [hxs.1, hxs.2, hI.1, hI.2, hR.1, hR.2]
    exact ⟨rfl, rfl, rfl⟩
  · intro R hR k hk s s' hs hs'
    have hfw := fw R hR k s hs
    have hbw := bw R hR (k + 1) s' hs'
    rw [hs'] at hfw
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hbw
    rw [hs] at hbw
    unfold opt at hfw hbw
    unfold nextindCartesian previndCartesian cartesianInc cartesianDec
    dsimp only [id]
    constructor
    · cases hinc : increment s R with
      | mk valid next =>
        rw [hinc] at hfw
        cases valid with
        | false => simp at hfw
        | true => simp at hfw; exact hfw
    · cases hdec : decrement s' R with
      | mk valid prev =>
        rw [hdec] at hbw
        cases valid with
        | false => simp at hbw
        | true => simp at hbw; exact hbw
  · intro iter state n len
    refine ⟨rfl, fun hne => ?_, fun hge => ?_, fun hlt => ?_⟩
    · unfold partitionIterateFirst
      cases iter with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    · unfold partitionIterateNext
      have h : n ≥ len := hge
      rw [ite_eq_left h]
    · unfold partitionIterateNext
      have h : ¬ (n ≥ len) := by change ¬ (len.val ≤ n.val); omega
      rw [ite_eq_right h]; rfl
  · intro T E S R elty itelty subty urty t r1 r2 oci I i1 skip len n pf pl ol mi1 mi2 enumF elemsF
    unfold partitionSimdOuter partitionSimdOuter2 partitionSkipLength partitionSkipLength2
      simdOuterZero simdOuter simdInnerZero simdInner simdIndexZero simdIndex
      partitionEltypeLinear partitionEltypeCartesian partitionIteratorEltype
      partitionEltypeOneTo partitionEltypeRange partitionRangeIteratorEltype
      partitionSimdInner partitionSimdIndex
    dsimp only [id]
    rw [tupleGet_one, tupleGet_two]
    simp [bind_ok, pure, Except.pure, List.tail_cons]

private theorem isassigned_eq_contains (iter : CIs) : ∀ (I : CI),
    iter.length = I.length →
    cartesianIndicesIsassigned Rng.contains iter I = cartesianIndicesContains I iter := by
  induction iter with
  | nil =>
    intro I h
    cases I with
    | nil => rfl
    | cons _ _ => simp at h
  | cons r rs ih =>
    intro I h
    cases I with
    | nil => simp at h
    | cons i is =>
      have ih' := ih is (Nat.succ.inj h)
      unfold cartesianIndicesIsassigned cartesianIndicesContains at ih' ⊢
      simp only [List.zip_cons_cons, List.zipWith_cons_cons, List.all_cons, id_eq, ih']

private theorem checkBooleanAxes_eq_beq (oneToOne : Rng) (is : CIs) : ∀ (as_ : CIs),
    checkBooleanAxesDispatch oneToOne is as_ =
      (if is.length ≤ as_.length then
        (List.zipWith (· == ·) is (as_.take is.length)).all id &&
          (as_.drop is.length).all (· == oneToOne)
       else false) := by
  induction is with
  | nil =>
    intro as_
    simp [checkBooleanAxesDispatch, checkBooleanAxesEmpty]
  | cons i is ih =>
    intro as_
    cases as_ with
    | nil => simp [checkBooleanAxesDispatch]
    | cons a as_ =>
      simp only [checkBooleanAxesDispatch, checkBooleanAxesCons, List.length_cons,
        Nat.add_le_add_iff_right, List.take_succ_cons, List.drop_succ_cons,
        List.zipWith_cons_cons, List.all_cons, id_eq, ih as_]
      by_cases hle : is.length ≤ as_.length
      · simp only [hle, ite_true, Bool.and_assoc]
      · simp only [hle, ite_false, Bool.and_false]

private theorem forIn_collect_append (xs : List CI) : ∀ (acc : List CI) (i : I64),
    (do
      let mut dest := acc
      let mut idx := i
      for a in xs do
        idx := idx + int 1
        dest ← (.ok (dest ++ [a]) : Result (List CI))
      return dest) = .ok (acc ++ xs) := by
  induction xs with
  | nil =>
    intro acc i
    simp [pure, Except.pure, bind, Except.bind]
  | cons a xs ih =>
    intro acc i
    have ih' := ih (acc ++ [a]) (i + int 1)
    dsimp only at ih' ⊢
    simp only [List.forIn_cons, pure, Except.pure, bind, Except.bind] at ih' ⊢
    rw [ih', List.append_assoc, List.singleton_append]

/-- Step-range membership for `CartesianIndex` (empty, constant-step, and nonzero-step search),
`isassigned` agreement with `in`, multi-array `eachindex` axis-agreement check, `LinearIndices`
unit-step check, full `collect` on `CartesianIndices`, index-trait rank/length/shape equations
for arbitrary tail callbacks, and full `_check_boolean_axes` characterization across all ranks. -/
def IndexTraitsAndQueries : Prop :=
  (∀ (r : CIs) (x : CI) (found : Option I64) (elemAt : I64 → CI),
    cartesianRangeContains (fun _ => true) cartesianIndicesFirst cartesianIndicesStep
      cartesianIndicesLast (fun _ _ _ _ => .ok found) (fun _ n => .ok (elemAt n)) x r = .ok false ∧
    cartesianRangeContains (fun _ => false) (fun _ => [int 1]) (fun _ => [int 0])
      cartesianIndicesLast (fun _ _ _ _ => .ok found) (fun _ n => .ok (elemAt n)) [int 1] r = .ok true ∧
    (∀ k : I64,
      cartesianRangeContains (fun _ => false) (fun _ => [int 1]) (fun _ => [int 2])
        (fun _ => [int 5]) (fun _ _ _ _ => .ok (some k)) (fun _ n => .ok (elemAt n)) [int 3] r =
        .ok (elemAt k == [int 3]))) ∧
  (∀ (iter : CIs) (I : CI), iter.length = I.length →
    cartesianIndicesIsassigned Rng.contains iter I = cartesianIndicesContains I iter) ∧
  (∀ (a : CIs) (bs : List CIs),
    eachindexCartesianMany id (cartesianIndicesRanges .ok) (fun _ _ => .error .dimensionMismatch) a bs =
      if bs.all (· == a) then .ok a else .error .dimensionMismatch) ∧
  (∀ (inds : CIs) (tyName : String),
    linearIndicesUnit (fun rs => linearIndices unitRange .ok rs (fun _ => tyName)) inds =
      linearIndices unitRange .ok inds (fun _ => tyName) ∧
    linearIndices unitRange (linearIndicesUnit .ok) inds (fun _ => tyName) =
      if inds.all (fun r => r.step.val == 1) then
        .ok (inds.map fun rng => unitRange rng.start rng.last)
      else .error (.argumentError ("LinearIndices for " ++ tyName ++ " with non-1 step size is not yet supported."))) ∧
  (∀ (inds : CIs),
    collectCartesianUnit regionIndexAxes
      (fun _ it => collectCartesian (fun _ => .ok ([] : List CI))
        (cartesianIndicesSize (fun r => int r.len))
        (fun rs => columnMajor (rs.map Rng.elems))
        (fun acc x _ => .ok (acc ++ [x])) it)
      inds = .ok (columnMajor (inds.map Rng.elems)) ∧
    collectCartesian (fun _ => .ok ([] : List CI)) (cartesianIndicesSize (fun r => int r.len))
      (fun rs => columnMajor (rs.map Rng.elems))
      (fun acc x _ => .ok (acc ++ [x])) inds = .ok (columnMajor (inds.map Rng.elems))) ∧
  (∀ (S A : Type) (axesOf : A → CIs) (sizeOf : A → CI) (lenOf : A → I64)
    (s : S) (head : CI) (a : A) (tail : List (IndexTraitItem S A)) (rest : List (Sum S A)) (N : Nat),
    indexNdimsEmpty = ([] : List Bool) ∧
    indexDimsumEmpty = ([] : List Bool) ∧
    indexLengthsEmpty = ([] : CI) ∧
    indexShapeEmpty = ([] : CIs) ∧
    indexSizesEmpty = ([] : CI) ∧
    indexNdimsScalar indexNdimsDispatch (IndexTraitItem.scalar s : IndexTraitItem S A) [] = [true] ∧
    indexNdimsScalar indexNdimsDispatch (IndexTraitItem.scalar s) tail = true :: indexNdimsDispatch tail ∧
    (indexNdimsCartesian indexNdimsDispatch head tail).length = head.length + (indexNdimsDispatch tail).length ∧
    (indexNdimsCartesianArray indexNdimsDispatch N a tail).length = N + (indexNdimsDispatch tail).length ∧
    indexDimsumScalar indexDimsumDispatch (IndexTraitItem.scalar s : IndexTraitItem S A) [] = [] ∧
    indexDimsumScalar indexDimsumDispatch (IndexTraitItem.scalar s) tail = indexDimsumDispatch tail ∧
    indexDimsumColon indexDimsumDispatch tail = true :: indexDimsumDispatch tail ∧
    indexDimsumMask indexDimsumDispatch a tail = true :: indexDimsumDispatch tail ∧
    (indexDimsumArray indexDimsumDispatch N a tail).length = N + (indexDimsumDispatch tail).length ∧
    indexLengthsScalar (indexLengthsDispatch lenOf) s ([] : List (Sum S A)) = [int 1] ∧
    indexLengthsScalar (indexLengthsDispatch lenOf) s rest = int 1 :: indexLengthsDispatch lenOf rest ∧
    indexLengthsArray lenOf (indexLengthsDispatch lenOf) a rest = lenOf a :: indexLengthsDispatch lenOf rest ∧
    indexShapeScalar (indexShapeDispatch axesOf) s ([] : List (Sum S A)) = ([] : CIs) ∧
    indexShapeScalar (indexShapeDispatch axesOf) s rest = indexShapeDispatch axesOf rest ∧
    indexShapeArray axesOf (indexShapeDispatch axesOf) a rest = axesOf a ++ indexShapeDispatch axesOf rest ∧
    indexSizesScalar (indexSizesDispatch sizeOf) s ([] : List (Sum S A)) = ([] : CI) ∧
    indexSizesScalar (indexSizesDispatch sizeOf) s rest = indexSizesDispatch sizeOf rest ∧
    indexSizesArray sizeOf (indexSizesDispatch sizeOf) a rest = sizeOf a ++ indexSizesDispatch sizeOf rest) ∧
  (∀ (oneToOne : Rng) (is as_ : CIs),
    checkBooleanAxesDispatch oneToOne is as_ =
      (if is.length ≤ as_.length then
        (List.zipWith (· == ·) is (as_.take is.length)).all id &&
          (as_.drop is.length).all (· == oneToOne)
       else false))

theorem indexTraitsAndQueries : IndexTraitsAndQueries := by
  refine ⟨?_, isassigned_eq_contains, ?_, ?_, ?_, ?_, checkBooleanAxes_eq_beq⟩
  · intro r x found elemAt
    refine ⟨rfl, ?_, fun k => ?_⟩
    · unfold cartesianRangeContains
      have hst : tupleGet [int 0] (int 1) = .ok (int 0) := tupleGet_one _ []
      have hz : ¬ ((int 0).val != 0) = true := by rw [int_zero]; decide
      have h01 : int (((0 : Nat) : Int) + 1) = int 1 := rfl
      simp only [List.length_singleton, List.range_one, List.forIn_cons, List.forIn_nil,
        h01, hst, bind_ok, hz, pure, Except.pure, beq_self_eq_true]
      rfl
    · unfold cartesianRangeContains
      have hst : tupleGet [int 2] (int 1) = .ok (int 2) := tupleGet_one _ []
      have hnz : ((int 2).val != 0) = true := by rw [int_two]; decide
      have hx : tupleGet [int 3] (int 1) = .ok (int 3) := tupleGet_one _ []
      have hf : tupleGet [int 1] (int 1) = .ok (int 1) := tupleGet_one _ []
      have hl : tupleGet [int 5] (int 1) = .ok (int 5) := tupleGet_one _ []
      have h01 : int (((0 : Nat) : Int) + 1) = int 1 := rfl
      simp only [List.length_singleton, List.range_one, List.forIn_cons, List.forIn_nil,
        h01, hst, bind_ok, hnz, ite_true, hx, hf, hl]
      rfl
  · intro a bs
    have ha : List.mapM (fun x => (.ok x : Result Rng)) a = .ok a := by simpa using mapM_ok_eq_map id a
    unfold eachindexCartesianMany cartesianIndicesRanges
    by_cases h : bs.all (· == a) = true <;> simp [h, ha, bind, Except.bind]
  · intro inds tyName
    refine ⟨rfl, ?_⟩
    unfold linearIndices linearIndicesUnit
    by_cases h : inds.all (fun r => r.step.val == 1) = true <;>
      simp [h, throw, throwThe, MonadExceptOf.throw]
  · intro inds
    have hc : collectCartesian (fun _ => .ok ([] : List CI)) (cartesianIndicesSize (fun r => int r.len))
        (fun rs => columnMajor (rs.map Rng.elems)) (fun acc x _ => .ok (acc ++ [x])) inds =
        .ok (columnMajor (inds.map Rng.elems)) := by
      unfold collectCartesian
      rw [bind_ok, forIn_collect_append (columnMajor (inds.map Rng.elems)) [] (int 0), List.nil_append]
    exact ⟨hc, hc⟩
  · intro S A axesOf sizeOf lenOf s head a tail rest N
    simp [indexNdimsDispatch, indexDimsumDispatch, indexLengthsDispatch, indexShapeDispatch, indexSizesDispatch,
      indexNdimsEmpty, indexDimsumEmpty, indexLengthsEmpty, indexShapeEmpty, indexSizesEmpty,
      indexNdimsScalar, indexNdimsCartesian, indexNdimsCartesianArray,
      indexDimsumScalar, indexDimsumColon, indexDimsumMask, indexDimsumArray,
      indexLengthsScalar, indexLengthsArray, indexShapeScalar, indexShapeArray,
      indexSizesScalar, indexSizesArray]

/-- Atomic memory indexing, Cartesian and boolean-mask `checkbounds`/`checkindex`,
`LogicalIndex` constructors/collection/BitArray iteration, `ensure_indexable`,
`to_indices`/`uncolon`, `_prechecked_iterate`, and multidimensional `getindex`/`setindex!`
with `_maybe_reshape` and `_generate_unsafe_setindex!_body`. -/
def LogicalAndMultidimIndexing : Prop :=
  (∀ (M Args I O : Type) (toIdx : M → List I → CI) (callC : M → Args → CI → Result O)
    (callL : M → Args → I64 → Result O) (toLin : M → CI → I64) (toSub : M → CI → CI)
    (isLin : M → Bool) (mem : M) (args : Args) (is : List I) (ci : CI),
    atomicMixed (toIndicesMixed (AX := Rng) (fun m _ xs => .ok (toIdx m xs))) callC mem args is = callC mem args (toIdx mem is) ∧
    atomicCartesian callC mem args ci = callC mem args ci ∧
    atomicIntegers (toIndicesMixed (AX := Rng) (fun m _ xs => .ok (toIdx m xs))) isLin (fun m c => .ok (toLin m c))
      (fun m c => .ok (toSub m c)) callL callC mem args is =
        (if isLin mem then callL mem args (toLin mem (toIdx mem is))
         else callC mem args (toSub mem (toIdx mem is)))) ∧
  (∀ (A AX I R M V : Type) [BEq AX] (axes : A → List AX) (axes1 : M → AX)
    (cbIA : List AX → List I → Bool) (cbRng : CIs → List I → Bool) (ciC : List AX → CI → Bool)
    (cbR : List AX → List R → Bool) (cbCIs : List AX → CIs → Bool)
    (eachLin : A → AX) (ndimsM : M → Nat)
    (isemptyR : R → Bool) (firstR lastR : R → CI) (toIdx : A → List I → CI)
    (getA : A → CI → Result V) (setA : A → V → CI → Result A)
    (a : A) (v : V) (inds : List AX) (ax : AX) (headC : CI) (headI : I) (tailI : List I)
    (tailR : List R) (rng : R) (cis : CIs) (oneToOne : Rng) (axesRng maskRng : CIs)
    (L : LogicalIndex M) (mask : M) (N : Nat),
    checkboundsCartesian axes
      (fun axL cs => match cs with
        | [] => true
        | h :: t => checkboundsIndicesCartesian (checkindexCartesian ciC) (fun _ _ => true) axL h t)
      a headC = (ciC ((axes a).take headC.length) headC && true) ∧
    checkboundsIndicesCartesian (checkindexCartesian ciC) cbIA inds headC tailI =
      (ciC (inds.take headC.length) headC && cbIA (inds.drop headC.length) tailI) ∧
    checkindexCartesian ciC inds headC = ciC inds headC ∧
    checkindexCartesianRange isemptyR firstR lastR (checkindexCartesian ciC) inds rng =
      (isemptyR rng || (ciC inds (firstR rng) && ciC inds (lastR rng))) ∧
    arrayGetMixed (toIndicesMixed (AX := Rng) (fun x _ xs => .ok (toIdx x xs))) getA a headI tailI =
      getA a (toIdx a (headI :: tailI)) ∧
    arraySetMixed (toIndicesMixed (AX := Rng) (fun x _ xs => .ok (toIdx x xs))) setA a v headI tailI =
      setA a v (toIdx a (headI :: tailI)) ∧
    checkboundsCartesianArray axes
      (fun axL cs => match cs with
        | [] => true
        | h :: t => checkboundsIndicesCartesianArray (checkindexCartesianIndices cbCIs) (fun _ _ => true) N axL h t)
      a cis = (cbCIs ((axes a).take N) cis && true) ∧
    checkboundsIndicesCartesianArray (checkindexCartesianIndices cbCIs) cbR N inds cis tailR =
      (cbCIs (inds.take N) cis && cbR (inds.drop N) tailR) ∧
    checkindexCartesianIndices cbCIs inds cis = cbCIs inds cis ∧
    checkboundsLogical (checkboundsVectorMask eachLin (checkindexVectorMask axes1)) a L =
      (axes1 L.mask == eachLin a) ∧
    checkindexLogicalAxis (checkindexRangeMask axes1) ax L = (axes1 L.mask == ax) ∧
    checkindexLogicalTuple (checkindexMaskTuple (fun _ => maskRng) (checkBooleanAxesDispatch oneToOne)) axesRng L =
      (if axesRng.length ≤ maskRng.length then
        (List.zipWith (· == ·) axesRng (maskRng.take axesRng.length)).all id &&
          (maskRng.drop axesRng.length).all (· == oneToOne)
       else false) ∧
    checkboundsMask (fun _ => axesRng)
      (fun axL ms => match ms with
        | [] => true
        | m :: t => checkboundsIndicesMask ndimsM
            (checkindexMaskTuple (fun _ => maskRng) (checkBooleanAxesDispatch oneToOne))
            (fun _ _ => true) axL m t)
      a mask =
        (checkBooleanAxesDispatch oneToOne (axesRng.take (ndimsM mask)) maskRng && true) ∧
    checkboundsVectorMask eachLin (checkindexVectorMask axes1) a mask = (axes1 mask == eachLin a) ∧
    checkboundsIndicesMask ndimsM
      (checkindexMaskTuple (fun _ => maskRng) (checkBooleanAxesDispatch oneToOne))
      cbRng axesRng mask tailI =
        (checkBooleanAxesDispatch oneToOne (axesRng.take (ndimsM mask)) maskRng &&
          cbRng (axesRng.drop (ndimsM mask)) tailI) ∧
    checkindexVectorMask axes1 ax mask = (axes1 mask == ax) ∧
    checkindexRangeMask axes1 ax mask = (axes1 mask == ax) ∧
    checkindexMaskTuple (fun _ => maskRng) (checkBooleanAxesDispatch oneToOne) axesRng mask =
      (if axesRng.length ≤ maskRng.length then
        (List.zipWith (· == ·) axesRng (maskRng.take axesRng.length)).all id &&
          (maskRng.drop axesRng.length).all (· == oneToOne)
       else false)) ∧
  (∀ (M K IO : Type) (cnt : M → I64) (mask : M)
    (readMaskI : M → I64 → LR Bool) (readMaskC : M → CI → LR Bool)
    (printI : IO → List I64 → LR IO) (printArrC : IO → List CI → LR IO) (io : IO)
    (axesM : M → CIs)
    (chunks : M → List I64) (ndims : M → I64) (tz clearLow : I64 → I64) (szM : M → CI)
    (ovf : I64 → CI → CI → I64 × CI) (mkK : I64 → CI → K)
    (c0 : I64) (cs : List I64) (i1 Bi : I64) (irest : CI),
    let stepOptI := fun (L' : LogicalIndex M) (p : I64 × CIs) =>
      logicalIterate readMaskI L' p.1 (linearIterTrace p.2)
    let stepOptC := fun (L' : LogicalIndex M) (p : I64 × CIs) =>
      logicalIterate readMaskC L' p.1 (cartesianIterTrace p.2)
    let stepListI := fun (L' : LogicalIndex M) (p : I64 × CIs) => do
      match ← stepOptI L' p with
      | none => .ok ([] : List I64)
      | some (k, _) => .ok [k]
    let stepListC := fun (L' : LogicalIndex M) (p : I64 × CIs) => do
      match ← stepOptC L' p with
      | none => .ok ([] : List CI)
      | some (k, _) => .ok [k]
    let bitStep := fun (ch : M → List I64) (L' : LogicalIndex M) (p : I64 × I64 × CI × I64) =>
      logicalBitIterate (int 0) ch tz clearLow szM (fun a b d => .ok (ovf a b d))
        (fun a b => .ok (mkK a b)) L' p.1 p.2.1 p.2.2.1 p.2.2.2
    logicalInner (fun m => .ok (cnt m)) mask = .ok ⟨mask, cnt mask⟩ ∧
    logicalVector (logicalInner (fun m => .ok (cnt m))) mask = .ok ⟨mask, cnt mask⟩ ∧
    logicalArray (logicalInner (fun m => .ok (cnt m))) mask = .ok ⟨mask, cnt mask⟩ ∧
    logicalExplicitInt (logicalInner (fun m => .ok (cnt m))) mask = .ok ⟨mask, cnt mask⟩ ∧
    logicalSize (⟨mask, cnt mask⟩ : LogicalIndex M) = [cnt mask] ∧
    (readMaskI mask (int 1) = .ok true → readMaskC mask [int 1] = .ok true →
      logicalCollect (logicalIterateIntFirst (fun _ => linearIndicesUnit .ok [unitRange (int 1) (int 1)]) stepListI) ⟨mask, int 1⟩ =
        .ok [int 1] ∧
      logicalShow (logicalCollect (logicalIterateIntFirst (fun _ => linearIndicesUnit .ok [unitRange (int 1) (int 1)]) stepListI)) printI io ⟨mask, int 1⟩ =
        printI io [int 1] ∧
      logicalPrintArray (logicalCollect (logicalIterateCartesianFirst (fun _ => [unitRange (int 1) (int 1)]) (cartesianIndicesRanges .ok) stepListC)) printArrC io ⟨mask, int 1⟩ =
        printArrC io [[int 1]]) ∧
    logicalIterateIntFirst (fun m => linearIndicesUnit .ok (axesM m)) stepOptI ⟨mask, cnt mask⟩ =
      logicalIterate readMaskI ⟨mask, cnt mask⟩ (int 1) (linearIterTrace (axesM mask)) ∧
    logicalIterateCartesianFirst axesM (cartesianIndicesRanges .ok) stepOptC ⟨mask, cnt mask⟩ =
      logicalIterate readMaskC ⟨mask, cnt mask⟩ (int 1) (cartesianIterTrace (axesM mask)) ∧
    logicalBitIntFirst chunks (bitStep chunks) ⟨mask, int 0⟩ = .ok none ∧
    logicalBitIntFirst (fun _ => c0 :: cs) (bitStep (fun _ => c0 :: cs)) ⟨mask, int 1⟩ =
      (do let r ← bitStep (fun _ => c0 :: cs) ⟨mask, int 1⟩ (int 1, int 1, [], c0); .ok (some r)) ∧
    logicalBitCartesianFirst chunks ndims (bitStep chunks) ⟨mask, int 0⟩ = .ok none ∧
    logicalBitCartesianFirst (fun _ => c0 :: cs) ndims (bitStep (fun _ => c0 :: cs)) ⟨mask, int 1⟩ =
      (do
        let r ← bitStep (fun _ => c0 :: cs) ⟨mask, int 1⟩
          (int 1, int 1, List.replicate ((ndims mask - int 1).val.toNat) (int 1), c0)
        .ok (some r)) ∧
    (c0 != int 0 →
      logicalBitIterate (int 0) chunks tz clearLow szM (fun a b d => .ok (ovf a b d))
        (fun a b => .ok (mkK a b)) ⟨mask, int 1⟩ i1 Bi irest c0 =
          let (i1', irest') := ovf (i1 + tz c0) irest (szM mask)
          .ok (some (mkK i1' irest', (i1' - tz c0, Bi, irest', clearLow c0)))) ∧
    (Bi.val ≥ (chunks mask).length →
      logicalBitIterate (int 0) chunks tz clearLow szM (fun a b d => .ok (ovf a b d))
        (fun a b => .ok (mkK a b)) ⟨mask, int 1⟩ i1 Bi irest (int 0) = .ok none)) ∧
  (∀ (A AX H I M O S R Z : Type) (L : LogicalIndex M) (c : O) (headI : I) (tailI : List I)
    (headH : H) (headCI : CI) (inds : List AX) (ax : AX) (a : A)
    (toIdxI : A → I64 → O) (toIdxH : A → H → O) (toInds : A → List AX → List I → List O)
    (style : A → S) (oneTo : I64 → AX) (slice : AX → O)
    (firstR : R → Z) (stepR : R → S) (addZ : Z → S → Z)
    (iter : CIs) (K i j : I64),
    ensureIndexableEmpty = ([] : List I) ∧
    ensureIndexableCons ensureIndexableDispatch headI tailI = headI :: ensureIndexableDispatch tailI ∧
    ensureIndexableLogical (fun _ => .ok c) (fun xs => .ok ((ensureIndexableDispatch xs).map (fun _ => c))) L tailI =
      .ok (c, (ensureIndexableDispatch tailI).map (fun _ => c)) ∧
    toIndicesMixed (fun x axL xs => .ok (toInds x axL xs)) a tailI = .ok (toInds a [] tailI) ∧
    dropZeroDim (fun xs => toInds a inds xs) headCI tailI = toInds a inds tailI ∧
    toIndicesCartesian (fun x k => .ok (toIdxI x k)) (fun x axL xs => .ok (toInds x axL xs))
      a inds headCI tailI =
        .ok (headCI.map (toIdxI a) ++ toInds a (inds.drop headCI.length) tailI) ∧
    toIndicesCartesianArray (fun x h => .ok (toIdxH x h)) (fun x axL xs => .ok (toInds x axL xs))
      headCI.length a inds headH tailI =
        .ok (toIdxH a headH :: toInds a (inds.drop headCI.length) tailI) ∧
    toIndicesMask (fun x h => .ok (toIdxH x h)) (fun x axL xs => .ok (toInds x axL xs))
      headCI.length a inds headH tailI =
        .ok (toIdxH a headH :: toInds a (inds.drop headCI.length) tailI) ∧
    toIndicesSingleMask style (fun _ x m => maybeLinearLogicalDefault (fun y _ => .ok (toIdxH y headH)) x m)
      a headH = .ok [toIdxH a headH] ∧
    maybeLinearLogicalLinear (logicalInner (fun _ => .ok K)) a headH = .ok ⟨headH, K⟩ ∧
    toIndicesColon (uncolonCons slice ax) (fun x axL xs => .ok (toInds x axL xs))
      a (ax :: inds) tailI = .ok (slice ax :: toInds a inds tailI) ∧
    uncolonEmpty oneTo slice = slice (oneTo (int 1)) ∧
    precheckedFirst (fun r => .ok (firstR r)) = (fun r => .ok (firstR r)) ∧
    precheckedNext (fun r s => .ok (addZ s (stepR r))) = (fun r s => .ok (addZ s (stepR r))) ∧
    precheckedUnitFirst firstR = (fun r => (firstR r, firstR r)) ∧
    precheckedUnitNext stepR (fun x y => .ok (addZ x y)) .ok =
      (fun r x => .ok (addZ x (stepR r), addZ x (stepR r))) ∧
    precheckedLinearFirst (fun _ : R => i) = (fun _ => (i, i)) ∧
    precheckedLinearNext (iter) i = (i + int 1, i + int 1) ∧
    precheckedCartesianFirst iter = (cartesianIndicesFirst iter, cartesianIndicesFirst iter) ∧
    precheckedCartesianNext (cartesianInc increment) iter headCI =
      ((increment headCI iter).2, (increment headCI iter).2) ∧
    precheckedSpecialFirst firstR = (fun r => (firstR r, firstR r)) ∧
    precheckedSpecialNext Prod.mk K i j =
      (let p := if i < K then (i + int 1, j) else (int 1, j + int 1); (p, p))) ∧
  (∀ (S A D I V : Type) (style : S) (a : A) (dest : D) (x : V) (is : List I) (idx0 : I) (k : I64)
    (resh : A → List Bool → Result A) (reshN : A → Nat → Result A)
    (getOne : A → List I64 → Result V) (setOneG : D → V → I64 → Result D)
    (genG : I64 → D → A → List I → Result D)
    (genS : I64 → A → V → List I → Result A) (setOne : A → V → List I64 → Result A) (N : Nat)
    (showD : D → String) (showShape : List I64 → String),
    getindexScalarZero x = x ∧
    getindexTupleCartesian tupleGet [k] (int 1) = .ok k ∧
    maybeReshapeLinear a is = a ∧
    maybeReshapeVector a is = a ∧
    maybeReshapeCartesian (fun _ => [true]) resh a is = resh a [true] ∧
    reshapeMatchingRank a N = a ∧
    reshapeDifferentRank reshN a N = reshN a N ∧
    getindexAbstract (fun _ _ => .ok ()) (fun _ y js => .ok (maybeReshapeLinear y js))
      (fun st y js => unsafeGetindex (fun _ => [int 1]) (fun _ _ => .ok dest)
        (fun _ => [int 1]) id (fun d s => throwChecksizeError d s showD showShape)
        (unsafeGetindexBangOne (generateUnsafeGetindexBody
          (fun _ => [int 1])
          (fun D => .ok (precheckedLinearFirst (fun _ => int 1) D))
          (fun D s => .ok (precheckedLinearNext D s))
          (fun _ => [k]) getOne setOneG)) st y js) style a [idx0] =
      (do let v ← getOne a [k]; setOneG dest v (int 1)) ∧
    unsafeGetindex (fun _ => [int 1]) (fun _ _ => .ok dest) (fun _ => [int 2])
      id (fun d s => throwChecksizeError d s showD showShape)
      (unsafeGetindexBangOne (generateUnsafeGetindexBody
        (fun _ => [int 1])
        (fun D => .ok (precheckedLinearFirst (fun _ => int 1) D))
        (fun D s => .ok (precheckedLinearNext D s))
        (fun _ => [k]) getOne setOneG)) style a [idx0] =
      .error (.dimensionMismatch ("output array is the wrong size; expected " ++
        showShape [int 1] ++ ", got " ++ showD dest)) ∧
    unsafeGetindexBang genG k dest a is = genG k dest a is ∧
    unsafeGetindexBangOne genG dest a is = genG (int 1) dest a is ∧
    unsafeGetindexBangTwo genG dest a is = genG (int 2) dest a is ∧
    unsafeSetindexBang genS k style a x is = genS k a x is ∧
    unsafeSetindexBangOne genS style a x is = genS (int 1) a x is ∧
    unsafeSetindexBangTwo genS style a x is = genS (int 2) a x is ∧
    setindexAbstract (fun _ _ => .ok ()) (fun _ y _ => .ok y)
      (unsafeSetindexBangOne (generateUnsafeSetindexBody (fun _ v => .ok v) (fun _ i => .ok i)
        (fun _ => [int 1]) (fun _ _ => .ok ()) (fun _ => [int 1])
        (fun _ => .ok (precheckedLinearFirst (fun _ => int 1) ()))
        (fun _ s => .ok (precheckedLinearNext () s)) (fun _ => [k])
        (fun v _ => .ok v) setOne)) style a x [idx0] =
          (do let _ ← setOne a x [k]; .ok a))

theorem logicalAndMultidimIndexing : LogicalAndMultidimIndexing := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M Args I O toIdx callC callL toLin toSub isLin mem args is ci
    unfold atomicMixed atomicCartesian atomicIntegers toIndicesMixed cartesianToTuple
    by_cases h : isLin mem = true <;> simp [h, bind_ok]
  · intro A AX I R M V _ axes axes1 cbIA cbRng ciC cbR cbCIs
      eachLin ndimsM isemptyR firstR lastR toIdx getA setA a v inds ax headC headI tailI
      tailR rng cis oneToOne axesRng maskRng L mask N
    unfold checkboundsCartesian checkboundsIndicesCartesian checkindexCartesian
      checkindexCartesianRange arrayGetMixed arraySetMixed toIndicesMixed checkboundsCartesianArray
      checkboundsIndicesCartesianArray checkindexCartesianIndices checkboundsLogical
      checkindexLogicalAxis checkindexLogicalTuple checkboundsMask checkboundsVectorMask
      checkboundsIndicesMask checkindexVectorMask checkindexRangeMask checkindexMaskTuple
    rw [checkBooleanAxes_eq_beq]
    simp [bind_ok]
  · intro M K IO cnt mask readMaskI readMaskC printI printArrC io axesM chunks ndims
      tz clearLow szM ovf mkK c0 cs i1 Bi irest
    dsimp only
    have hgt1 : ¬ (int 1 > int 1) := by decide
    have h10 : (int 1 == int 0) = false := by decide
    have htup : tupleGet (c0 :: cs) (int 1) = .ok c0 := tupleGet_one c0 cs
    have htrI : linearIterTrace [unitRange (int 1) (int 1)] = [(int 1, int 1)] := by decide
    have htrC : cartesianIterTrace [unitRange (int 1) (int 1)] = [([int 1], [int 1])] := by decide
    have hax : List.mapM (fun x => (.ok x : Result Rng)) (axesM mask) = .ok (axesM mask) := by
      simpa using mapM_ok_eq_map id (axesM mask)
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun hrmI hrmC => ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · unfold logicalCollect logicalIterateIntFirst linearIndicesUnit
        dsimp only [bind, Except.bind]
        rw [htrI]
        unfold logicalIterate logicalIterate.scan
        dsimp only
        rw [ite_eq_right hgt1, hrmI, bind_ok]
        simp [List.forIn_cons, List.forIn_nil, pure, Except.pure, bind, Except.bind]
      · unfold logicalShow logicalCollect logicalIterateIntFirst linearIndicesUnit
        dsimp only [bind, Except.bind]
        rw [htrI]
        unfold logicalIterate logicalIterate.scan
        dsimp only
        rw [ite_eq_right hgt1, hrmI, bind_ok]
        simp [List.forIn_cons, List.forIn_nil, pure, Except.pure, bind, Except.bind]
      · unfold logicalPrintArray logicalCollect logicalIterateCartesianFirst cartesianIndicesRanges
        dsimp only [bind, Except.bind, pure, Except.pure, List.mapM, List.mapM.loop,
          List.reverse, List.reverseAux]
        rw [htrC]
        unfold logicalIterate logicalIterate.scan
        dsimp only
        rw [ite_eq_right hgt1, hrmC, bind_ok]
        simp [List.forIn_cons, List.forIn_nil, pure, Except.pure, bind, Except.bind]
    · unfold logicalIterateCartesianFirst cartesianIndicesRanges
      rw [hax, bind_ok]
    · unfold logicalBitIntFirst; simp [pure, Except.pure]
    · unfold logicalBitIntFirst; simp [h10, htup, bind_ok, pure, Except.pure]
    · unfold logicalBitCartesianFirst; simp [pure, Except.pure]
    · unfold logicalBitCartesianFirst; simp [h10, htup, bind_ok, pure, Except.pure]
    · intro hc0
      unfold logicalBitIterate logicalBitIterate.scan
      dsimp only
      rw [ite_eq_left hc0]
      rfl
    · intro hBi
      unfold logicalBitIterate logicalBitIterate.scan
      have hc0 : ¬ ((int 0 != int 0) = true) := by decide
      dsimp only
      rw [ite_eq_right hc0, ite_eq_left hBi]
      rfl
  · intro A AX H I M O S R Z L c headI tailI headH headCI inds ax a toIdxI toIdxH toInds
      style oneTo slice firstR stepR addZ iter K i j
    have hm := mapM_ok_eq_map (toIdxI a) headCI
    unfold ensureIndexableEmpty ensureIndexableCons ensureIndexableLogical toIndicesMixed
      dropZeroDim toIndicesCartesian toIndicesCartesianArray toIndicesMask toIndicesSingleMask
      maybeLinearLogicalDefault maybeLinearLogicalLinear logicalInner toIndicesColon
      uncolonEmpty uncolonCons precheckedFirst precheckedNext precheckedUnitFirst
      precheckedUnitNext precheckedLinearFirst precheckedLinearNext precheckedCartesianFirst
      precheckedCartesianNext cartesianInc precheckedSpecialFirst precheckedSpecialNext
    dsimp only [id, List.tail_cons]
    rw [hm]
    simp [bind_ok, pure, Except.pure]
  · intro S A D I V style a dest x is idx0 k resh reshN getOne setOneG genG genS setOne N showD
      showShape
    have ht1 : tupleGet [k] (int 1) = .ok k := tupleGet_one k []
    have hneq : (([int 2] != [int 1])) = true := by decide
    have heq : ¬ ((List.map id [int 1] != List.map id [int 1]) = true) := by decide
    have htake1 : takeN [idx0] (int 1).val.toNat = [idx0] := by rw [int_one]; rfl
    have hget : getindexAbstract (fun _ _ => .ok ()) (fun _ y js => .ok (maybeReshapeLinear y js))
        (fun st y js => unsafeGetindex (fun _ => [int 1]) (fun _ _ => .ok dest)
          (fun _ => [int 1]) id (fun d s => throwChecksizeError d s showD showShape)
          (unsafeGetindexBangOne (generateUnsafeGetindexBody
            (fun _ => [int 1])
            (fun D => .ok (precheckedLinearFirst (fun _ => int 1) D))
            (fun D s => .ok (precheckedLinearNext D s))
            (fun _ => [k]) getOne setOneG)) st y js) style a [idx0] =
        (do let v ← getOne a [k]; setOneG dest v (int 1)) := by
      unfold getindexAbstract maybeReshapeLinear unsafeGetindex unsafeGetindexBangOne
        generateUnsafeGetindexBody
      dsimp only [List.map_cons, List.map_nil, id]
      rw [bind_ok, bind_ok, bind_ok, ite_eq_right heq, bind_ok, htake1]
      dsimp only [List.map, columnMajor, List.flatMap, List.flatten, List.append, List.append_nil,
        precheckedLinearFirst, gatherLoop]
      cases getOne a [k] with
      | error _ => rfl
      | ok v =>
        dsimp only [bind, Except.bind]
        cases setOneG dest v (int 1) <;> rfl
    have hset : setindexAbstract (fun _ _ => .ok ()) (fun _ y _ => .ok y)
        (unsafeSetindexBangOne (generateUnsafeSetindexBody (fun _ v => .ok v) (fun _ i => .ok i)
          (fun _ => [int 1]) (fun _ _ => .ok ()) (fun _ => [int 1])
          (fun _ => .ok (precheckedLinearFirst (fun _ => int 1) ()))
          (fun _ s => .ok (precheckedLinearNext () s)) (fun _ => [k])
          (fun v _ => .ok v) setOne)) style a x [idx0] =
          (do let _ ← setOne a x [k]; .ok a) := by
      unfold setindexAbstract unsafeSetindexBangOne generateUnsafeSetindexBody
      have hm0 : List.mapM (fun i => (.ok i : Result I)) [idx0] = .ok [idx0] := rfl
      have hcm : columnMajor (List.map (fun (_ : I) => [k]) [idx0]) = [[k]] := rfl
      dsimp only
      rw [bind_ok, bind_ok, hm0, bind_ok, bind_ok, bind_ok, hcm]
      simp only [List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure]
      cases setOne a x [k] <;> rfl
    rw [hget, hset]
    unfold getindexScalarZero getindexTupleCartesian maybeReshapeLinear maybeReshapeVector
      maybeReshapeCartesian reshapeMatchingRank reshapeDifferentRank
      unsafeGetindex throwChecksizeError unsafeGetindexBang unsafeGetindexBangOne
      unsafeGetindexBangTwo unsafeSetindexBang unsafeSetindexBangOne unsafeSetindexBangTwo
    dsimp only
    rw [ht1]
    simp [List.map_cons, List.map_nil, hneq, bind, Except.bind]

/-- `BitArray` contiguous/range/general indexing, chunk copying (`copy_to_bitarray_chunks!`),
`fill!`, `isassigned`, `checkdims_perm`, `unique`/`_unique_dims`, `showarg`, `sortslices`/`_sortslices!`,
and 0D `Ref` indexing. -/
def BitArrayAndSliceOps : Prop :=
  (∀ (x : I64),
    tryBoolConversion (· == int 0) (· == int 1) x =
      (if x == int 0 || x == int 1 then .ok () else .error (.inexactError "try_bool_conversion")) ∧
    uncheckedBoolConvert (· == int 1) x = (x == int 1)) ∧
  (∀ (C A : Type) (getidx : A → I64 → Result I64) (setbit : C → Bool → I64 → Result C)
    (Bc : C) (src : A) (pos_s : I64)
    (readC : C → I64 → Result (JInt .u64)) (writeC : C → I64 → JInt .u64 → Result C)
    (bAnd bOr : JInt .u64 → JInt .u64 → JInt .u64) (bNot : JInt .u64 → JInt .u64)
    (shl : JInt .u64 → I64 → JInt .u64),
    copyToBitarrayChunks getidx (fun v => .ok (v == int 1)) setbit Bc (int 1) src pos_s (int 0) =
      some (.ok Bc) ∧
    copyToBitarrayChunksReal getidx (tryBoolConversion (· == int 0) (· == int 1))
      (uncheckedBoolConvert (· == int 1))
      (fun p => if p == int 1 then (int 1, int 0) else (int 0, int 63))
      readC writeC bAnd bOr bNot shl (fun _ => int 0)
      (fun a b => if a ≤ b then [a] else []) Bc (int 1) src pos_s (int 0) = .ok Bc) ∧
  (∀ (A C I V : Type) (chunks : A → C) (setChunks : A → C → A)
    (copyChunks : C → I64 → C → I64 → I64 → Result C)
    (copyChunksX : C → I64 → A → I64 → I64 → Result C)
    (fillChunks : C → Bool → I64 → I64 → Result C)
    (bitget : C → I64 → Result Bool) (bitset : C → Bool → I64 → Result C)
    (offset len firstI : I → I64) (sz : A → I64 → I64)
    (parent : V → A) (updChunks : V → C → V) (updParent : V → A → V)
    (X B : A) (viewData : V) (I0 : I) (e0 : I64) (bval : Bool),
    bitGetindexContiguous chunks setChunks copyChunks offset len X B I0 =
      (do let c ← copyChunks (chunks X) (int 1) (chunks B) (offset I0 + int 1) (len I0); .ok (setChunks X c)) ∧
    bitGetindexRanges chunks setChunks (fun _ => [len I0]) offset sz (fun _ _ => [])
      copyChunks X B I0 [] =
      (do let c ← copyChunks (chunks X) (int 1) (chunks B) (offset I0 + int 1) (len I0); .ok (setChunks X c)) ∧
    bitGetindexGeneral chunks setChunks sz (fun _ => [e0]) bitget bitset X B [I0] =
      (do
        let b ← bitget (chunks B) (int 1 + (e0 - int 1) * int 1)
        let c ← bitset (chunks X) b (int 0 + int 1)
        .ok (setChunks X c)) ∧
    bitSetindexContiguous (fun _ js => .ok js) (fun _ _ => .ok ()) (fun _ => int 0) offset
      (fun _ _ => .ok ()) chunks copyChunksX setChunks B X I0 = .ok B ∧
    bitSetindexRanges (fun _ js => .ok js) (fun _ _ => .ok ())
      (fun b x js => match js with
        | [] => .ok b
        | h :: t => bitUnsafeSetindexRanges chunks setChunks (fun _ => [len I0]) (fun _ => [len I0])
            (fun _ _ => .ok ()) (fun _ => true) offset sz (fun _ => []) copyChunksX b x h t)
      B X I0 [] = .ok B ∧
    bitUnsafeSetindexRanges chunks setChunks (fun _ => [len I0]) (fun _ => [len I0])
      (fun _ _ => .ok ()) (fun _ => true) offset sz (fun _ => []) copyChunksX B X I0 [] = .ok B ∧
    bitUnsafeSetindexRanges chunks setChunks (fun _ => [len I0]) (fun _ => [len I0])
      (fun _ _ => .ok ()) (fun _ => false) offset sz (fun _ => []) copyChunksX B X I0 [] =
      (do let c ← copyChunksX (chunks B) (offset I0 + int 1) X (int 1) (len I0); .ok (setChunks B c)) ∧
    bitSetindexAbstract (fun _ => ()) (fun _ js => .ok js)
      (fun _ b x js => match js with
        | [] => .ok b
        | h :: t => bitUnsafeSetindexRanges chunks setChunks (fun _ => [len I0]) (fun _ => [len I0])
            (fun _ _ => .ok ()) (fun _ => true) offset sz (fun _ => []) copyChunksX b x h t)
      B X I0 [] = .ok B ∧
    bitFillContiguous parent (fun _ => [I0]) (fun _ => int 0) firstI chunks
      (fun b => .ok b) fillChunks updChunks viewData bval = .ok viewData ∧
    bitFillRanges parent (fun _ => [I0])
      (fun b v _ => bitUnsafeFillIndices chunks setChunks (fun z => .ok z) (fun _ => [int 1])
        offset (fun _ => false) sz (fun _ => []) fillChunks b v I0 [])
      updParent viewData bval =
      (do
        let c ← fillChunks (chunks (parent viewData)) bval (offset I0 + int 1) (int 1)
        .ok (updParent viewData (setChunks (parent viewData) c))) ∧
    bitUnsafeFillIndices chunks setChunks (fun z => .ok z) (fun _ => [int 0])
      offset (fun _ => false) sz (fun _ => []) fillChunks B bval I0 [] = .ok B) ∧
  (∀ (A I V : Type) (sz : A → I64 → I64) (isa1 : A → I64 → Bool) (isaC : A → CI → Result Bool)
    (toIdx : A → List I → CI) (getA : A → CI → Result V)
    (B : A) (I0 i1 : I64) (ci : CI) (is : List I),
    bitIsassigned sz isa1 B I0 [] = isa1 B I0 ∧
    bitIsassigned sz isa1 B I0 [i1] =
      (if !(int 1 ≤ I0 ∧ I0 ≤ sz B (int 1)) then false
       else isa1 B (I0 + (i1 - int 1) * (int 1 * sz B (int 1)))) ∧
    isassignedCartesian isaC B ci = isaC B ci ∧
    isassignedMixed (fun a xs => .ok (toIdx a xs)) isaC B is = isaC B (toIdx B is) ∧
    isassignedIntegers (fun a xs => .ok (toIdx a xs)) (fun _ _ => false)
      (fun _ => true) (fun _ => 1) (fun _ _ => .ok I0) (fun _ c => .ok c)
      (fun a k => .ok (isa1 a k)) isaC getA (fun _ => true) (fun _ => true) B is = .ok false ∧
    isassignedIntegers (fun _ _ => .ok [I0]) (fun _ _ => true)
      (fun _ => true) (fun _ => 1) (fun _ _ => .ok I0) (fun _ c => .ok c)
      (fun a k => .ok (isa1 a k)) isaC (fun _ _ => (.error .boundsError : Result V))
      (fun e => e == .boundsError) (fun _ => false) B is = .ok false ∧
    isassignedIntegers (fun _ _ => .ok [I0]) (fun _ _ => true)
      (fun _ => true) (fun _ => 1) (fun _ _ => .ok I0) (fun _ c => .ok c)
      (fun a k => .ok (isa1 a k)) isaC getA
      (fun e => e == .boundsError) (fun _ => false) B is =
        (match getA B [I0] with
         | .ok _ => .ok true
         | .error e => if e == .boundsError then .ok false else .error e)) ∧
  (∀ (A BType AX P D K S I IO T R Z : Type) [BEq AX] (axesA : A → List AX) (axesB : BType → List AX)
    (dest : BType) (B : A) (perm : CI)
    (copyA : A → Result A) (selectA : A → Z → CI → Result A)
    (eachslice : A → D → Result S) (sortperm : S → K → Result P) (getRows : A → P → Result BType)
    (bAssign : I → I → I) (s1 s2 : I) (dims : D) (kws : K)
    (printP : IO → String → T → String → Result IO) (io : IO) (r : R) (t : T) (tl : Bool)
    (refGet : R → Result I) (refSet : R → I → Result R) (dim1 dim2 : Z)
    (dimVal : Z → Int),
    dimVal dim1 = 1 → dimVal dim2 = 2 →
    checkdimsPermArrays axesB axesA
      (checkdimsPerm List.length permutationValid
        (fun p => (List.range p.length).map fun (i : Nat) => int (Int.ofNat i + 1)) vectorRead)
      dest B perm =
      checkdimsPerm List.length permutationValid
        (fun p => (List.range p.length).map fun (i : Nat) => int (Int.ofNat i + 1)) vectorRead
        (axesB dest) (axesA B) perm ∧
    unique (fun a (_ : Unit) => uniqueDimsColon copyA a) B () = copyA B ∧
    unique (uniqueDims dimVal (fun _ => 1) copyA (fun _ _ => []) (fun _ => []) (fun _ => .ok ())
      (fun _ _ => .ok (JInt.wrap .u64 0)) (fun h _ _ => .ok h) (fun _ _ => .ok (int 0))
      (fun _ => .ok (JInt.wrap .u64 0)) (fun x _ => x) (fun _ => .ok ())
      (fun _ k => .ok k) (fun rw _ _ => .ok rw) (.ok ()) (fun d => .ok d)
      (fun d _ k => .ok (d, k)) (fun _ => [int 1]) (fun _ => .ok false) (fun _ => .ok false)
      (fun m _ => .ok m) (fun _ _ b => .ok b) id (fun _ => .ok false) (· == ·)
      .ok selectA) B dim2 = some (copyA B) ∧
    unique (uniqueDims dimVal (fun _ => 1) copyA (fun _ _ => [int 1]) (fun _ => [[int 1]]) (fun _ => .ok ())
      (fun _ _ => .ok (JInt.wrap .u64 0)) (fun h _ _ => .ok h) (fun _ _ => .ok (int 0))
      (fun _ => .ok (JInt.wrap .u64 0)) (fun x _ => x) (fun _ => .ok ())
      (fun _ k => .ok k) (fun rw _ _ => .ok rw) (.ok ()) (fun d => .ok d)
      (fun d _ k => .ok (d, k)) (fun _ => [int 1]) (fun _ => .ok false) (fun _ => .ok false)
      (fun m _ => .ok m) (fun _ _ b => .ok b) id (fun _ => .ok false) (· == ·)
      .ok selectA) B dim1 = some (selectA B dim1 [int 1]) ∧
    showargPairsInteger printP io r t tl = printP io "pairs(::" t ")" ∧
    showargPairsCartesian printP io r t tl = printP io "pairs(::" t ")" ∧
    showargPairsVector printP io r t tl = printP io "pairs(IndexCartesian(), ::" t ")" ∧
    sortslices (m := Result) (fun _ => true) (fun _ => true) eachslice sortperm getRows
      (fun _ => .ok dest) (fun _ _ _ _ => .ok ()) B dims kws =
      (do let p ← sortperm (← eachslice B dims) kws; getRows B p) ∧
    ((sortslices (m := StateT (List I) Result) (fun _ => false) (fun _ => true)
      (fun a d => StateT.lift (eachslice a d))
      (fun s kw => StateT.lift (sortperm s kw))
      (fun a p => StateT.lift (getRows a p))
      (fun _ => pure dest)
      (sortslicesBang (m := StateT (List I) Result)
        (fun _ _ => pure [s1, s2]) (fun _ _ => pure [s1, s2])
        id (fun _ _ => pure [int 2, int 1]) id id
        (fun vs i => StateT.lift (tupleGet vs i))
        (fun sl v => modify (fun acc => acc ++ [bAssign sl v])))
      B dims kws).run []) = .ok (dest, [bAssign s1 s2, bAssign s2 s1]) ∧
    refGetindexZero refGet r = refGet r ∧
    refSetindexZero refSet r s1 = refSet r s1)

theorem bitArrayAndSliceOps : BitArrayAndSliceOps := by
  refine ⟨fun x => ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro C A getidx setbit Bc src pos_s readC writeC bAnd bOr bNot shl
    have hle : ¬ (int 1 ≤ int 1 + int 0 - int 1) := by decide
    have hne_pos : (int 1 + int 0 - int 1 == int 1) = false := by decide
    have h10 : ¬ (int 1 ≤ int 0) := by decide
    have h00 : ¬ (int 0 > int 0) := by decide
    constructor
    · rw [copyToBitarrayChunks, whileLoop]
      simp only [hle, ite_false, pure, Except.pure, bind, Except.bind]
    · unfold copyToBitarrayChunksReal
      simp [hne_pos, h10, h00, pure, Except.pure, bind, Except.bind]
  · intro A C I V chunks setChunks copyChunks copyChunksX fillChunks bitget bitset
      offset len firstI sz parent updChunks updParent X B viewData I0 e0 bval
    have ht_len : tupleGet [len I0] (int 1) = .ok (len I0) := tupleGet_one (len I0) []
    have ht_i0 : tupleGet [I0] (int 1) = .ok I0 := tupleGet_one I0 []
    have ht_1 : tupleGet [int 1] (int 1) = .ok (int 1) := tupleGet_one (int 1) []
    have ht_0 : tupleGet [int 0] (int 1) = .ok (int 0) := tupleGet_one (int 0) []
    have h10 : (int 1 == int 0) = false := by decide
    have h00 : (int 0 == int 0) = true := rfl
    have h_gr : bitGetindexRanges chunks setChunks (fun _ => [len I0]) offset sz (fun _ _ => [])
        copyChunks X B I0 [] =
        (do let c ← copyChunks (chunks X) (int 1) (chunks B) (offset I0 + int 1) (len I0); .ok (setChunks X c)) := by
      unfold bitGetindexRanges nestedLoops
      dsimp only
      rw [ht_len]
      simp only [List.tail_cons, List.append_nil, List.zipIdx_nil, List.forIn_nil,
        List.map_nil, List.reverse_nil, bind, Except.bind, pure, Except.pure]
      cases copyChunks (chunks X) (int 1) (chunks B) (offset I0 + int 1) (len I0) <;> rfl
    have h_gg : bitGetindexGeneral chunks setChunks sz (fun _ => [e0]) bitget bitset X B [I0] =
        (do
          let b ← bitget (chunks B) (int 1 + (e0 - int 1) * int 1)
          let c ← bitset (chunks X) b (int 0 + int 1)
          .ok (setChunks X c)) := by
      unfold bitGetindexGeneral forCartesian
      dsimp only
      simp only [List.length_singleton, List.range_one, List.forIn_cons, List.forIn_nil,
        List.map, List.zipIdx_cons, List.zipIdx_nil, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, nestedLoops, List.foldlM_cons, List.foldlM_nil,
        List.zip_cons_cons, List.zip_nil_left, bind, Except.bind, pure, Except.pure]
      cases bitget (chunks B) (int 1 + (e0 - int 1) * int 1) with
      | error _ => rfl
      | ok b => dsimp only; cases bitset (chunks X) b (int 0 + int 1) <;> rfl
    have h_usr : bitUnsafeSetindexRanges chunks setChunks (fun _ => [len I0]) (fun _ => [len I0])
        (fun _ _ => .ok ()) (fun _ => false) offset sz (fun _ => []) copyChunksX B X I0 [] =
        (do let c ← copyChunksX (chunks B) (offset I0 + int 1) X (int 1) (len I0); .ok (setChunks B c)) := by
      unfold bitUnsafeSetindexRanges nestedLoops
      dsimp only
      rw [ht_len]
      simp only [Bool.false_eq_true, ite_false, List.tail_cons, List.append_nil,
        List.zipIdx_nil, List.forIn_nil, List.map_nil, List.reverse_nil,
        bind, Except.bind, pure, Except.pure]
      cases copyChunksX (chunks B) (offset I0 + int 1) X (int 1) (len I0) <;> rfl
    have h_fr : bitFillRanges parent (fun _ => [I0])
        (fun b v _ => bitUnsafeFillIndices chunks setChunks (fun z => .ok z) (fun _ => [int 1])
          offset (fun _ => false) sz (fun _ => []) fillChunks b v I0 [])
        updParent viewData bval =
        (do
          let c ← fillChunks (chunks (parent viewData)) bval (offset I0 + int 1) (int 1)
          .ok (updParent viewData (setChunks (parent viewData) c))) := by
      unfold bitFillRanges bitUnsafeFillIndices nestedLoops
      dsimp only
      rw [ht_1]
      simp only [h10, Bool.false_eq_true, ite_false, List.tail_cons, List.append_nil,
        List.zipIdx_nil, List.forIn_nil, List.map_nil, List.reverse_nil,
        bind, Except.bind, pure, Except.pure]
      cases fillChunks (chunks (parent viewData)) bval (offset I0 + int 1) (int 1) <;> rfl
    rw [h_gr, h_gg, h_usr, h_fr]
    unfold bitGetindexContiguous bitSetindexContiguous bitSetindexRanges
      bitUnsafeSetindexRanges bitSetindexAbstract bitFillContiguous bitUnsafeFillIndices
    dsimp only
    rw [ht_i0, ht_0]
    simp [ht_i0, bind, Except.bind, pure, Except.pure]
  · intro A I V sz isa1 isaC toIdx getA B I0 i1 ci is
    have h1 : bitIsassigned sz isa1 B I0 [] = isa1 B I0 := rfl
    have h2 : bitIsassigned sz isa1 B I0 [i1] =
        (if !(int 1 ≤ I0 ∧ I0 ≤ sz B (int 1)) then false
         else isa1 B (I0 + (i1 - int 1) * (int 1 * sz B (int 1)))) := by
      unfold bitIsassigned
      have h01 : int (((0 : Nat) : Int) + 1) = int 1 := rfl
      by_cases h : (!(int 1 ≤ I0 ∧ I0 ≤ sz B (int 1))) = true <;>
        simp only [h01, h, Bool.false_eq_true, List.zipIdx_cons, List.zipIdx_nil,
          List.forIn_cons, List.forIn_nil, ite_true, ite_false, Id.run, pure, bind]
    have h3 : isassignedCartesian isaC B ci = isaC B ci := rfl
    have h4 : isassignedMixed (fun a xs => .ok (toIdx a xs)) isaC B is = isaC B (toIdx B is) := rfl
    have h5 : isassignedIntegers (fun a xs => .ok (toIdx a xs)) (fun _ _ => false)
        (fun _ => true) (fun _ => 1) (fun _ _ => .ok I0) (fun _ c => .ok c)
        (fun a k => .ok (isa1 a k)) isaC getA (fun _ => true) (fun _ => true) B is = .ok false := rfl
    have h6 : isassignedIntegers (fun _ _ => .ok [I0]) (fun _ _ => true)
        (fun _ => true) (fun _ => 1) (fun _ _ => .ok I0) (fun _ c => .ok c)
        (fun a k => .ok (isa1 a k)) isaC (fun _ _ => (.error .boundsError : Result V))
        (fun e => e == .boundsError) (fun _ => false) B is = .ok false := rfl
    refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
    unfold isassignedIntegers
    dsimp only [bind, Except.bind, pure, Except.pure, List.length_singleton,
      bne_self_eq_false, Bool.and_false, Bool.not_true, ite_false]
    cases getA B [I0] with
    | ok v => rfl
    | error e => by_cases he : (e == .boundsError) = true <;> simp [he, throw, throwThe, MonadExceptOf.throw]
  · intro A BType AX P D K S I IO T R Z _ axesA axesB dest B perm copyA selectA
      eachslice sortperm getRows bAssign s1 s2 dims kws printP io r t tl refGet refSet
      dim1 dim2 dimVal hd1 hd2
    have hbad : (!(1 ≤ dimVal dim2 ∧ dimVal dim2 ≤ (1 : Nat))) = true := by
      rw [hd2]; decide
    have hgood : ¬ ((!(1 ≤ dimVal dim1 ∧ dimVal dim1 ≤ (1 : Nat))) = true) := by
      rw [hd1]; decide
    have hd1_i64 : int (dimVal dim1) = int 1 := by rw [hd1]
    have ht1 : tupleGet [int 1] (int 1) = .ok (int 1) := tupleGet_one (int 1) []
    have ht_s1 : tupleGet [s1, s2] (int 1) = .ok s1 := tupleGet_one s1 [s2]
    have ht_s2 : tupleGet [s1, s2] (int 2) = .ok s2 := tupleGet_two s1 s2 []
    refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩
    · unfold unique uniqueDims; rw [ite_eq_left hbad]
    · unfold unique uniqueDims uniqueDims.initialState
      rw [ite_eq_right hgood]
      dsimp only
      rw [hd1_i64]
      simp only [ht1, List.forIn_cons, List.forIn_nil,
        beq_self_eq_true, Bool.not_true,
        pure, Except.pure, bind, Except.bind]
      cases selectA B dim1 [int 1] <;> rfl
    · unfold sortslices; simp [bind, Except.bind]
    · unfold sortslices sortslicesBang
      dsimp only [id, StateT.run, StateT.lift, pure, StateT.pure, bind, StateT.bind,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
      simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      rfl
end JuliaLean.Proofs.base.multidimensional
namespace JuliaLean.Proofs.base.multidimensional
section

set_option linter.unusedSimpArgs false


set_option maxRecDepth 4096

namespace Models1Group5.Topic9
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5

theorem scalar7_wrap_mod (z : Int) :
    wrapInt .i64 z % ((2 : Int)^64) = z % ((2 : Int)^64) :=
  wrapInt_emod_self .i64 z

theorem scalar7_toU64_ofInt_val (z : Int) :
    (JuliaLean.C.toJInt .u64 (BitVec.ofInt 64 z)).val = z % ((2 : Int)^64) :=
  toJInt_ofInt_val .u64 z

theorem scalar7_neg_val (x : I64) :
    (JuliaLean.base.int.neg_int x).val = wrapInt .i64 (-x.val) := by
  simp only [JuliaLean.base.int.neg_int, JuliaLean.C.jlNegInt, JuliaLean.C.fromJInt]
  rw [← BitVec.ofInt_neg]
  exact (toJInt_ofInt_val .i64) _

theorem scalar7_i64_bounds (x : I64) :
    -9223372036854775808 ≤ x.val ∧ x.val ≤ 9223372036854775807 := by
  exact x.property

theorem scalar7_from_signed (x : I64) : (JuliaLean.C.fromJInt x).toInt = x.val := by
  apply BitVec.toInt_ofInt_eq_self (by decide)
  · exact x.property.1
  · have := scalar7_i64_bounds x
    change x.val < 9223372036854775808
    omega

theorem scalar7_ltSame (x y : I64) :
    JuliaLean.base.int.ltSame x y = decide (x.val < y.val) := by
  change decide ((JuliaLean.C.fromJInt x).toInt < (JuliaLean.C.fromJInt y).toInt) = _
  rw [scalar7_from_signed, scalar7_from_signed]

theorem scalar7_leSame (x y : I64) :
    JuliaLean.base.int.leSame x y = decide (x.val ≤ y.val) := by
  change decide ((JuliaLean.C.fromJInt x).toInt ≤ (JuliaLean.C.fromJInt y).toInt) = _
  rw [scalar7_from_signed, scalar7_from_signed]

theorem scalar7_eqSame (x y : I64) :
    JuliaLean.base.int.eqSame x y = decide (x.val = y.val) := by
  change decide (JuliaLean.C.fromJInt x = JuliaLean.C.fromJInt y) = decide (x.val = y.val)
  congr 1
  apply propext
  constructor
  · intro h
    simpa only [scalar7_from_signed] using congrArg BitVec.toInt h
  · intro h
    simp only [JuliaLean.C.fromJInt, h]

theorem scalar7_flipsign_val (x y : I64) :
    (JuliaLean.base.int.flipsign x y).val =
      if y.val < 0 then wrapInt .i64 (-x.val) else x.val := by
  change (JuliaLean.C.toJInt .i64
    (if (JuliaLean.C.fromJInt y).toInt < 0 then -JuliaLean.C.fromJInt x
      else JuliaLean.C.fromJInt x)).val = _
  rw [scalar7_from_signed]
  split
  · rw [JuliaLean.C.fromJInt, ← BitVec.ofInt_neg]
    exact (toJInt_ofInt_val .i64) _
  · exact ((toJInt_ofInt_val .i64) x.val).trans
      (wrapInt_of_inRange .i64 x.val x.property)

theorem scalar7_unsigned_val (x : I64) :
    (JuliaLean.base.int.unsigned x).val = x.val % ((2 : Int)^64) := by
  change (JuliaLean.C.toJInt .u64 (BitVec.ofInt 64 x.val)).val = _
  exact scalar7_toU64_ofInt_val x.val

theorem scalar7_signed_val (x : U64) :
    (JuliaLean.base.int.signed x).val = wrapInt .i64 x.val := by
  change (JuliaLean.C.toJInt .i64 (BitVec.ofInt 64 x.val)).val = _
  exact (toJInt_ofInt_val .i64) x.val

theorem scalar7_rem_unsigned_val (x : U64) :
    (JuliaLean.base.int.remT .i64 x).val = wrapInt .i64 x.val := by
  change (JuliaLean.C.toJInt .i64 (BitVec.ofInt 64 x.val)).val = _
  exact (toJInt_ofInt_val .i64) x.val

theorem scalar7_from_unsigned (x : U64) :
    ((JuliaLean.C.fromJInt x).toNat : Int) = x.val := by
  have hb : 0 ≤ x.val ∧ x.val < 18446744073709551616 := by
    have := x.property
    change 0 ≤ x.val ∧ x.val ≤ 18446744073709551615 at this
    omega
  simp only [JuliaLean.C.fromJInt, BitVec.toNat_ofInt]
  change ((x.val % 18446744073709551616).toNat : Int) = x.val
  rw [Int.emod_eq_of_lt hb.1 hb.2, Int.toNat_of_nonneg hb.1]

theorem scalar7_abs_unsigned_val (x : I64) :
    (JuliaLean.base.int.unsigned (JuliaLean.base.int.abs x)).val = (x.val.natAbs : Int) := by
  rw [scalar7_unsigned_val]
  have habs : (JuliaLean.base.int.abs x).val =
      if x.val < 0 then wrapInt .i64 (-x.val) else x.val :=
    scalar7_flipsign_val x x
  rw [habs]
  have hb := scalar7_i64_bounds x
  split
  · rename_i hn
    rw [scalar7_wrap_mod, Int.ofNat_natAbs_of_nonpos (by omega)]
    apply Int.emod_eq_of_lt <;> omega
  · rename_i hp
    rw [Int.ofNat_natAbs_of_nonneg (by omega)]
    apply Int.emod_eq_of_lt <;> omega

theorem scalar7_udiv (x y : U64) (hy : y.val ≠ 0) :
    JuliaLean.base.int.divSame x y =
      .ok (JuliaLean.C.toJInt .u64 (BitVec.ofInt 64 (x.val / y.val))) := by
  unfold JuliaLean.base.int.divSame JuliaLean.base.int.div_BitUnsigned64
    JuliaLean.base.int.checked_udiv_int JuliaLean.C.jlCheckedUdivInt
    JuliaLean.C.integerDivide
  simp only [Bool.false_eq_true, ↓reduceIte, scalar7_from_unsigned,
    beq_iff_eq, hy, Bool.false_and, pure, Except.pure, JuliaLean.base.int.divideResult]
  rw [Int.tdiv_eq_ediv_of_nonneg x.property.1]
  rfl

theorem scalar7_step_sign (r : JuliaLean.base.range.StepRange I64 I64)
    (hn : rangeIsEmpty (.stepped r) = false) :
    (r.step.val < 0 → r.stop.val ≤ r.start.val) ∧
    (0 < r.step.val → r.start.val ≤ r.stop.val) := by
  change ((!JuliaLean.base.int.eqSame r.start r.stop) &&
    (JuliaLean.base.int.ltSame (int 0) r.step !=
      JuliaLean.base.int.ltSame r.start r.stop)) = false at hn
  rw [scalar7_eqSame, scalar7_ltSame, scalar7_ltSame] at hn
  change ((!decide (r.start.val = r.stop.val)) &&
    (decide (0 < r.step.val) != decide (r.start.val < r.stop.val))) = false at hn
  constructor
  · intro hs
    by_cases hle : r.stop.val ≤ r.start.val
    · exact hle
    · have hp : ¬ 0 < r.step.val := by omega
      have hne : r.start.val ≠ r.stop.val := by omega
      have hlt : r.start.val < r.stop.val := by omega
      simp only [hne, hp, hlt, decide_false, decide_true, Bool.not_false, Bool.true_and] at hn
      change true = false at hn
      cases hn
  · intro hs
    by_cases hle : r.start.val ≤ r.stop.val
    · exact hle
    · have hne : r.start.val ≠ r.stop.val := by omega
      have hlt : ¬ r.start.val < r.stop.val := by omega
      simp only [hne, hs, hlt, decide_false, decide_true, Bool.not_false, Bool.true_and] at hn
      change true = false at hn
      cases hn

theorem scalar7_neg_mod_congr {a b : Int}
    (h : a % ((2 : Int)^64) = b % ((2 : Int)^64)) :
    (-a) % ((2 : Int)^64) = (-b) % ((2 : Int)^64) := by
  have hsub : (0 - a) % ((2 : Int)^64) = (0 - b) % ((2 : Int)^64) := by
    rw [Int.sub_emod 0 a, Int.sub_emod 0 b, h]
  simpa only [Int.zero_sub] using hsub

theorem scalar7_neg_wrap_mod (z : Int) :
    (-wrapInt .i64 z) % ((2 : Int)^64) = (-z) % ((2 : Int)^64) :=
  scalar7_neg_mod_congr (scalar7_wrap_mod z)

theorem scalar7_step_numerator (r : JuliaLean.base.range.StepRange I64 I64)
    (hz : r.step.val ≠ 0) (hn : rangeIsEmpty (.stepped r) = false) :
    (JuliaLean.base.int.unsigned
      (JuliaLean.base.int.flipsign (JuliaLean.base.int.sub r.stop r.start) r.step)).val =
      ((r.stop.val - r.start.val).natAbs : Int) := by
  rw [scalar7_unsigned_val, scalar7_flipsign_val, sub_int_val]
  have hs := scalar7_step_sign r hn
  have hb₁ := scalar7_i64_bounds r.start
  have hb₂ := scalar7_i64_bounds r.stop
  split
  · rename_i hneg
    have hd := hs.1 hneg
    rw [scalar7_wrap_mod, scalar7_neg_wrap_mod,
      Int.ofNat_natAbs_of_nonpos (by omega)]
    apply Int.emod_eq_of_lt <;> omega
  · rename_i hpos
    have hd := hs.2 (by omega)
    rw [scalar7_wrap_mod, Int.ofNat_natAbs_of_nonneg (by omega)]
    apply Int.emod_eq_of_lt <;> omega

theorem scalar7_unit_cardinality (r : JuliaLean.base.range.UnitRange I64)
    (h : RangeConstructible (.unit r)) :
    (rangeCardinality (.unit r) : Int) = r.stop.val - r.start.val + 1 := by
  change r.start.val ≤ r.stop.val ∨ r.stop.val = r.start.val - 1 at h
  unfold rangeCardinality
  simp only [rangeIsEmpty, scalar7_ltSame]
  by_cases hn : r.stop.val < r.start.val
  · simp only [hn, decide_true, ite_true, Int.natCast_zero]
    omega
  · simp only [hn, decide_false, Bool.false_eq_true, ite_false]
    have hstep : (rangeStep (.unit r)).val = 1 := by
      change (JuliaLean.base.int.sub (int 1) (int 0)).val = 1
      decide
    simp only [rangeFirst, rangeLast, hstep]
    change ((((r.stop.val - r.start.val) / 1).toNat + 1 : Nat) : Int) = _
    rw [Int.ediv_one]
    omega

theorem scalar7_unit_length (r : JuliaLean.base.range.UnitRange I64)
    (h : RangeConstructible (.unit r)) :
    ∃ count : I64, rangeLength (.unit r) = .ok count ∧ MachineAxisCount (.unit r) count := by
  refine ⟨int 1 + (r.stop - r.start), rfl, ?_⟩
  change (wrapInt .i64 ((int 1).val + wrapInt .i64 (r.stop.val - r.start.val)) -
    (rangeCardinality (.unit r) : Int)) % ((2 : Int)^64) = 0
  rw [scalar7_unit_cardinality r h]
  change (wrapInt .i64 (1 + wrapInt .i64 (r.stop.val - r.start.val)) -
    (r.stop.val - r.start.val + 1)) % ((2 : Int)^64) = 0
  rw [Int.sub_emod, scalar7_wrap_mod, Int.add_emod, scalar7_wrap_mod]
  rw [← Int.add_emod, Int.add_comm 1, Int.sub_self, Int.zero_emod]

theorem scalar7_flip_roundtrip_mod (q : U64) (s : I64) :
    (JuliaLean.base.int.flipsign
      (JuliaLean.base.int.remT .i64
        (JuliaLean.base.int.unsigned
          (JuliaLean.base.int.flipsign (JuliaLean.base.int.signed q) s))) s).val %
        ((2 : Int)^64) = q.val % ((2 : Int)^64) := by
  let sq : I64 := JuliaLean.base.int.signed q
  let fq : I64 := JuliaLean.base.int.flipsign sq s
  let uq : U64 := JuliaLean.base.int.unsigned fq
  let rq : I64 := JuliaLean.base.int.remT .i64 uq
  change (JuliaLean.base.int.flipsign rq s).val % ((2 : Int)^64) = _
  have hr : rq.val = wrapInt .i64 uq.val := scalar7_rem_unsigned_val uq
  have hu : uq.val = fq.val % ((2 : Int)^64) := scalar7_unsigned_val fq
  have hf : fq.val = if s.val < 0 then wrapInt .i64 (-sq.val) else sq.val :=
    scalar7_flipsign_val sq s
  have hsq : sq.val = wrapInt .i64 q.val := scalar7_signed_val q
  rw [scalar7_flipsign_val rq s, hr, hu, hf, hsq]
  by_cases hs : s.val < 0
  · simp only [hs, ↓reduceIte, scalar7_wrap_mod, scalar7_neg_wrap_mod]
    have h := scalar7_neg_mod_congr (Int.emod_emod (-q.val) ((2 : Int)^64))
    simpa only [Int.neg_neg] using h
  · simp only [hs, ↓reduceIte, scalar7_wrap_mod, Int.emod_emod]


theorem scalar7_step_cardinality (r : JuliaLean.base.range.StepRange I64 I64)
    (h : RangeConstructible (.stepped r)) (hn : rangeIsEmpty (.stepped r) = false) :
    (rangeCardinality (.stepped r) : Int) =
      ((r.stop.val - r.start.val).natAbs : Int) / (r.step.val.natAbs : Int) + 1 := by
  have hs := scalar7_step_sign r hn
  have hz : r.step.val ≠ 0 := h.1
  have hm : (r.stop.val - r.start.val) % r.step.val = 0 := by
    have hh := h.2
    simpa only [hn, Bool.false_eq_true, ↓reduceIte] using hh
  have hdiv : r.step.val ∣ r.stop.val - r.start.val := Int.dvd_of_emod_eq_zero hm
  have hquot : (r.stop.val - r.start.val) / r.step.val =
      ((r.stop.val - r.start.val).natAbs : Int) / (r.step.val.natAbs : Int) := by
    by_cases hneg : r.step.val < 0
    · have hd := hs.1 hneg
      rw [Int.ofNat_natAbs_of_nonpos (by omega), Int.ofNat_natAbs_of_nonpos (by omega),
        Int.ediv_neg, Int.neg_ediv_of_dvd hdiv, Int.neg_neg]
    · have hp : 0 < r.step.val := by omega
      have hd := hs.2 hp
      rw [Int.ofNat_natAbs_of_nonneg (by omega), Int.ofNat_natAbs_of_nonneg (by omega)]
  have hnonneg : 0 ≤ (r.stop.val - r.start.val) / r.step.val := by
    rw [hquot]
    exact Int.ediv_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  unfold rangeCardinality
  rw [hn]
  simp only [Bool.false_eq_true, ↓reduceIte, rangeLast, rangeFirst, rangeStep,
    JuliaLean.base.range.step_StepRange, Int.natCast_add, Int.natCast_one,
    Int.toNat_of_nonneg hnonneg]
  rw [hquot]

theorem scalar7_step_length (r : JuliaLean.base.range.StepRange I64 I64)
    (h : RangeConstructible (.stepped r)) :
    ∃ count : I64, rangeLength (.stepped r) = .ok count ∧
      MachineAxisCount (.stepped r) count := by
  cases he : rangeIsEmpty (.stepped r) with
  | true =>
    refine ⟨int 0, ?_, ?_⟩
    · unfold rangeLength JuliaLean.base.range.length_OrdinalRange_bigints
      change (do
        if rangeIsEmpty (.stepped r) then return int 0
        let q ← unsignedDivSigned
          (JuliaLean.base.int.unsigned
            (JuliaLean.base.int.flipsign (JuliaLean.base.int.sub r.stop r.start) r.step)) r.step
        return JuliaLean.base.int.flipsign (JuliaLean.base.int.remT .i64 q) r.step + int 1) = _
      rw [he]
      rfl
    · change ((int 0).val - (rangeCardinality (.stepped r) : Int)) % ((2 : Int)^64) = 0
      unfold rangeCardinality
      rw [he]
      rfl
  | false =>
    let u : U64 := JuliaLean.base.int.unsigned
      (JuliaLean.base.int.flipsign (JuliaLean.base.int.sub r.stop r.start) r.step)
    let v : U64 := JuliaLean.base.int.unsigned (JuliaLean.base.int.abs r.step)
    have hv : v.val ≠ 0 := by
      change (JuliaLean.base.int.unsigned (JuliaLean.base.int.abs r.step)).val ≠ 0
      rw [scalar7_abs_unsigned_val]
      intro hz
      have hn : r.step.val.natAbs = 0 := by omega
      exact h.1 (Int.natAbs_eq_zero.mp hn)
    let q : U64 := JuliaLean.C.toJInt .u64 (BitVec.ofInt 64 (u.val / v.val))
    let z : I64 := JuliaLean.base.int.flipsign
      (JuliaLean.base.int.remT .i64
        (JuliaLean.base.int.unsigned (JuliaLean.base.int.flipsign (JuliaLean.base.int.signed q) r.step))) r.step
    refine ⟨z + int 1, ?_, ?_⟩
    · unfold rangeLength JuliaLean.base.range.length_OrdinalRange_bigints
      change (do
        if rangeIsEmpty (.stepped r) then return int 0
        let p ← unsignedDivSigned u r.step
        return JuliaLean.base.int.flipsign (JuliaLean.base.int.remT .i64 p) r.step + int 1) = _
      rw [he]
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold unsignedDivSigned JuliaLean.base.int.Generic.div_Unsigned_BitSigned
      rw [scalar7_udiv u v hv]
      rfl
    · have hc : (rangeCardinality (.stepped r) : Int) = u.val / v.val + 1 := by
        rw [scalar7_step_cardinality r h he]
        rw [show u.val = ((r.stop.val - r.start.val).natAbs : Int) from
          scalar7_step_numerator r h.1 he]
        rw [show v.val = (r.step.val.natAbs : Int) from scalar7_abs_unsigned_val r.step]
      have hz : z.val % ((2 : Int)^64) = (u.val / v.val) % ((2 : Int)^64) := by
        rw [scalar7_flip_roundtrip_mod q r.step]
        change (JuliaLean.C.toJInt .u64 (BitVec.ofInt 64 (u.val / v.val))).val % _ = _
        rw [scalar7_toU64_ofInt_val, Int.emod_emod]
      change (wrapInt .i64 (z.val + (int 1).val) -
        (rangeCardinality (.stepped r) : Int)) % ((2 : Int)^64) = 0
      rw [hc, Int.sub_emod, scalar7_wrap_mod]
      change ((z.val + 1) % ((2 : Int)^64) - (u.val / v.val + 1) % ((2 : Int)^64)) % _ = 0
      rw [Int.add_emod z.val 1, hz, ← Int.add_emod, Int.sub_self, Int.zero_emod]

theorem scalar7_range_count (r : OrdinalRange64) (h : RangeConstructible r) :
    ∃ count : I64, rangeLength r = .ok count ∧ MachineAxisCount r count := by
  cases r with
  | oneTo r => exact ⟨r.stop, rfl, rfl⟩
  | unit r => exact scalar7_unit_length r h
  | stepped r => exact scalar7_step_length r h

theorem scalar7_count_unique {axis : OrdinalRange64} {x y : I64}
    (hx : MachineAxisCount axis x) (hy : MachineAxisCount axis y) : x = y := by
  cases axis with
  | oneTo r => exact hx.trans hy.symm
  | unit r =>
    apply Subtype.ext
    have hxb := scalar7_i64_bounds x
    have hyb := scalar7_i64_bounds y
    change (x.val - (rangeCardinality (.unit r) : Int)) % 18446744073709551616 = 0 at hx
    change (y.val - (rangeCardinality (.unit r) : Int)) % 18446744073709551616 = 0 at hy
    omega
  | stepped r =>
    apply Subtype.ext
    have hxb := scalar7_i64_bounds x
    have hyb := scalar7_i64_bounds y
    change (x.val - (rangeCardinality (.stepped r) : Int)) % 18446744073709551616 = 0 at hx
    change (y.val - (rangeCardinality (.stepped r) : Int)) % 18446744073709551616 = 0 at hy
    omega

theorem scalar7_firstindex_eq (axis : OrdinalRange64) (count : I64)
    (hlen : rangeLength axis = .ok count) : regionRangeFirstindex axis = .ok (int 1) := by
  cases axis with
  | oneTo r =>
    unfold regionRangeFirstindex regionRangeAxis
    rw [hlen]
    rfl
  | unit r =>
    unfold regionRangeFirstindex regionRangeAxis
    rw [hlen]
    rfl
  | stepped r => rfl

theorem scalar7_lastindex_eq (axis : OrdinalRange64) (count : I64)
    (hlen : rangeLength axis = .ok count) : regionRangeLastindex axis = .ok count := by
  unfold regionRangeLastindex regionRangeAxis
  rw [hlen]
  rfl

theorem scalar7_axis_assigned (axis : OrdinalRange64) (index : I64)
    (h : RangeConstructible axis) :
    ∃ answer : Bool, regionRangeAssigned axis index = .ok answer ∧
      (answer = true ↔ DeclaredAxisMember axis index) := by
  rcases scalar7_range_count axis h with ⟨count, hlen, hcount⟩
  refine ⟨decide (1 ≤ index.val ∧ index.val ≤ count.val), ?_, ?_⟩
  · unfold regionRangeAssigned JuliaLean.base.range.isassigned_AbstractRange
    change (do
      let lo ← regionRangeFirstindex axis
      if !JuliaLean.base.int.leSame lo index then return false
      return JuliaLean.base.int.leSame index (← regionRangeLastindex axis)) = _
    rw [scalar7_firstindex_eq axis count hlen, scalar7_lastindex_eq axis count hlen]
    simp only [bind, Except.bind, pure, Except.pure]
    rw [scalar7_leSame, scalar7_leSame]
    change (if !decide (1 ≤ index.val) then .ok false
      else .ok (decide (index.val ≤ count.val))) =
        (.ok (decide (1 ≤ index.val ∧ index.val ≤ count.val)) : RegionResult Bool)
    by_cases hlo : 1 ≤ index.val
    · simp only [hlo, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    · simp only [hlo, decide_false, Bool.not_false, ↓reduceIte, false_and]
  · constructor
    · intro hb
      have hi := of_decide_eq_true hb
      exact ⟨count, hcount, hi.1, hi.2⟩
    · rintro ⟨other, hother, hlo, hhi⟩
      have hc : other = count := scalar7_count_unique hother hcount
      subst other
      exact decide_eq_true ⟨hlo, hhi⟩

theorem scalar7_assigned_core : ∀ (region : Region64) (indices : CI),
    (∀ axis ∈ region, RangeConstructible axis) → region.length = indices.length →
    ∃ answer : Bool, regionAssigned region indices = .ok answer ∧
      (answer = true ↔ DeclaredRegionMember region indices) := by
  intro region
  induction region with
  | nil =>
    intro indices hdomain hlen
    cases indices with
    | nil => exact ⟨true, rfl, by change (true = true ↔ True); exact ⟨fun _ => trivial, fun _ => rfl⟩⟩
    | cons i is => simp only [List.length_nil, List.length_cons] at hlen; omega
  | cons axis axes ih =>
    intro indices hdomain hlen
    cases indices with
    | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
    | cons index rest =>
      have ha : RangeConstructible axis := hdomain axis (by simp only [List.mem_cons, true_or])
      have hrest : ∀ a ∈ axes, RangeConstructible a := fun a h =>
        hdomain a (List.mem_cons_of_mem axis h)
      have hlens : axes.length = rest.length := by
        simp only [List.length_cons] at hlen
        omega
      rcases scalar7_axis_assigned axis index ha with ⟨headAnswer, hhead, hheadSpec⟩
      rcases ih rest hrest hlens with ⟨tailAnswer, htail, htailSpec⟩
      refine ⟨headAnswer && tailAnswer, ?_, ?_⟩
      · simp only [regionAssigned, hhead, bind, Except.bind]
        cases headAnswer with
        | false => rfl
        | true => exact htail
      · change ((headAnswer && tailAnswer) = true ↔
          DeclaredAxisMember axis index ∧ DeclaredRegionMember axes rest)
        simp only [Bool.and_eq_true, hheadSpec, htailSpec]

theorem Models1G5RegionIsassigned_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionAssignedCorrect := by
  intro region indices hdomain hlen
  exact scalar7_assigned_core region indices hdomain.2 hlen

theorem scalar7_add_val (x y : I64) :
    (JuliaLean.base.int.add x y).val = wrapInt .i64 (x.val + y.val) := by
  exact JuliaLean.Proofs.base.int.add_int_val x y

theorem scalar7_checkindex (count index : I64) :
    JuliaLean.base.abstractarray.checkindexOneTo count index =
      decide ((index.val - 1) % ((2 : Int)^64) < count.val % ((2 : Int)^64)) := by
  change decide (wrapInt .i64 (index.val - (int 1).val) % ((2 : Int)^64) <
    count.val % ((2 : Int)^64)) = _
  have h1 : (int 1).val = 1 := by decide
  simp only [h1, scalar7_wrap_mod]

theorem scalar7_address_iff (axis : OrdinalRange64) (index count : I64)
    (hc : MachineAxisCount axis count) :
    MachineAxisAddress axis index ↔
      (index.val - 1) % ((2 : Int)^64) < count.val % ((2 : Int)^64) := by
  constructor
  · rintro ⟨other, hother, hi⟩
    have he : other = count := scalar7_count_unique hother hc
    subst other
    exact hi
  · intro hi
    exact ⟨count, hc, hi⟩

theorem scalar7_counts_stops (counts : CI) :
    (counts.map (fun count => OrdinalRange64.oneTo ⟨count⟩)).map rangeLast = counts := by
  induction counts with
  | nil => rfl
  | cons count counts ih => simp only [List.map_cons, rangeLast, ih]

theorem scalar7_axes_counts : ∀ region : Region64,
    (∀ axis ∈ region, RangeConstructible axis) →
    ∃ counts : CI, regionSize region = .ok counts ∧
      regionAxes region = .ok (counts.map (fun count => OrdinalRange64.oneTo ⟨count⟩)) ∧
      Coordinatewise MachineAxisCount region counts := by
  intro region
  induction region with
  | nil => intro h; exact ⟨[], rfl, rfl, trivial⟩
  | cons axis axes ih =>
    intro h
    rcases scalar7_range_count axis (h axis (by simp only [List.mem_cons, true_or])) with
      ⟨count, hlen, hc⟩
    rcases ih (fun a ha => h a (List.mem_cons_of_mem axis ha)) with
      ⟨counts, hsize, haxes, hcounts⟩
    have haxis : regionRangeAxis axis = .ok (.oneTo ⟨count⟩) := by
      unfold regionRangeAxis
      rw [hlen]
      rfl
    unfold regionSize at hsize
    unfold regionAxes at haxes
    refine ⟨count :: counts, ?_, ?_, ⟨hc, hcounts⟩⟩
    · simp only [regionSize, List.mapM_cons, hlen, bind, Except.bind,
        hsize, pure, Except.pure]
    · simp only [regionAxes, List.mapM_cons, haxis, bind, Except.bind,
        haxes, pure, Except.pure, List.map_cons]

theorem scalar7_outer_bounds : ∀ (region : Region64) (counts indices : CI),
    Coordinatewise MachineAxisCount region counts → region.length = indices.length →
    (regionOuterIndicesBounds counts indices = true ↔ MachineRegionAddress region indices) := by
  intro region
  induction region with
  | nil =>
    intro counts indices hc hlen
    cases counts with
    | cons count counts => exact False.elim hc
    | nil =>
      cases indices with
      | nil => change (true = true ↔ True); exact ⟨fun _ => trivial, fun _ => rfl⟩
      | cons index rest => simp only [List.length_nil, List.length_cons] at hlen; omega
  | cons axis axes ih =>
    intro counts indices hc hlen
    cases counts with
    | nil => exact False.elim hc
    | cons count counts =>
      cases indices with
      | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
      | cons index indices =>
        have hlen' : axes.length = indices.length := by
          simp only [List.length_cons] at hlen
          omega
        have ht := ih counts indices hc.2 hlen'
        change ((JuliaLean.base.abstractarray.checkindexOneTo count index &&
            regionOuterIndicesBounds counts indices) = true ↔
          MachineAxisAddress axis index ∧ MachineRegionAddress axes indices)
        rw [Bool.and_eq_true, scalar7_checkindex, decide_eq_true_eq, ht,
          scalar7_address_iff axis index count hc.1]

theorem scalar7_bounds_boolean (region : Region64) (indices : CI)
    (h : ∀ axis ∈ region, RangeConstructible axis) (hlen : region.length = indices.length) :
    ∃ answer : Bool, regionBoundsBoolean region indices = .ok answer ∧
      (answer = true ↔ MachineRegionAddress region indices) := by
  rcases scalar7_axes_counts region h with ⟨counts, hsize, haxes, hc⟩
  refine ⟨regionOuterIndicesBounds counts indices, ?_, scalar7_outer_bounds region counts indices hc hlen⟩
  unfold regionBoundsBoolean
  rw [haxes]
  simp only [bind, Except.bind, pure, Except.pure, scalar7_counts_stops]

theorem scalar7_scalar_bounds (region : Region64) (indices : CI) (answer : Bool)
    (hb : regionBoundsBoolean region indices = .ok answer) :
    regionScalarBounds region indices =
      if answer then .ok () else .error (.jl .boundsError) := by
  have he : regionScalarBounds region indices = (do
      let b ← regionBoundsBoolean region indices
      if !b then throw (.jl .boundsError)) := by
    unfold regionScalarBounds regionBoundsBoolean
    cases regionAxes region <;> rfl
  rw [he, hb]
  cases answer <;> rfl

theorem scalar7_inbounds_coordinate (axis : OrdinalRange64) (index : I64) :
    ∃ coordinate : I64, regionRangeInboundsGet axis index = .ok coordinate ∧
      AddressedCoordinate axis index coordinate := by
  cases axis with
  | oneTo r =>
    refine ⟨index, rfl, ?_⟩
    have hs : (rangeStep (.oneTo r)).val = 1 := by
      change (JuliaLean.base.int.sub (int 1) (int 0)).val = 1
      decide
    have hf : (rangeFirst (.oneTo r)).val = 1 := by
      change (int 1).val = 1
      decide
    unfold AddressedCoordinate
    rw [hf, hs, Int.mul_one]
    have he : index.val - (1 + (index.val - 1)) = 0 := by omega
    rw [he, Int.zero_emod]
  | unit r =>
    refine ⟨JuliaLean.base.int.add r.start (JuliaLean.base.int.sub index (int 1)), rfl, ?_⟩
    have hs : (rangeStep (.unit r)).val = 1 := by
      change (JuliaLean.base.int.sub (int 1) (int 0)).val = 1
      decide
    unfold AddressedCoordinate
    rw [hs, Int.mul_one, scalar7_add_val, sub_int_val]
    change (wrapInt .i64 (r.start.val + wrapInt .i64 (index.val - 1)) -
      (r.start.val + (index.val - 1))) % ((2 : Int)^64) = 0
    rw [Int.sub_emod, scalar7_wrap_mod, Int.add_emod,
      scalar7_wrap_mod, ← Int.add_emod, Int.sub_self, Int.zero_emod]
  | stepped r =>
    refine ⟨r.start + (index - int 1) * r.step, rfl, ?_⟩
    change (wrapInt .i64 (r.start.val +
        wrapInt .i64 (wrapInt .i64 (index.val - (int 1).val) * r.step.val)) -
      (r.start.val + (index.val - 1) * r.step.val)) % ((2 : Int)^64) = 0
    have h1 : (int 1).val = 1 := by decide
    rw [h1, Int.sub_emod, scalar7_wrap_mod, Int.add_emod, scalar7_wrap_mod,
      Int.mul_emod, scalar7_wrap_mod, ← Int.mul_emod, ← Int.add_emod,
      Int.sub_self, Int.zero_emod]

def scalar7_AffineCoordinates : Region64 → CI → CI → Prop
  | [], [], [] => True
  | axis :: axes, index :: indices, coordinate :: coordinates =>
      AddressedCoordinate axis index coordinate ∧ scalar7_AffineCoordinates axes indices coordinates
  | _, _, _ => False

theorem scalar7_inbounds_map : ∀ (region : Region64) (indices : CI),
    region.length = indices.length →
    ∃ coordinates : CI,
      (region.zip indices).mapM (fun (r, i) => regionRangeInboundsGet r i) = .ok coordinates ∧
      scalar7_AffineCoordinates region indices coordinates := by
  intro region
  induction region with
  | nil =>
    intro indices hlen
    cases indices with
    | nil => exact ⟨[], rfl, trivial⟩
    | cons i is => simp only [List.length_nil, List.length_cons] at hlen; omega
  | cons axis axes ih =>
    intro indices hlen
    cases indices with
    | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
    | cons index rest =>
      have hlens : axes.length = rest.length := by
        simp only [List.length_cons] at hlen
        omega
      rcases scalar7_inbounds_coordinate axis index with ⟨coordinate, hhead, hc⟩
      rcases ih rest hlens with ⟨coordinates, htail, hcs⟩
      refine ⟨coordinate :: coordinates, ?_, ⟨hc, hcs⟩⟩
      simp only [List.zip_cons_cons, List.mapM_cons, hhead, htail,
        bind, Except.bind, pure, Except.pure]

theorem scalar7_affine_observe : ∀ (region : Region64) (indices coordinates : CI),
    scalar7_AffineCoordinates region indices coordinates →
    coordinates.length = region.length ∧
      ∀ (k : Nat) (axis : OrdinalRange64) (index : I64),
        region[k]? = some axis → indices[k]? = some index →
        ∃ coordinate : I64, coordinates[k]? = some coordinate ∧ AddressedCoordinate axis index coordinate := by
  intro region
  induction region with
  | nil =>
    intro indices coordinates h
    cases indices <;> cases coordinates <;> try exact False.elim h
    refine ⟨rfl, ?_⟩
    intro k axis index ha hi
    simp only [List.getElem?_nil] at ha
    contradiction
  | cons a as ih =>
    intro indices coordinates h
    cases indices with
    | nil => exact False.elim h
    | cons i is =>
      cases coordinates with
      | nil => exact False.elim h
      | cons c cs =>
        rcases ih is cs h.2 with ⟨hl, hnth⟩
        refine ⟨by simp only [List.length_cons, hl], ?_⟩
        intro k axis index ha hi
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hi
          subst axis
          subst index
          exact ⟨c, rfl, h.1⟩
        | succ k =>
          simp only [List.getElem?_cons_succ] at ha hi ⊢
          exact hnth k axis index ha hi

theorem scalar7_tuple_identity (coordinates : CI) :
    cartesianTuple (cartesianInner (fun x : I64 => (.ok x : RegionResult I64))) coordinates =
      .ok coordinates := by
  unfold cartesianTuple cartesianInner
  induction coordinates with
  | nil => rfl
  | cons coordinate coordinates ih =>
    simp only [List.mapM_cons, ih, bind, Except.bind, pure, Except.pure]

theorem scalar7_scalar_result (region : Region64) (indices : CI) (answer : Bool)
    (hb : regionBoundsBoolean region indices = .ok answer)
    (hlen : region.length = indices.length) :
    ∃ coordinates : CI, scalar7_AffineCoordinates region indices coordinates ∧
      regionScalarGet region indices = if answer then .ok coordinates else .error (.jl .boundsError) := by
  rcases scalar7_inbounds_map region indices hlen with ⟨coordinates, hmap, hgeometry⟩
  refine ⟨coordinates, hgeometry, ?_⟩
  unfold regionScalarGet
  rw [scalar7_scalar_bounds region indices answer hb]
  cases answer with
  | false => rfl
  | true =>
    simp only [↓reduceIte, bind, Except.bind]
    rw [hmap]
    simp only [bind, Except.bind, scalar7_tuple_identity]

theorem Models1G5RegionScalarMachineGeometry_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionScalarAccessMachineGeometry := by
  intro region indices hdomain hlen
  rcases scalar7_bounds_boolean region indices hdomain.2 hlen with ⟨answer, hb, hspec⟩
  rcases scalar7_scalar_result region indices answer hb hlen with ⟨coordinates, hc, hget⟩
  cases answer with
  | false =>
    rw [hget]
    change ¬ MachineRegionAddress region indices
    intro hi
    exact Bool.false_ne_true (hspec.mpr hi)
  | true =>
    rw [hget]
    exact ⟨hspec.mp rfl, scalar7_affine_observe region indices coordinates hc⟩

theorem scalar7_get_default_formula {D : Type} (region : Region64) (indices : CI) (default : D) :
    regionGetDefaultSameRank region indices default = (do
      if ← regionBoundsBoolean region indices then
        Sum.inl <$> regionScalarGet region indices
      else return .inr default) := by
  cases indices <;> rfl

theorem Models1G5RegionGetDefault_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionGetDefaultCorrect := by
  intro D region indices default hdomain hlen
  rcases scalar7_bounds_boolean region indices hdomain.2 hlen with ⟨answer, hb, hspec⟩
  rcases scalar7_scalar_result region indices answer hb hlen with ⟨coordinates, hc, hget⟩
  rw [scalar7_get_default_formula, hb]
  cases answer with
  | false =>
    change default = default ∧ ¬ MachineRegionAddress region indices
    exact ⟨rfl, fun hi => Bool.false_ne_true (hspec.mpr hi)⟩
  | true =>
    simp only [↓reduceIte, bind, Except.bind]
    rw [hget]
    exact ⟨hspec.mp rfl, scalar7_affine_observe region indices coordinates hc⟩

end Models1Group5.Topic9

set_option maxRecDepth 4096

namespace Models1Group5.Topic9
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5
open ConversionContracts

theorem ctor7_int_zero : (int 0).val = 0 := by decide

theorem ctor7_unit_step (r : JuliaLean.base.range.UnitRange I64) :
    rangeStep (.unit r) = int 1 := by rfl

theorem ctor7_oneTo_step (r : JuliaLean.base.range.OneTo I64) :
    rangeStep (.oneTo r) = int 1 := by rfl

theorem ctor7_empty_iff (a : OrdinalRange64) :
    rangeIsEmpty a = true ↔ rangeCardinality a = 0 := by
  unfold rangeCardinality
  cases h : rangeIsEmpty a <;> simp only [Bool.false_eq_true, ↓reduceIte,
    Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, iff_self]

theorem ctor7_stride_ne (a : OrdinalRange64) (ha : RangeConstructible a) :
    (rangeStep a).val ≠ 0 := by
  cases a with
  | oneTo r => rw [ctor7_oneTo_step, int_one]; decide
  | unit r => rw [ctor7_unit_step, int_one]; decide
  | stepped r => exact ha.1

theorem ctor7_empty_fields (a : OrdinalRange64) (ha : RangeConstructible a) :
    rangeIsEmpty a = decide ((0 < (rangeStep a).val ∧ (rangeLast a).val < (rangeFirst a).val) ∨
      ((rangeStep a).val < 0 ∧ (rangeFirst a).val < (rangeLast a).val)) := by
  cases a with
  | oneTo r =>
    rw [ctor7_oneTo_step, int_one]
    change JuliaLean.base.int.ltSame r.stop (int 1) = _
    rw [scalar7_ltSame, int_one]
    change decide (r.stop.val < 1) = decide ((0 < (1 : Int) ∧ r.stop.val < 1) ∨
      ((1 : Int) < 0 ∧ 1 < r.stop.val))
    simp only [Int.lt_irrefl, show (0 : Int) < 1 from by decide,
      show ¬((1 : Int) < 0) from by decide, true_and, false_and, or_false]
  | unit r =>
    rw [ctor7_unit_step, int_one]
    change JuliaLean.base.int.ltSame r.stop r.start = _
    rw [scalar7_ltSame]
    change decide (r.stop.val < r.start.val) = decide ((0 < (1 : Int) ∧ r.stop.val < r.start.val) ∨
      ((1 : Int) < 0 ∧ r.start.val < r.stop.val))
    simp only [show (0 : Int) < 1 from by decide,
      show ¬((1 : Int) < 0) from by decide, true_and, false_and, or_false]
  | stepped r =>
    have hn := ha.1
    change ((!JuliaLean.base.int.eqSame r.start r.stop) &&
      (JuliaLean.base.int.ltSame (int 0) r.step != JuliaLean.base.int.ltSame r.start r.stop)) = _
    rw [scalar7_eqSame, scalar7_ltSame, scalar7_ltSame, ctor7_int_zero]
    change ((!decide (r.start.val = r.stop.val)) &&
      (decide (0 < r.step.val) != decide (r.start.val < r.stop.val))) =
      decide ((0 < r.step.val ∧ r.stop.val < r.start.val) ∨
        (r.step.val < 0 ∧ r.start.val < r.stop.val))
    by_cases hp : 0 < r.step.val
    · by_cases he : r.start.val = r.stop.val
      · simp only [hp, he, decide_true, Bool.not_true, Bool.false_and, Int.lt_irrefl,
          and_false, or_self, decide_false]
      · by_cases hlt : r.start.val < r.stop.val
        · have hle : ¬r.stop.val < r.start.val := by omega
          have hs : ¬r.step.val < 0 := by omega
          simp only [he, hp, hlt, hle, hs, decide_false, decide_true, Bool.not_false,
            bne_self_eq_false, Bool.true_and, true_and, false_and, or_self]
        · have hle : r.stop.val < r.start.val := by omega
          simp only [he, hp, hlt, hle, decide_false, decide_true, Bool.not_false,
            Bool.true_and, true_and, false_and, and_false, or_false, true_or]
          decide
    · have hs : r.step.val < 0 := by omega
      by_cases he : r.start.val = r.stop.val
      · simp only [hp, he, decide_false, Bool.not_true, decide_true, Bool.false_and,
          Int.lt_irrefl, and_false, or_self]
      · by_cases hlt : r.start.val < r.stop.val
        · simp only [he, hp, hs, hlt, decide_false, decide_true, Bool.not_false,
            Bool.true_and, false_and, true_and, false_or]
          decide
        · simp only [he, hp, hs, hlt, decide_false, decide_true, Bool.not_false,
            Bool.true_and, false_and, true_and, false_or, bne_self_eq_false]

theorem ctor7_nonempty_flag (a : OrdinalRange64) (ha : 0 < rangeCardinality a) :
    rangeIsEmpty a = false := by
  have h := ctor7_empty_iff a
  cases he : rangeIsEmpty a with
  | false => rfl
  | true =>
    have hz := h.mp he
    omega

theorem ctor7_nonempty_last (a : OrdinalRange64) (ha : RangeConstructible a)
    (hn : 0 < rangeCardinality a) :
    (rangeLast a).val = (rangeFirst a).val +
      ((rangeCardinality a - 1 : Nat) : Int) * (rangeStep a).val := by
  have he := ctor7_nonempty_flag a hn
  have hd := ctor7_empty_fields a ha
  have hs := ctor7_stride_ne a ha
  rw [he] at hd
  have hdir : ¬ ((0 < (rangeStep a).val ∧ (rangeLast a).val < (rangeFirst a).val) ∨
      ((rangeStep a).val < 0 ∧ (rangeFirst a).val < (rangeLast a).val)) := by
    exact of_decide_eq_false hd.symm
  have hq : 0 ≤ ((rangeLast a).val - (rangeFirst a).val) / (rangeStep a).val := by
    by_cases hp : 0 < (rangeStep a).val
    · apply Int.ediv_nonneg <;> omega
    · apply Int.ediv_nonneg_of_nonpos_of_nonpos <;> omega
  have hm : ((rangeLast a).val - (rangeFirst a).val) % (rangeStep a).val = 0 := by
    cases a with
    | oneTo r => simp only [ctor7_oneTo_step, int_one, Int.emod_one]
    | unit r => simp only [ctor7_unit_step, int_one, Int.emod_one]
    | stepped r =>
      have hc := ha.2
      change (r.stop.val - r.start.val) % r.step.val = 0
      simpa only [he, Bool.false_eq_true, ↓reduceIte] using hc
  unfold rangeCardinality
  rw [he]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, Int.toNat_of_nonneg hq]
  have hdiv := Int.ediv_mul_cancel_of_emod_eq_zero hm
  omega

theorem ctor7_card_one_iff (a : OrdinalRange64) (ha : RangeConstructible a)
    (hn : 0 < rangeCardinality a) :
    rangeCardinality a = 1 ↔ (rangeFirst a).val = (rangeLast a).val := by
  constructor
  · intro hc
    have hl := ctor7_nonempty_last a ha hn
    rw [hc] at hl
    simp only [Nat.sub_self, Int.natCast_zero, Int.zero_mul, Int.add_zero] at hl
    exact hl.symm
  · intro hl
    have he := ctor7_nonempty_flag a hn
    unfold rangeCardinality
    rw [he]
    simp only [Bool.false_eq_true, ↓reduceIte, hl, Int.sub_self, Int.zero_ediv,
      Int.toNat_zero, Nat.zero_add]

theorem ctor7_values_card {a b : OrdinalRange64} (h : SameAxisValues a b) :
    rangeCardinality a = rangeCardinality b := by
  have h1 := h (rangeCardinality a)
  have h2 := h (rangeCardinality b)
  unfold AxisValueAt at h1 h2
  by_cases hlt : rangeCardinality a < rangeCardinality b
  · simp only [Nat.lt_irrefl, hlt, ↓reduceIte] at h1
    contradiction
  · by_cases hgt : rangeCardinality b < rangeCardinality a
    · simp only [Nat.lt_irrefl, hgt, ↓reduceIte] at h2
      contradiction
    · omega

theorem ctor7_values_first {a b : OrdinalRange64} (h : SameAxisValues a b)
    (ha : 0 < rangeCardinality a) : (rangeFirst a).val = (rangeFirst b).val := by
  have hb : 0 < rangeCardinality b := by rw [← ctor7_values_card h]; exact ha
  have h0 := h 0
  simp only [AxisValueAt, ha, hb, ↓reduceIte, Int.natCast_zero,
    Int.zero_mul, Int.add_zero] at h0
  exact Option.some.inj h0

theorem ctor7_values_step {a b : OrdinalRange64} (h : SameAxisValues a b)
    (ha : 1 < rangeCardinality a) : (rangeStep a).val = (rangeStep b).val := by
  have hb : 1 < rangeCardinality b := by rw [← ctor7_values_card h]; exact ha
  have h1 := h 1
  have h0 := ctor7_values_first h (by omega)
  simp only [AxisValueAt, ha, hb, ↓reduceIte, Int.natCast_one,
    Int.one_mul] at h1
  have he := Option.some.inj h1
  omega

theorem ctor7_values_of_fields {a b : OrdinalRange64}
    (hc : rangeCardinality a = rangeCardinality b)
    (hf : 0 < rangeCardinality a → (rangeFirst a).val = (rangeFirst b).val)
    (hs : 1 < rangeCardinality a → (rangeStep a).val = (rangeStep b).val) :
    SameAxisValues a b := by
  intro k
  unfold AxisValueAt
  rw [← hc]
  by_cases hk : k < rangeCardinality a
  · simp only [hk, ↓reduceIte]
    by_cases hz : k = 0
    · subst k
      simp only [Int.natCast_zero, Int.zero_mul, Int.add_zero, hf hk]
    · rw [hf (by omega), hs (by omega)]
  · simp only [hk, ↓reduceIte]

theorem ctor7_values_last {a b : OrdinalRange64} (ha : RangeConstructible a)
    (hb : RangeConstructible b) (h : SameAxisValues a b) (hn : 0 < rangeCardinality a) :
    (rangeLast a).val = (rangeLast b).val := by
  have hc := ctor7_values_card h
  have hf := ctor7_values_first h hn
  have hbpos : 0 < rangeCardinality b := by omega
  have hla := ctor7_nonempty_last a ha hn
  have hlb := ctor7_nonempty_last b hb hbpos
  by_cases h1 : rangeCardinality a = 1
  · have h2 : rangeCardinality b = 1 := by omega
    rw [h1] at hla
    rw [h2] at hlb
    simp only [Nat.sub_self, Int.natCast_zero, Int.zero_mul, Int.add_zero] at hla hlb
    omega
  · have hs := ctor7_values_step h (by omega)
    rw [hc, hf, hs] at hla
    exact hla.trans hlb.symm

theorem ctor7_equal_fields_values {a b : OrdinalRange64}
    (ha : RangeConstructible a) (hb : RangeConstructible b)
    (hf : (rangeFirst a).val = (rangeFirst b).val)
    (hs : (rangeStep a).val = (rangeStep b).val)
    (hl : (rangeLast a).val = (rangeLast b).val) : SameAxisValues a b := by
  have he : rangeIsEmpty a = rangeIsEmpty b := by
    rw [ctor7_empty_fields a ha, ctor7_empty_fields b hb, hf, hs, hl]
  have hc : rangeCardinality a = rangeCardinality b := by
    unfold rangeCardinality
    rw [he, hf, hs, hl]
  exact ctor7_values_of_fields hc (fun _ => hf) (fun _ => hs)

theorem ctor7_empty_values {a b : OrdinalRange64}
    (ha : rangeIsEmpty a = true) (hb : rangeIsEmpty b = true) : SameAxisValues a b := by
  have hca := (ctor7_empty_iff a).mp ha
  have hcb := (ctor7_empty_iff b).mp hb
  apply ctor7_values_of_fields (hca.trans hcb.symm) <;> intro hh <;> omega

theorem ctor7_endpoints_card_one (a : OrdinalRange64) (ha : RangeConstructible a)
    (he : (rangeFirst a).val = (rangeLast a).val) : rangeCardinality a = 1 := by
  have hf : rangeIsEmpty a = false := by
    rw [ctor7_empty_fields a ha, he]
    simp only [Int.lt_irrefl, and_false, or_self, decide_false]
  unfold rangeCardinality
  rw [hf, he]
  simp only [Bool.false_eq_true, ↓reduceIte, Int.sub_self, Int.zero_ediv,
    Int.toNat_zero, Nat.zero_add]

def ctor7_genericBool (a b : OrdinalRange64) : Bool :=
  if rangeIsEmpty a then rangeIsEmpty b
  else if decide ((rangeFirst a).val = (rangeLast a).val) then
    decide ((rangeFirst b).val = (rangeLast b).val) &&
      decide ((rangeFirst a).val = (rangeFirst b).val)
  else decide ((rangeFirst a).val = (rangeFirst b).val) &&
    decide ((rangeStep a).val = (rangeStep b).val) &&
    decide ((rangeLast a).val = (rangeLast b).val)

theorem ctor7_generic_sound {a b : OrdinalRange64}
    (ha : RangeConstructible a) (hb : RangeConstructible b)
    (h : ctor7_genericBool a b = true) : SameAxisValues a b := by
  unfold ctor7_genericBool at h
  split at h
  · rename_i he
    exact ctor7_empty_values he h
  · split at h
    · rename_i he
      have hea : (rangeFirst a).val = (rangeLast a).val := of_decide_eq_true he
      have heb : (rangeFirst b).val = (rangeLast b).val :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
      have hf : (rangeFirst a).val = (rangeFirst b).val :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
      have hca := ctor7_endpoints_card_one a ha hea
      have hcb := ctor7_endpoints_card_one b hb heb
      apply ctor7_values_of_fields (hca.trans hcb.symm)
      · exact fun _ => hf
      · intro hh
        omega
    · have ht := Bool.and_eq_true_iff.mp h
      have hf := of_decide_eq_true (Bool.and_eq_true_iff.mp ht.1).1
      have hs := of_decide_eq_true (Bool.and_eq_true_iff.mp ht.1).2
      have hl := of_decide_eq_true ht.2
      exact ctor7_equal_fields_values ha hb hf hs hl

theorem ctor7_generic_complete {a b : OrdinalRange64}
    (ha : RangeConstructible a) (hb : RangeConstructible b)
    (hn : 0 < rangeCardinality a) (h : SameAxisValues a b) :
    ctor7_genericBool a b = true := by
  have he := ctor7_nonempty_flag a hn
  have hc := ctor7_values_card h
  have hf := ctor7_values_first h hn
  have hl := ctor7_values_last ha hb h hn
  unfold ctor7_genericBool
  rw [he]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hs : (rangeFirst a).val = (rangeLast a).val
  · have hbend : (rangeFirst b).val = (rangeLast b).val := by omega
    rw [decide_eq_true hs]
    apply Bool.and_eq_true_iff.mpr
    exact ⟨decide_eq_true hbend, decide_eq_true hf⟩
  · have hcard : 1 < rangeCardinality a := by
      have hone := ctor7_card_one_iff a ha hn
      omega
    have hstep := ctor7_values_step h hcard
    rw [decide_eq_false hs]
    apply Bool.and_eq_true_iff.mpr
    exact ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hf, decide_eq_true hstep⟩,
      decide_eq_true hl⟩

theorem ctor7_values_symm {a b : OrdinalRange64} (h : SameAxisValues a b) :
    SameAxisValues b a := fun k => (h k).symm

theorem ctor7_generic_true_swap {a b : OrdinalRange64}
    (ha : RangeConstructible a) (hb : RangeConstructible b)
    (h : ctor7_genericBool a b = true) : ctor7_genericBool b a = true := by
  have hv := ctor7_generic_sound ha hb h
  have hc := ctor7_values_card hv
  by_cases hn : 0 < rangeCardinality b
  · exact ctor7_generic_complete hb ha hn (ctor7_values_symm hv)
  · have hb0 : rangeCardinality b = 0 := by omega
    have ha0 : rangeCardinality a = 0 := by omega
    have hea := (ctor7_empty_iff a).mpr ha0
    have heb := (ctor7_empty_iff b).mpr hb0
    simp only [ctor7_genericBool, heb, hea, ↓reduceIte]

theorem ctor7_generic_symm {a b : OrdinalRange64}
    (ha : RangeConstructible a) (hb : RangeConstructible b) :
    ctor7_genericBool a b = ctor7_genericBool b a := by
  apply Bool.eq_iff_iff.mpr
  exact ⟨ctor7_generic_true_swap ha hb, ctor7_generic_true_swap hb ha⟩

def ctor7_unitBool (a b : OrdinalRange64) : Bool :=
  (rangeIsEmpty a && rangeIsEmpty b) ||
    (decide ((rangeFirst a).val = (rangeFirst b).val) &&
      decide ((rangeLast a).val = (rangeLast b).val))

theorem ctor7_unit_sound {a b : OrdinalRange64}
    (ha : RangeConstructible a) (hb : RangeConstructible b)
    (hs : (rangeStep a).val = (rangeStep b).val)
    (h : ctor7_unitBool a b = true) : SameAxisValues a b := by
  rcases Bool.or_eq_true_iff.mp h with he | hf
  · exact ctor7_empty_values (Bool.and_eq_true_iff.mp he).1 (Bool.and_eq_true_iff.mp he).2
  · exact ctor7_equal_fields_values ha hb
      (of_decide_eq_true (Bool.and_eq_true_iff.mp hf).1) hs
      (of_decide_eq_true (Bool.and_eq_true_iff.mp hf).2)

theorem ctor7_unit_complete {a b : OrdinalRange64}
    (ha : RangeConstructible a) (hb : RangeConstructible b)
    (hn : 0 < rangeCardinality a) (h : SameAxisValues a b) :
    ctor7_unitBool a b = true := by
  have hf := ctor7_values_first h hn
  have hl := ctor7_values_last ha hb h hn
  apply Bool.or_eq_true_iff.mpr
  exact Or.inr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hf, decide_eq_true hl⟩)

theorem ctor7_unit_symm (a b : OrdinalRange64) :
    ctor7_unitBool a b = ctor7_unitBool b a := by
  apply Bool.eq_iff_iff.mpr
  simp only [ctor7_unitBool, Bool.or_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_eq]
  constructor
  · intro h
    rcases h with ⟨ha, hb⟩ | ⟨hf, hl⟩
    · exact Or.inl ⟨hb, ha⟩
    · exact Or.inr ⟨hf.symm, hl.symm⟩
  · intro h
    rcases h with ⟨ha, hb⟩ | ⟨hf, hl⟩
    · exact Or.inl ⟨hb, ha⟩
    · exact Or.inr ⟨hf.symm, hl.symm⟩

def ctor7_axisBool (a b : OrdinalRange64) : Bool :=
  match a, b with
  | .oneTo x, .oneTo y => decide (x.stop.val = y.stop.val)
  | .oneTo _, .unit _ | .unit _, .oneTo _ | .unit _, .unit _ => ctor7_unitBool a b
  | _, _ => ctor7_genericBool a b

theorem ctor7_axis_sound {a b : OrdinalRange64}
    (ha : RangeConstructible a) (hb : RangeConstructible b)
    (h : ctor7_axisBool a b = true) : SameAxisValues a b := by
  cases a with
  | oneTo x =>
    cases b with
    | oneTo y =>
      have he : x.stop = y.stop := Subtype.ext (of_decide_eq_true h)
      cases x
      cases y
      cases he
      exact fun _ => rfl
    | unit y => exact ctor7_unit_sound ha hb rfl h
    | stepped y => exact ctor7_generic_sound ha hb h
  | unit x =>
    cases b with
    | oneTo y => exact ctor7_unit_sound ha hb rfl h
    | unit y => exact ctor7_unit_sound ha hb rfl h
    | stepped y => exact ctor7_generic_sound ha hb h
  | stepped x =>
    cases b <;> exact ctor7_generic_sound ha hb h

theorem ctor7_axis_complete {a b : OrdinalRange64}
    (ha : RangeConstructible a) (hb : RangeConstructible b)
    (hn : 0 < rangeCardinality a) (h : SameAxisValues a b) :
    ctor7_axisBool a b = true := by
  cases a with
  | oneTo x =>
    cases b with
    | oneTo y =>
      have hl := ctor7_values_last ha hb h hn
      exact decide_eq_true hl
    | unit y => exact ctor7_unit_complete ha hb hn h
    | stepped y => exact ctor7_generic_complete ha hb hn h
  | unit x =>
    cases b with
    | oneTo y => exact ctor7_unit_complete ha hb hn h
    | unit y => exact ctor7_unit_complete ha hb hn h
    | stepped y => exact ctor7_generic_complete ha hb hn h
  | stepped x =>
    cases b <;> exact ctor7_generic_complete ha hb hn h

theorem ctor7_axis_symm {a b : OrdinalRange64}
    (ha : RangeConstructible a) (hb : RangeConstructible b) :
    ctor7_axisBool a b = ctor7_axisBool b a := by
  cases a with
  | oneTo x =>
    cases b with
    | oneTo y => simp only [ctor7_axisBool, eq_comm]
    | unit y => exact ctor7_unit_symm _ _
    | stepped y => exact ctor7_generic_symm ha hb
  | unit x =>
    cases b with
    | oneTo y => exact ctor7_unit_symm _ _
    | unit y => exact ctor7_unit_symm _ _
    | stepped y => exact ctor7_generic_symm ha hb
  | stepped x =>
    cases b <;> exact ctor7_generic_symm ha hb


theorem ctor7_generic_refl (a : OrdinalRange64) : ctor7_genericBool a a = true := by
  unfold ctor7_genericBool
  by_cases he : rangeIsEmpty a = true
  · simp only [he, ↓reduceIte]
  · simp only [he, ↓reduceIte]
    by_cases h : (rangeFirst a).val = (rangeLast a).val
    · simp only [h, decide_true, ↓reduceIte, Bool.true_and, Bool.false_eq_true]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true, Bool.true_and]

theorem ctor7_axis_refl (a : OrdinalRange64) : ctor7_axisBool a a = true := by
  cases a with
  | oneTo r => simp only [ctor7_axisBool, decide_true]
  | unit r => simp only [ctor7_axisBool, ctor7_unitBool, decide_true, Bool.true_and, Bool.or_true]
  | stepped r => exact ctor7_generic_refl _

theorem ctor7_rangeEqual_eq (a b : OrdinalRange64) :
    rangeEqual64 a b = .ok (ctor7_axisBool a b) := by
  cases a <;> cases b <;>
    simp only [rangeEqual64, JuliaLean.base.range.eq_OneTo_OneTo,
      JuliaLean.base.range.eq_AbstractUnitRange_AbstractUnitRange,
      JuliaLean.base.range.eq_T_T_AbstractRange,
      JuliaLean.base.range.eq_OrdinalRange_OrdinalRange,
      JuliaLean.base.range._has_length_one_OrdinalRange,
      JuliaLean.base.range.JFirst.first, JuliaLean.base.range.JLast.last,
      JuliaLean.base.range.JStep.step, JuliaLean.base.range.JIsempty.isempty,
      JuliaLean.base.range.JEq.eq, JuliaLean.base.range.JHasLengthOne.hasLengthOne,
      Bind.bind, Except.bind, Pure.pure, Except.pure,
      ctor7_axisBool, ctor7_unitBool, ctor7_genericBool, scalar7_eqSame]
  all_goals try rfl
  all_goals split <;> try rfl
  all_goals split <;> rfl

def ctor7_regionBool (a b : Region64) : Bool :=
  (a.zip b).all (fun pair => ctor7_axisBool pair.1 pair.2)

theorem ctor7_mapM_pairs (pairs : List (OrdinalRange64 × OrdinalRange64)) :
    pairs.mapM (fun pair => rangeEqual64 pair.1 pair.2) =
      .ok (pairs.map (fun pair => ctor7_axisBool pair.1 pair.2)) := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
    simp only [List.mapM_cons, List.map_cons]
    rw [ctor7_rangeEqual_eq, ih]
    rfl

theorem ctor7_regionEqual_eq (a b : Region64) :
    regionEqual a b = .ok (ctor7_regionBool a b) := by
  unfold regionEqual
  rw [ctor7_mapM_pairs]
  change (Except.ok (((a.zip b).map (fun pair => ctor7_axisBool pair.1 pair.2)).all id) : RegionResult Bool) = _
  simp only [List.all_map, Function.comp_def, id_eq, ctor7_regionBool]

theorem ctor7_region_values_nil : SameRegionAxisValues [] [] := by
  refine ⟨rfl, ?_⟩
  intro k a b ha hb
  simp only [List.getElem?_nil] at ha
  cases ha

theorem ctor7_region_values_cons (a b : OrdinalRange64) (as bs : Region64) :
    SameRegionAxisValues (a :: as) (b :: bs) ↔
      SameAxisValues a b ∧ SameRegionAxisValues as bs := by
  constructor
  · intro h
    refine ⟨h.2 0 a b rfl rfl, ⟨Nat.succ.inj h.1, ?_⟩⟩
    intro k x y hx hy
    exact h.2 (k + 1) x y hx hy
  · intro h
    refine ⟨congrArg Nat.succ h.2.1, ?_⟩
    intro k x y hx hy
    cases k with
    | zero =>
      change some a = some x at hx
      change some b = some y at hy
      cases Option.some.inj hx
      cases Option.some.inj hy
      exact h.1
    | succ k => exact h.2.2 k x y hx hy

theorem ctor7_regionBool_refl (a : Region64) : ctor7_regionBool a a = true := by
  induction a with
  | nil => rfl
  | cons a as ih =>
    change (ctor7_axisBool a a && ctor7_regionBool as as) = true
    rw [ctor7_axis_refl, ih]
    rfl

theorem ctor7_regionBool_symm (a b : Region64)
    (ha : ∀ axis ∈ a, RangeConstructible axis)
    (hb : ∀ axis ∈ b, RangeConstructible axis) (hlen : a.length = b.length) :
    ctor7_regionBool a b = ctor7_regionBool b a := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons b bs => simp only [List.length_nil, List.length_cons] at hlen; omega
  | cons a as ih =>
    cases b with
    | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
    | cons b bs =>
      change (ctor7_axisBool a b && ctor7_regionBool as bs) =
        (ctor7_axisBool b a && ctor7_regionBool bs as)
      rw [ctor7_axis_symm (ha a List.mem_cons_self) (hb b List.mem_cons_self)]
      rw [ih bs (fun x hx => ha x (List.mem_cons_of_mem a hx))
        (fun x hx => hb x (List.mem_cons_of_mem b hx)) (Nat.succ.inj hlen)]

theorem ctor7_regionBool_sound (a b : Region64)
    (ha : ∀ axis ∈ a, RangeConstructible axis)
    (hb : ∀ axis ∈ b, RangeConstructible axis) (hlen : a.length = b.length)
    (h : ctor7_regionBool a b = true) : SameRegionAxisValues a b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ctor7_region_values_nil
    | cons b bs => simp only [List.length_nil, List.length_cons] at hlen; omega
  | cons a as ih =>
    cases b with
    | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
    | cons b bs =>
      change (ctor7_axisBool a b && ctor7_regionBool as bs) = true at h
      have hh := Bool.and_eq_true_iff.mp h
      apply (ctor7_region_values_cons a b as bs).mpr
      exact ⟨ctor7_axis_sound (ha a List.mem_cons_self) (hb b List.mem_cons_self) hh.1,
        ih bs (fun x hx => ha x (List.mem_cons_of_mem a hx))
          (fun x hx => hb x (List.mem_cons_of_mem b hx)) (Nat.succ.inj hlen) hh.2⟩

theorem ctor7_regionBool_complete (a b : Region64)
    (ha : ∀ axis ∈ a, RangeConstructible axis)
    (hb : ∀ axis ∈ b, RangeConstructible axis)
    (hn : ∀ axis ∈ a, 0 < rangeCardinality axis)
    (h : SameRegionAxisValues a b) : ctor7_regionBool a b = true := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons b bs => have hl := h.1; simp only [List.length_nil, List.length_cons] at hl; omega
  | cons a as ih =>
    cases b with
    | nil => have hl := h.1; simp only [List.length_nil, List.length_cons] at hl; omega
    | cons b bs =>
      have hv := (ctor7_region_values_cons a b as bs).mp h
      change (ctor7_axisBool a b && ctor7_regionBool as bs) = true
      apply Bool.and_eq_true_iff.mpr
      exact ⟨ctor7_axis_complete (ha a List.mem_cons_self) (hb b List.mem_cons_self)
        (hn a List.mem_cons_self) hv.1,
        ih bs (fun x hx => ha x (List.mem_cons_of_mem a hx))
          (fun x hx => hb x (List.mem_cons_of_mem b hx))
          (fun x hx => hn x (List.mem_cons_of_mem a hx)) hv.2⟩

theorem Models1G5RegionEqualityGeometry_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group5.ConversionContracts.RegionEqualityGeometry := by
  constructor
  · intro a ha
    rw [ctor7_regionEqual_eq, ctor7_regionBool_refl]
  · intro a b ha hb hlen
    refine ⟨ctor7_regionBool a b, ctor7_regionEqual_eq a b, ?_, ?_, ?_⟩
    · rw [ctor7_regionEqual_eq, ← ctor7_regionBool_symm a b ha.2 hb.2 hlen]
    · exact ctor7_regionBool_sound a b ha.2 hb.2 hlen
    · intro hna hnb
      exact ⟨ctor7_regionBool_sound a b ha.2 hb.2 hlen,
        ctor7_regionBool_complete a b ha.2 hb.2 hna⟩

end Models1Group5.Topic9


namespace Models1Group5.Topic9
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5

def ctor7_machineCount (axis : OrdinalRange64) : I64 :=
  match rangeLength axis with
  | .ok count => count
  | .error _ => int 0

def ctor7_machineAxes (array : Region64) : Region64 :=
  array.map (fun axis => .oneTo ⟨ctor7_machineCount axis⟩)

def ctor7_CountSpec : Prop :=
  ∀ axis : OrdinalRange64, RangeConstructible axis →
    ∃ count : I64, rangeLength axis = .ok count ∧ MachineAxisCount axis count

theorem ctor7_count_correct (hcount : ctor7_CountSpec) (axis : OrdinalRange64)
    (ha : RangeConstructible axis) :
    rangeLength axis = .ok (ctor7_machineCount axis) ∧ MachineAxisCount axis (ctor7_machineCount axis) := by
  obtain ⟨count, hrun, hspec⟩ := hcount axis ha
  have hc : ctor7_machineCount axis = count := by simp only [ctor7_machineCount, hrun]
  rw [hc]
  exact ⟨hrun, hspec⟩

theorem ctor7_mapM_ok {α β ε : Type} (f : α → Except ε β) (g : α → β)
    (xs : List α) (h : ∀ x ∈ xs, f x = .ok (g x)) : xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy)), List.map_cons]
    rfl

theorem ctor7_axes_run (hcount : ctor7_CountSpec) (array : Region64)
    (ha : ∀ axis ∈ array, RangeConstructible axis) :
    regionAxes array = .ok (ctor7_machineAxes array) := by
  apply ctor7_mapM_ok
  intro axis haxis
  unfold regionRangeAxis
  rw [(ctor7_count_correct hcount axis (ha axis haxis)).1]
  rfl

theorem ctor7_axes_domain (array : Region64) (ha : RegionDomain array) :
    RegionDomain (ctor7_machineAxes array) := by
  constructor
  · simpa only [TupleFits, ctor7_machineAxes, List.length_map] using ha.1
  · intro axis haxis
    obtain ⟨original, _, rfl⟩ := List.mem_map.mp haxis
    trivial

theorem ctor7_axes_geometry (hcount : ctor7_CountSpec) (array : Region64)
    (ha : ∀ axis ∈ array, RangeConstructible axis) :
    ArrayAxisGeometry array (ctor7_machineAxes array) := by
  refine ⟨by simp only [ctor7_machineAxes, List.length_map], ?_⟩
  intro k axis hk
  refine ⟨ctor7_machineCount axis, ?_, ?_⟩
  · simp only [ctor7_machineAxes, List.getElem?_map, hk, Option.map_some]
  · exact (ctor7_count_correct hcount axis (ha axis (List.mem_of_getElem? hk))).2

theorem ctor7_array_indices_from_counts (hcount : ctor7_CountSpec) :
    RegionArrayIndicesCorrect := by
  intro array ha
  have haxes := ctor7_axes_run hcount array ha.2
  have hd := ctor7_axes_domain array ha
  have hg := ctor7_axes_geometry hcount array ha.2
  constructor
  · unfold regionFromArray
    rw [haxes]
    simpa only [regionFromRanges, List.map_id, Bind.bind, Except.bind] using And.intro hd hg
  · unfold eachindexRegion
    rw [haxes]
    simpa only [regionFromRanges, List.map_id, Bind.bind, Except.bind] using And.intro hd hg


def ctor7_counts (array : Region64) : CI := array.map ctor7_machineCount

theorem ctor7_shape_cons (a b : OrdinalRange64) (as bs : Region64) :
    MatchingArrayShapes (a :: as) (b :: bs) ↔
      (∃ count, MachineAxisCount a count ∧ MachineAxisCount b count) ∧
      MatchingArrayShapes as bs := by
  constructor
  · intro h
    refine ⟨h.2 0 a b rfl rfl, ⟨Nat.succ.inj h.1, ?_⟩⟩
    intro k x y hx hy
    exact h.2 (k + 1) x y hx hy
  · intro h
    refine ⟨congrArg Nat.succ h.2.1, ?_⟩
    intro k x y hx hy
    cases k with
    | zero =>
      change some a = some x at hx
      change some b = some y at hy
      cases Option.some.inj hx
      cases Option.some.inj hy
      exact h.1
    | succ k => exact h.2.2 k x y hx hy

theorem ctor7_matching_counts (hcount : ctor7_CountSpec) (a b : Region64)
    (ha : ∀ axis ∈ a, RangeConstructible axis)
    (hb : ∀ axis ∈ b, RangeConstructible axis) :
    MatchingArrayShapes a b ↔ ctor7_counts a = ctor7_counts b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil =>
      constructor
      · intro h; rfl
      · intro h
        refine ⟨rfl, ?_⟩
        intro k x y hx hy
        simp only [List.getElem?_nil] at hx
        cases hx
    | cons b bs =>
      constructor
      · intro h
        have hl := h.1
        simp only [List.length_nil, List.length_cons] at hl
        omega
      · intro h
        cases h
  | cons a as ih =>
    cases b with
    | nil =>
      constructor
      · intro h
        have hl := h.1
        simp only [List.length_nil, List.length_cons] at hl
        omega
      · intro h
        cases h
    | cons b bs =>
      rw [ctor7_shape_cons]
      change ((∃ count, MachineAxisCount a count ∧ MachineAxisCount b count) ∧
          MatchingArrayShapes as bs) ↔
        ctor7_machineCount a :: ctor7_counts as = ctor7_machineCount b :: ctor7_counts bs
      have has := fun x hx => ha x (List.mem_cons_of_mem a hx)
      have hbs := fun x hx => hb x (List.mem_cons_of_mem b hx)
      have hca := (ctor7_count_correct hcount a (ha a List.mem_cons_self)).2
      have hcb := (ctor7_count_correct hcount b (hb b List.mem_cons_self)).2
      constructor
      · intro h
        obtain ⟨count, hleft, hright⟩ := h.1
        have hma := scalar7_count_unique (axis := a) hca hleft
        have hmb := scalar7_count_unique (axis := b) hcb hright
        have ht := (ih bs has hbs).mp h.2
        rw [hma, hmb, ht]
      · intro h
        have he := List.cons.inj h
        refine ⟨⟨ctor7_machineCount a, hca, ?_⟩, (ih bs has hbs).mpr he.2⟩
        rw [he.1]
        exact hcb


def ctor7_EqualSpec : Prop :=
  ∀ x y : I64, JuliaLean.base.int.eqSame x y = decide (x.val = y.val)

theorem ctor7_oneToRangeEq (heq : ctor7_EqualSpec) (x y : I64) :
    rangeEqual64 (.oneTo ⟨x⟩) (.oneTo ⟨y⟩) = .ok (decide (x = y)) := by
  change (Except.ok (JuliaLean.base.int.eqSame x y) : RegionResult Bool) = _
  rw [heq]
  simp only [Subtype.ext_iff]

theorem ctor7_regionEqual_cons (a b : OrdinalRange64) (as bs : Region64) :
    regionEqual (a :: as) (b :: bs) =
      (do let equalHead ← rangeEqual64 a b
          let equalTail ← regionEqual as bs
          pure (equalHead && equalTail)) := by
  unfold regionEqual
  simp only [List.zip_cons_cons, List.mapM_cons]
  cases hh : rangeEqual64 a b <;>
    cases ht : (as.zip bs).mapM (fun (x, y) => rangeEqual64 x y) <;> rfl

theorem ctor7_onetoRegionEq (heq : ctor7_EqualSpec) (xs ys : CI)
    (hlen : xs.length = ys.length) :
    regionEqual (xs.map (fun x => .oneTo ⟨x⟩)) (ys.map (fun y => .oneTo ⟨y⟩)) =
      .ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp only [List.length_nil, List.length_cons] at hlen; omega
  | cons x xs ih =>
    cases ys with
    | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
    | cons y ys =>
      simp only [List.map_cons]
      rw [ctor7_regionEqual_cons, ctor7_oneToRangeEq heq, ih ys (Nat.succ.inj hlen)]
      change (Except.ok (decide (x = y) && decide (xs = ys)) : RegionResult Bool) = _
      simp only [List.cons.injEq, Bool.decide_and]

theorem ctor7_machineAxes_counts (array : Region64) :
    ctor7_machineAxes array = (ctor7_counts array).map (fun count => .oneTo ⟨count⟩) := by
  simp only [ctor7_machineAxes, ctor7_counts, List.map_map]
  rfl

theorem ctor7_compare_axes (heq : ctor7_EqualSpec) (array other : Region64) :
    (if (ctor7_machineAxes other).length != (ctor7_machineAxes array).length then
      (.ok false : RegionResult Bool)
     else regionEqual (ctor7_machineAxes other) (ctor7_machineAxes array)) =
      .ok (decide (ctor7_counts array = ctor7_counts other)) := by
  rw [ctor7_machineAxes_counts other, ctor7_machineAxes_counts array]
  simp only [List.length_map]
  by_cases hlen : (ctor7_counts other).length = (ctor7_counts array).length
  · rw [bne_eq_false_iff_eq.mpr hlen]
    simpa only [Bool.false_eq_true, ↓reduceIte, eq_comm] using
      ctor7_onetoRegionEq heq (ctor7_counts other) (ctor7_counts array) hlen
  · have hbne : ((ctor7_counts other).length != (ctor7_counts array).length) = true :=
      bne_iff_ne.mpr hlen
    have hne : ctor7_counts array ≠ ctor7_counts other := by
      intro h
      exact hlen (congrArg List.length h.symm)
    simp only [hbne, ↓reduceIte, hne, decide_false]

theorem ctor7_allM_map_ok {α β ε : Type} (xs : List α) (g : α → β)
    (f : β → Except ε Bool) (p : α → Bool)
    (h : ∀ x ∈ xs, f (g x) = .ok (p x)) :
    (xs.map g).allM f = .ok (xs.all p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.allM_cons, List.all_cons]
    rw [h x List.mem_cons_self]
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    cases hp : p x with
    | false => simp only [hp, Bool.false_and]; rfl
    | true => simp only [hp, Bool.true_and]; exact ht

theorem ctor7_arrays_eachindex_from_counts (hcount : ctor7_CountSpec)
    (heq : ctor7_EqualSpec) : RegionArraysEachindexCorrect := by
  intro array others ha _ hothers
  have haxes := ctor7_axes_run hcount array ha.2
  have hmore : others.mapM regionAxes = .ok (others.map ctor7_machineAxes) := by
    apply ctor7_mapM_ok
    intro other ho
    exact ctor7_axes_run hcount other (hothers other ho).2
  have hall :
      (others.map ctor7_machineAxes).allM (fun (axsB : Region64) =>
        if axsB.length != (ctor7_machineAxes array).length then (.ok false : RegionResult Bool)
        else regionEqual axsB (ctor7_machineAxes array)) =
      .ok (others.all (fun other => decide (ctor7_counts array = ctor7_counts other))) := by
    apply ctor7_allM_map_ok
    intro other ho
    exact ctor7_compare_axes heq array other
  have hmatching :
      others.all (fun other => decide (ctor7_counts array = ctor7_counts other)) = true ↔
        ∀ other ∈ others, MatchingArrayShapes array other := by
    rw [List.all_eq_true]
    constructor
    · intro h other ho
      exact (ctor7_matching_counts hcount array other ha.2 (hothers other ho).2).mpr
        (of_decide_eq_true (h other ho))
    · intro h other ho
      exact decide_eq_true
        ((ctor7_matching_counts hcount array other ha.2 (hothers other ho).2).mp (h other ho))
  unfold eachindexRegions
  rw [haxes, hmore]
  change (match (do
    let equal ← (others.map ctor7_machineAxes).allM (fun (axsB : Region64) =>
      if axsB.length != (ctor7_machineAxes array).length then (.ok false : RegionResult Bool)
      else regionEqual axsB (ctor7_machineAxes array))
    if !equal then throw (JuliaLean.base.range.Exc.dimensionMismatch "all inputs to eachindex must have the same axes")
    regionFromRanges (ctor7_machineAxes array) : RegionResult Region64) with
    | .ok axes => (∀ other ∈ others, MatchingArrayShapes array other) ∧
        RegionDomain axes ∧ ArrayAxisGeometry array axes
    | .error (.dimensionMismatch _) => ¬ (∀ other ∈ others, MatchingArrayShapes array other)
    | .error _ => False)
  rw [hall]
  cases hsame : others.all (fun other => decide (ctor7_counts array = ctor7_counts other)) with
  | false =>
    change ¬ (∀ other ∈ others, MatchingArrayShapes array other)
    intro h
    have ht := hmatching.mpr h
    rw [hsame] at ht
    cases ht
  | true =>
    simp only [regionFromRanges, List.map_id]
    exact ⟨hmatching.mp hsame, ctor7_axes_domain array ha, ctor7_axes_geometry hcount array ha.2⟩

end Models1Group5.Topic9

namespace Models1Group5.Topic9

theorem Models1G5RegionArrayIndices_proven : JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionArrayIndicesCorrect :=
  ctor7_array_indices_from_counts scalar7_range_count

theorem Models1G5RegionArraysEachindex_proven : JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionArraysEachindexCorrect :=
  ctor7_arrays_eachindex_from_counts scalar7_range_count scalar7_eqSame

end Models1Group5.Topic9


set_option maxRecDepth 4096

namespace Models1Group5.Topic9
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.base.multidimensional.Models1Group5.RegionSetDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5
open JuliaLean.Proofs.base.multidimensional.Models1Group5.SetContracts
open JuliaLean.base.operators

theorem product7_fold_mul_val (dims : CI) (acc : I64) :
    (dims.foldl JuliaLean.base.int.mul acc).val =
      wrapInt .i64 (acc.val * (dims.map (fun x => x.val)).prod) := by
  induction dims generalizing acc with
  | nil =>
    simp only [List.foldl_nil, List.map_nil, List.prod_nil, Int.mul_one]
    exact (wrapInt_of_inRange .i64 acc.val acc.property).symm
  | cons d ds ih =>
    rw [List.foldl_cons, ih, mul_int_val, (wrapInt_mul_left .i64)]
    simp only [List.map_cons, List.prod_cons, Int.mul_assoc]

theorem product7_sigma_fold (dims : CI) (acc : I64) :
    ((dims.map (fun d => (⟨(), d⟩ : Sigma (fun _ : Unit => I64)))).foldl
      (fun (x y : Sigma (fun _ : Unit => I64)) => ⟨(), JuliaLean.base.int.mul x.2 y.2⟩)
      ⟨(), acc⟩) = ⟨(), dims.foldl JuliaLean.base.int.mul acc⟩ := by
  induction dims generalizing acc with
  | nil => rfl
  | cons d ds ih =>
    simpa only [List.map_cons, List.foldl_cons] using ih (JuliaLean.base.int.mul acc d)

theorem product7_nonempty_val (first : I64) (rest : CI) :
    (multiplyNonemptyTuple64 first rest).val =
      wrapInt .i64 (first.val * (rest.map (fun x => x.val)).prod) := by
  cases rest with
  | nil =>
    change first.val = wrapInt .i64 (first.val * 1)
    rw [Int.mul_one, wrapInt_of_inRange .i64 first.val first.property]
  | cons second rest =>
    cases rest with
    | nil =>
      change (JuliaLean.base.int.mul first second).val =
        wrapInt .i64 (first.val * (second.val * 1))
      rw [mul_int_val, Int.mul_one]
    | cons third tail =>
      simp only [multiplyNonemptyTuple64, naryOperator, JuliaLean.Proofs.base.operators.afoldlMany_eq_foldl,
        product7_sigma_fold, product7_fold_mul_val, mul_int_val,
        (wrapInt_mul_left .i64), List.map_cons, List.prod_cons, Int.mul_assoc]

theorem product7_tuple_val (dims : CI) :
    (tupleProduct64 dims).val = wrapInt .i64 (dims.map (fun x => x.val)).prod := by
  cases dims with
  | nil => rfl
  | cons first rest => exact product7_nonempty_val first rest

theorem product7_mod_eq_of_sub {a b : Int}
    (h : (a - b) % ((2 : Int)^64) = 0) :
    a % ((2 : Int)^64) = b % ((2 : Int)^64) := by
  change (a - b) % 18446744073709551616 = 0 at h
  change a % 18446744073709551616 = b % 18446744073709551616
  omega

theorem product7_sub_mod_of_eq {a b : Int}
    (h : a % ((2 : Int)^64) = b % ((2 : Int)^64)) :
    (a - b) % ((2 : Int)^64) = 0 := by
  change a % 18446744073709551616 = b % 18446744073709551616 at h
  change (a - b) % 18446744073709551616 = 0
  omega

theorem product7_prod_congr {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x % ((2 : Int)^64) = g x % ((2 : Int)^64)) :
    (xs.map f).prod % ((2 : Int)^64) = (xs.map g).prod % ((2 : Int)^64) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    calc
      (f x * (xs.map f).prod) % ((2 : Int)^64) =
          ((f x % ((2 : Int)^64)) * ((xs.map f).prod % ((2 : Int)^64))) % ((2 : Int)^64) :=
        Int.mul_emod _ _ _
      _ = ((g x % ((2 : Int)^64)) * ((xs.map g).prod % ((2 : Int)^64))) % ((2 : Int)^64) := by
        rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
      _ = (g x * (xs.map g).prod) % ((2 : Int)^64) := (Int.mul_emod _ _ _).symm

def product7_inputAxis : OrdinalRange64 → Int
  | .oneTo raw => raw.stop.val
  | axis => rangeCardinality axis

theorem product7_count_mod (axis : OrdinalRange64) (ha : RangeConstructible axis) :
    (ctor7_machineCount axis).val % ((2 : Int)^64) = product7_inputAxis axis % ((2 : Int)^64) := by
  have hc := (ctor7_count_correct scalar7_range_count axis ha).2
  cases axis with
  | oneTo raw =>
    change ctor7_machineCount (.oneTo raw) = raw.stop at hc
    rw [hc]
    rfl
  | unit raw | stepped raw => exact product7_mod_eq_of_sub hc

theorem product7_counts_product (a : Region64) (ha : RegionDomain a) :
    ((ctor7_counts a).map (fun x => x.val)).prod % ((2 : Int)^64) =
      ArrayProductInput a % ((2 : Int)^64) := by
  simp only [ctor7_counts, List.map_map]
  apply product7_prod_congr
  intro axis haxis
  have h := product7_count_mod axis (ha.2 axis haxis)
  cases axis <;> exact h

theorem product7_regionSize (a : Region64) (ha : RegionDomain a) :
    regionSize a = .ok (ctor7_counts a) := by
  apply ctor7_mapM_ok
  intro axis haxis
  exact (ctor7_count_correct scalar7_range_count axis (ha.2 axis haxis)).1

theorem product7_regionLength (a : Region64) (ha : RegionDomain a) :
    regionLength64 a = .ok (tupleProduct64 (ctor7_counts a)) := by
  unfold regionLength64
  rw [product7_regionSize a ha]
  rfl

theorem Models1G5RegionArrayMachineProduct_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group5.SetContracts.RegionArrayMachineProduct := by
  intro a ha
  let len := tupleProduct64 (ctor7_counts a)
  have hlen : regionLength64 a = .ok len := product7_regionLength a ha
  have hmod : len.val % ((2 : Int)^64) = ArrayProductInput a % ((2 : Int)^64) := by
    rw [show len.val = wrapInt .i64 ((ctor7_counts a).map (fun x => x.val)).prod from product7_tuple_val _]
    rw [scalar7_wrap_mod]
    exact product7_counts_product a ha
  refine ⟨len, hlen, product7_sub_mod_of_eq hmod, len.val == 0, ?_, ?_⟩
  · unfold regionIsEmpty64 JuliaLean.base.abstractarray.isemptyArray
    rw [hlen]
    rfl
  · rw [beq_iff_eq]
    have hb := scalar7_i64_bounds len
    change len.val % 18446744073709551616 = ArrayProductInput a % 18446744073709551616 at hmod
    change len.val = 0 ↔ ArrayProductInput a % 18446744073709551616 = 0
    omega

theorem Models1G5RegionSubsetMachineZero_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group5.SetContracts.RegionSubsetMachineZero := by
  intro a b ha _ _ hzero
  obtain ⟨len, hlen, hmod, empty, hempty, hspec⟩ := Models1G5RegionArrayMachineProduct_proven a ha
  have he := hspec.mpr hzero
  rw [he] at hempty
  unfold regionSubset
  rw [hempty]
  rfl

end Models1Group5.Topic9

namespace Models1Group5.Topic9

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5

 theorem rev7_split_tuple {A : Type} (xs : List A) (n : I64) (hn : ¬ n.val < 0) :
    splitTupleChecked xs (.machine n) = .ok (xs.take n.val.toNat, xs.drop n.val.toNat) := by
  simp only [splitTupleChecked, referenceTuple, hn, if_false]
  have h := split1_and_rest_eq xs (List.replicate n.val.toNat true)
  simp only [List.length_replicate] at h
  change Except.ok (split1Dispatch xs (List.replicate n.val.toNat true),
    splitrestDispatch xs (List.replicate n.val.toNat true)) = _
  rw [h.1, h.2]

 theorem rev7_construct_i64 (xs : CI) :
    constructIntegers (xs.map (.integer .i64)) = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, constructIntegers, cartesianInner, List.mapM_cons,
      JuliaLean.base.tuple.convertIndex, Except.mapError] at ih ⊢
    rw [ih]
    rfl

 theorem Models1G5SplitIndex_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group5.SplitIndexCorrect := by
  intro index rank _
  cases rank with
  | other => rfl
  | machine n =>
    by_cases hn : n.val < 0
    · simp only [SplitOutcome, hn, if_pos, splitIndexChecked, splitTupleChecked,
        referenceTuple, Except.bind]
      exact ⟨_, rfl⟩
    · have hs := rev7_split_tuple index n hn
      simp only [SplitOutcome, hn, if_false, splitIndexChecked, cartesianToTuple, hs,
        Except.bind, rev7_construct_i64]
      exact ⟨List.take_append_drop _ _, List.length_take⟩

 theorem Models1G5SplitRegion_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group5.SplitRegionCorrect := by
  intro region rank _
  cases rank with
  | other => rfl
  | machine n =>
    by_cases hn : n.val < 0
    · simp only [SplitOutcome, hn, if_pos, splitRegionChecked, splitTupleChecked,
        referenceTuple, Except.bind]
      exact ⟨_, rfl⟩
    · have hs := rev7_split_tuple region n hn
      simp only [SplitOutcome, hn, if_false, splitRegionChecked, hs, Except.bind,
        List.map_id_fun, id_eq]
      exact ⟨List.take_append_drop _ _, List.length_take⟩

 theorem Models1G5PartitionReshapeMetadata_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group5.CollectionPartition.PartitionReshapedMetadataCorrect := by
  constructor
  · intro E P N _
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl⟩
    intro indexType h
    exact List.mem_singleton.mp h
  · intro E P MI N _
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl⟩
    intro indexType h
    exact List.mem_singleton.mp h


end Models1Group5.Topic9


set_option maxRecDepth 4096

namespace Models1Group5.Topic9

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5

 theorem mix7_zero_val (t : IntTy) : (JInt.lit t 0).val = 0 := by
  cases t <;> decide

 theorem mix7_integerDimension_value (size : JuliaLean.base.tuple.Index) :
    (integerDimension size).stop.value = max 0 size.value := by
  cases size with
  | bool b => cases b <;> decide
  | integer t n =>
    change (if n.val < 0 then JInt.lit t 0 else n).val = max 0 n.val
    split
    · rw [mix7_zero_val]
      omega
    · omega
  | big n =>
    change (if n < 0 then 0 else n) = max 0 n
    split <;> omega


 theorem mix7_oneTo_nonneg (stop : I64) (h : 0 ≤ stop.val) :
    rangeOneTo stop = .ok (.oneTo ⟨stop⟩) := by
  change Except.ok (OrdinalRange64.oneTo ⟨if JuliaLean.base.int.ltSame (int 0) stop then stop else int 0⟩) = _
  rw [scalar7_ltSame]
  change Except.ok (OrdinalRange64.oneTo ⟨if decide (0 < stop.val) then stop else int 0⟩) = _
  by_cases hp : 0 < stop.val
  · simp only [hp, decide_true, ite_true]
  · have hz : stop = int 0 := by
      apply Subtype.ext
      change stop.val = 0
      omega
    subst stop
    decide

 theorem mix7_oneTo_first (stop : I64) :
    rangeFirst (.oneTo ⟨stop⟩) = int 1 := by rfl

 theorem mix7_oneTo_step (stop : I64) :
    rangeStep (.oneTo ⟨stop⟩) = int 1 := by rfl

 theorem mix7_oneTo_cardinality (stop : I64) (h : 0 ≤ stop.val) :
    rangeCardinality (.oneTo ⟨stop⟩) = stop.val.toNat := by
  unfold rangeCardinality
  simp only [rangeIsEmpty, scalar7_ltSame, mix7_oneTo_first, mix7_oneTo_step,
    rangeLast, int_one, decide_eq_true_eq, Int.ediv_one]
  split <;> omega

 theorem mix7_size_outcome (size : JuliaLean.base.tuple.Index) :
    match convertPreparedDimension (.size (integerDimension size)) with
    | .ok result =>
        max 0 size.value ≤ IntTy.max .i64 ∧ RangeConstructible result ∧
          MixedDimensionGeometry (.size size) result
    | .error (.jl (.inexactError _)) => ¬max 0 size.value ≤ IntTy.max .i64
    | .error _ => False := by
  simp only [convertPreparedDimension, dimensionToIntRange]
  rw [mix7_integerDimension_value]
  have hnonneg : 0 ≤ max 0 size.value := Int.le_max_left _ _
  have hmin : IntTy.min .i64 ≤ max 0 size.value := by
    change -9223372036854775808 ≤ max 0 size.value
    omega
  by_cases hfit : max 0 size.value ≤ IntTy.max .i64
  · have hbound : IntTy.min .i64 ≤ max 0 size.value ∧
        max 0 size.value ≤ IntTy.max .i64 := ⟨hmin, hfit⟩
    have hc : JInt.convert "Int64" .i64 (max 0 size.value) =
        .ok ⟨max 0 size.value, hbound⟩ := by
      unfold JInt.convert
      rw [dif_pos hbound]
    rw [hc]
    change (match rangeOneTo ⟨max 0 size.value, hbound⟩ with
      | .ok result => max 0 size.value ≤ IntTy.max .i64 ∧ RangeConstructible result ∧
          MixedDimensionGeometry (.size size) result
      | .error (.jl (.inexactError _)) => ¬max 0 size.value ≤ IntTy.max .i64
      | .error _ => False)
    rw [mix7_oneTo_nonneg _ hnonneg]
    refine ⟨hfit, True.intro, ⟨⟨⟨max 0 size.value, hbound⟩, rfl, rfl⟩, ?_⟩⟩
    exact mix7_oneTo_cardinality _ hnonneg
  · have hn : ¬ (IntTy.min .i64 ≤ max 0 size.value ∧
        max 0 size.value ≤ IntTy.max .i64) := by
      intro hb
      exact hfit hb.2
    have hc : JInt.convert "Int64" .i64 (max 0 size.value) =
        .error (.inexactError "Int64") := by
      unfold JInt.convert
      rw [dif_neg hn]
    rw [hc]
    exact hfit


 theorem mix7_unitStop_normalized (r : JuliaLean.base.range.UnitRange I64)
    (hr : r.start.val ≤ r.stop.val ∨ r.stop.val = r.start.val - 1) :
    unitStop r.start r.stop = .ok r.stop := by
  change (if JuliaLean.base.int.leSame r.start r.stop then Except.ok r.stop
    else Except.ok (JuliaLean.base.int.sub_int r.start (int 1))) = _
  rw [scalar7_leSame]
  simp only [decide_eq_true_eq]
  by_cases h : r.start.val ≤ r.stop.val
  · rw [if_pos h]
  · rw [if_neg h]
    congr 1
    apply Subtype.ext
    change (JuliaLean.base.int.sub r.start (int 1)).val = r.stop.val
    rw [sub_int_val]
    change wrapInt .i64 (r.start.val - 1) = r.stop.val
    have heq : r.start.val - 1 = r.stop.val := by
      rcases hr with hr | hr <;> omega
    rw [heq]
    exact wrapInt_of_inRange .i64 r.stop.val r.stop.property

 theorem mix7_rangeUnit_run (start stop last : I64)
    (h : unitStop start stop = .ok last) :
    rangeUnit start stop = .ok (.unit ⟨start, last⟩) := by
  have hm : makeUnit start stop = .ok ⟨start, last⟩ := by
    change (do let last ← unitStop start stop
               pure (JuliaLean.base.range.UnitRange.mk start last)) = _
    rw [h]
    rfl
  unfold rangeUnit
  rw [hm]
  rfl

 theorem mix7_rangeUnit_normalized (r : JuliaLean.base.range.UnitRange I64)
    (hr : r.start.val ≤ r.stop.val ∨ r.stop.val = r.start.val - 1) :
    rangeUnit r.start r.stop = .ok (.unit r) := by
  exact mix7_rangeUnit_run r.start r.stop r.stop (mix7_unitStop_normalized r hr)

 theorem mix7_rangeUnit_oneTo (stop : I64) :
    rangeUnit (int 1) stop =
      .ok (.unit ⟨int 1, if 1 ≤ stop.val then stop else int 0⟩) := by
  by_cases h : 1 ≤ stop.val
  · rw [if_pos h]
    exact mix7_rangeUnit_normalized ⟨int 1, stop⟩ (Or.inl h)
  · rw [if_neg h]
    have hu : unitStop (int 1) stop = .ok (int 0) := by
      change (if JuliaLean.base.int.leSame (int 1) stop then Except.ok stop
        else Except.ok (JuliaLean.base.int.sub_int (int 1) (int 1))) = _
      rw [scalar7_leSame]
      change (if decide (1 ≤ stop.val) then Except.ok stop
        else Except.ok (JuliaLean.base.int.sub_int (int 1) (int 1))) = _
      simp only [h, decide_false, ite_false]
      rfl
    exact mix7_rangeUnit_run (int 1) stop (int 0) hu

 theorem mix7_oneTo_unit_geometry (stop : I64) :
    let output : OrdinalRange64 := .unit ⟨int 1, if 1 ≤ stop.val then stop else int 0⟩
    RangeConstructible output ∧
      MixedDimensionGeometry (.ordinal (.oneTo ⟨stop⟩)) output := by
  dsimp only
  by_cases h : 1 ≤ stop.val
  · rw [if_pos h]
    refine ⟨Or.inl h, ?_, True.intro⟩
    intro position
    rfl
  · rw [if_neg h]
    refine ⟨Or.inr (by decide), ?_, True.intro⟩
    have he : rangeIsEmpty (.oneTo ⟨stop⟩) = true := by
      change JuliaLean.base.int.ltSame stop (int 1) = true
      rw [scalar7_ltSame]
      change decide (stop.val < 1) = true
      apply decide_eq_true
      omega
    have hi : rangeCardinality (.oneTo ⟨stop⟩) = 0 := by
      simp only [rangeCardinality, he, ite_true]
    have ho : rangeCardinality (.unit ⟨int 1, int 0⟩) = 0 := by decide
    intro position
    simp only [ConversionContracts.AxisValueAt, hi, ho, Nat.not_lt_zero, ite_false]

end Models1Group5.Topic9

namespace Models1Group5.Topic9

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5

def mix7_valid : DimensionArg64 → Prop
  | .size _ => True
  | .ordinal axis => RangeConstructible axis

def mix7_fits : DimensionArg64 → Prop
  | .size size => max 0 size.value ≤ IntTy.max .i64
  | .ordinal _ => True

def mix7_rebuilt : OrdinalRange64 → OrdinalRange64
  | .oneTo r => .unit ⟨int 1, if 1 ≤ r.stop.val then r.stop else int 0⟩
  | .unit r => .unit r
  | .stepped r => .stepped r

def mix7_prepared : DimensionArg64 → PreparedDimension
  | .size size => .size (integerDimension size)
  | .ordinal axis => .ordinal (mix7_rebuilt axis)

def mix7_error (fits : Prop) : JuliaLean.base.range.Exc → Prop
  | .jl (.inexactError _) => ¬ fits
  | _ => False

def mix7_fieldOutcome (arg : DimensionArg64) : RegionResult OrdinalRange64 → Prop
  | .ok output => mix7_fits arg ∧ RangeConstructible output ∧ MixedDimensionGeometry arg output
  | .error error => mix7_error (mix7_fits arg) error

 theorem mix7_field_outcome (arg : DimensionArg64) (hvalid : mix7_valid arg) :
    mix7_fieldOutcome arg (convertPreparedDimension (mix7_prepared arg)) := by
  cases arg with
  | size size =>
    have hs := mix7_size_outcome size
    change mix7_fieldOutcome (.size size)
      (convertPreparedDimension (.size (integerDimension size)))
    cases hc : convertPreparedDimension (.size (integerDimension size)) with
    | ok output =>
      rw [hc] at hs
      exact hs
    | error error =>
      rw [hc] at hs
      cases error with
      | jl e => cases e <;> exact hs
      | errorException _ => exact hs
      | dimensionMismatch _ => exact hs
      | inboundsViolation => exact hs
      | showError _ => exact hs
  | ordinal axis =>
    cases axis with
    | oneTo r => exact ⟨True.intro, mix7_oneTo_unit_geometry r.stop⟩
    | unit r => exact ⟨True.intro, hvalid, fun _ => rfl, True.intro⟩
    | stepped r => exact ⟨True.intro, hvalid, fun _ => rfl, True.intro⟩

 theorem mix7_error_imp {p q : Prop} (h : q → p) (error : JuliaLean.base.range.Exc) :
    mix7_error p error → mix7_error q error := by
  cases error <;> try { exact id }
  rename_i e
  cases e <;> try { exact id }
  intro hp hq
  exact hp (h hq)

def mix7_listOutcome (args : List DimensionArg64) : RegionResult Region64 → Prop
  | .ok output =>
    MixedDimensionsFit args ∧
      (∀ axis ∈ output, RangeConstructible axis) ∧ output.length = args.length ∧
      ∀ (k : Nat) (arg : DimensionArg64), args[k]? = some arg →
        ∃ axis : OrdinalRange64, output[k]? = some axis ∧ MixedDimensionGeometry arg axis
  | .error error => mix7_error (MixedDimensionsFit args) error

 theorem mix7_list_outcome (args : List DimensionArg64)
    (hvalid : ∀ arg ∈ args, mix7_valid arg) :
    mix7_listOutcome args
      (args.mapM (fun arg => convertPreparedDimension (mix7_prepared arg))) := by
  induction args with
  | nil =>
    refine ⟨?_, ?_, rfl, ?_⟩
    · intro arg h
      cases h
    · intro axis h
      cases h
    · intro k arg h
      cases k <;> cases h
  | cons arg args ih =>
    have hv : mix7_valid arg := hvalid arg List.mem_cons_self
    have hvs : ∀ a ∈ args, mix7_valid a := fun a h =>
      hvalid a (List.mem_cons_of_mem _ h)
    have hh := mix7_field_outcome arg hv
    have hs := ih hvs
    cases hf : convertPreparedDimension (mix7_prepared arg) with
    | error error =>
      rw [hf] at hh
      rw [List.mapM_cons, hf]
      change mix7_error (MixedDimensionsFit (arg :: args)) error
      exact mix7_error_imp (fun (h : MixedDimensionsFit (arg :: args)) =>
        h arg List.mem_cons_self) error hh
    | ok axis =>
      rw [hf] at hh
      obtain ⟨hfit, haxis, hgeometry⟩ := hh
      rw [List.mapM_cons, hf]
      cases ht : args.mapM (fun a => convertPreparedDimension (mix7_prepared a)) with
      | error error =>
        rw [ht] at hs
        change mix7_error (MixedDimensionsFit (arg :: args)) error
        exact mix7_error_imp
          (fun (h : MixedDimensionsFit (arg :: args)) a ha =>
            h a (List.mem_cons_of_mem _ ha)) error hs
      | ok output =>
        rw [ht] at hs
        obtain ⟨hfits, haxes, hlength, hpositions⟩ := hs
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with ha | ha
          · subst a
            exact hfit
          · exact hfits a ha
        · intro a ha
          rcases List.mem_cons.mp ha with ha | ha
          · subst a
            exact haxis
          · exact haxes a ha
        · exact congrArg Nat.succ hlength
        · intro k a ha
          cases k with
          | zero =>
            have heq : arg = a := Option.some.inj ha
            subst a
            exact ⟨axis, rfl, hgeometry⟩
          | succ k =>
            exact hpositions k a ha

 theorem mix7_prepare_one
    (hstep : ∀ r : JuliaLean.base.range.StepRange I64 I64,
      RangeConstructible (.stepped r) → rangeStepped r.start r.step r.stop = .ok (.stepped r))
    (arg : DimensionArg64) (hvalid : mix7_valid arg) :
    convertDimension arg = .ok (mix7_prepared arg) := by
  cases arg with
  | size size => rfl
  | ordinal axis =>
    cases axis with
    | oneTo r =>
      simp only [convertDimension, mix7_prepared, mix7_rebuilt, mix7_rangeUnit_oneTo] <;> rfl
    | unit r =>
      simp only [convertDimension, mix7_prepared, mix7_rebuilt,
        mix7_rangeUnit_normalized r hvalid] <;> rfl
    | stepped r =>
      simp only [convertDimension, mix7_prepared, mix7_rebuilt, hstep r hvalid] <;> rfl

 theorem mix7_prepare_all
    (hstep : ∀ r : JuliaLean.base.range.StepRange I64 I64,
      RangeConstructible (.stepped r) → rangeStepped r.start r.step r.stop = .ok (.stepped r))
    (args : List DimensionArg64) (hvalid : ∀ arg ∈ args, mix7_valid arg) :
    args.mapM convertDimension = .ok (args.map mix7_prepared) := by
  induction args with
  | nil => rfl
  | cons arg args ih =>
    have hh := mix7_prepare_one hstep arg (hvalid arg List.mem_cons_self)
    have ht := ih (fun a h => hvalid a (List.mem_cons_of_mem _ h))
    rw [List.mapM_cons, hh, ht]
    rfl

 theorem mix7_correct_of_step_normalization
    (hstep : ∀ r : JuliaLean.base.range.StepRange I64 I64,
      RangeConstructible (.stepped r) → rangeStepped r.start r.step r.stop = .ok (.stepped r)) :
    JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionMixedConstructorCorrect := by
  intro args hdomain
  have hvalid : ∀ arg ∈ args, mix7_valid arg := hdomain.2
  have hrun : regionMixed args =
      args.mapM (fun arg => convertPreparedDimension (mix7_prepared arg)) := by
    unfold regionMixed
    rw [mix7_prepare_all hstep args hvalid]
    change (args.map mix7_prepared).mapM convertPreparedDimension = _
    exact List.mapM_map
  rw [hrun]
  have hout := mix7_list_outcome args hvalid
  cases he : args.mapM (fun arg => convertPreparedDimension (mix7_prepared arg)) with
  | error error =>
    rw [he] at hout
    cases error with
    | jl e => cases e <;> exact hout
    | errorException _ => exact hout
    | dimensionMismatch _ => exact hout
    | inboundsViolation => exact hout
    | showError _ => exact hout
  | ok output =>
    rw [he] at hout
    obtain ⟨hfit, haxes, hlength, hpositions⟩ := hout
    refine ⟨hfit, ⟨?_, haxes⟩, hlength, hpositions⟩
    unfold TupleFits
    rw [hlength]
    exact hdomain.1

end Models1Group5.Topic9


set_option maxRecDepth 4096

namespace Models1Group5.Topic9

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5

 theorem step7_srem_zero (x y : I64) (hy : y.val ≠ 0) (hd : y.val ∣ x.val) :
    JuliaLean.base.int.remSame x y = .ok (int 0) := by
  unfold JuliaLean.base.int.remSame JuliaLean.base.int.rem_BitSigned64
    JuliaLean.base.int.checked_srem_int JuliaLean.C.jlCheckedSremInt
    JuliaLean.C.integerDivide
  simp only [↓reduceIte, scalar7_from_signed, beq_iff_eq, hy, Bool.true_and,
    Bool.true_or, bind, Except.bind, pure, Except.pure, JuliaLean.base.int.divideResult]
  by_cases ho : (x.val == -((2 ^ (IntTy.i64.bits - 1) : Nat) : Int) && y.val == -1) = true
  · rw [if_pos ho]
    rfl
  · rw [if_neg ho, Int.tmod_eq_zero_of_dvd hd]
    rfl

 theorem step7_urem_zero (x y : U64) (hy : y.val ≠ 0) (hd : y.val ∣ x.val) :
    JuliaLean.base.int.remSame x y = .ok (JInt.lit .u64 0) := by
  unfold JuliaLean.base.int.remSame JuliaLean.base.int.rem_BitUnsigned64
    JuliaLean.base.int.checked_urem_int JuliaLean.C.jlCheckedUremInt
    JuliaLean.C.integerDivide
  simp only [Bool.false_eq_true, ↓reduceIte, scalar7_from_unsigned, beq_iff_eq, hy, Bool.false_and,
    Bool.false_or, Bool.true_or, bind, Except.bind, pure, Except.pure,
    JuliaLean.base.int.divideResult, Int.tmod_eq_zero_of_dvd hd]
  rfl

 theorem step7_unsignedRemSigned_zero (x : U64) (y : I64)
    (hy : y.val ≠ 0) (hd : y.val ∣ x.val) :
    unsignedRemSigned x y = .ok (JInt.lit .u64 0) := by
  let v : U64 := JuliaLean.base.int.unsigned (JuliaLean.base.int.abs y)
  have hv : v.val ≠ 0 := by
    change (JuliaLean.base.int.unsigned (JuliaLean.base.int.abs y)).val ≠ 0
    rw [scalar7_abs_unsigned_val]
    intro h
    have hn : y.val.natAbs = 0 := by omega
    exact hy (Int.natAbs_eq_zero.mp hn)
  have hdv : v.val ∣ x.val := by
    change (JuliaLean.base.int.unsigned (JuliaLean.base.int.abs y)).val ∣ x.val
    rw [scalar7_abs_unsigned_val]
    exact Int.natAbs_dvd.mpr hd
  unfold unsignedRemSigned JuliaLean.base.int.Generic.rem_Unsigned_BitSigned
  rw [step7_urem_zero x v hv hdv]
  rfl

 theorem step7_neg_ne_zero (x : I64) (hx : x.val ≠ 0) :
    (JuliaLean.base.int.neg_int x).val ≠ 0 := by
  rw [scalar7_neg_val]
  by_cases hm : x.val = -9223372036854775808
  · rw [hm]
    decide
  · have hb := scalar7_i64_bounds x
    have hr : IntTy.min .i64 ≤ -x.val ∧ -x.val ≤ IntTy.max .i64 := by
      change -9223372036854775808 ≤ -x.val ∧ -x.val ≤ 9223372036854775807
      omega
    rw [wrapInt_of_inRange .i64 _ hr]
    omega

 theorem step7_neg_dvd (x : I64) (d : Int) (hd : x.val ∣ d) :
    (JuliaLean.base.int.neg_int x).val ∣ d := by
  rw [scalar7_neg_val]
  by_cases hm : x.val = -9223372036854775808
  · rw [hm]
    change (-9223372036854775808 : Int) ∣ d
    rw [hm] at hd
    exact hd
  · have hb := scalar7_i64_bounds x
    have hr : IntTy.min .i64 ≤ -x.val ∧ -x.val ≤ IntTy.max .i64 := by
      change -9223372036854775808 ≤ -x.val ∧ -x.val ≤ 9223372036854775807
      omega
    rw [wrapInt_of_inRange .i64 _ hr]
    exact Int.neg_dvd.mpr hd

 theorem step7_unsigned_difference (a b : I64) (h : a.val ≤ b.val) :
    (JuliaLean.base.int.unsigned (JuliaLean.base.int.sub b a)).val = b.val - a.val := by
  rw [scalar7_unsigned_val, sub_int_val, scalar7_wrap_mod]
  have ha := scalar7_i64_bounds a
  have hb := scalar7_i64_bounds b
  apply Int.emod_eq_of_lt <;> omega

 theorem step7_add_zero (x : I64) : x + int 0 = x := by
  apply Subtype.ext
  change wrapInt .i64 (x.val + 0) = x.val
  rw [Int.add_zero]
  exact wrapInt_of_inRange .i64 _ x.property

 theorem step7_sub_zero (x : I64) : x - int 0 = x := by
  apply Subtype.ext
  change wrapInt .i64 (x.val - 0) = x.val
  rw [Int.sub_zero]
  exact wrapInt_of_inRange .i64 _ x.property


 theorem step7_nonzero_test (x : I64) (hx : x.val ≠ 0) :
    JuliaLean.base.int.eqSame x (int 0) = false := by
  rw [scalar7_eqSame]
  change decide (x.val = 0) = false
  exact decide_eq_false hx

 theorem step7_stop_same (x s : I64) (hs : s.val ≠ 0) : stepStop x s x = .ok x := by
  have hz := step7_nonzero_test s hs
  have he : JuliaLean.base.int.eqSame x x = true := by
    rw [scalar7_eqSame]
    exact decide_eq_true rfl
  unfold stepStop JuliaLean.base.range.steprange_last
  dsimp only [JuliaLean.base.range.JType.isAbstractFloat,
    JuliaLean.base.range.JType.isInteger, JuliaLean.base.range.JType.isSigned,
    JuliaLean.base.range.JIsinteger.isinteger, JuliaLean.base.range.JZero.zero,
    JuliaLean.base.range.JEq.eq, JuliaLean.base.range.JLt.lt,
    JuliaLean.base.range.JSteprangeLastEmpty.steprangeLastEmpty,
    JuliaLean.base.range.JRangeWrappingSub.rangeWrappingSub, JuliaLean.base.range.JNeg.neg,
    JuliaLean.base.range.JConvert.convert, JuliaLean.base.range.JRem.rem]
  simp only [Bool.false_or, Bool.not_true, Bool.true_and, Bool.false_eq_true, ite_false]
  simp only [hz, he, Bool.false_eq_true, ↓reduceIte] <;> rfl

 theorem step7_empty_stop (r : JuliaLean.base.range.StepRange I64 I64)
    (hr : RangeConstructible (.stepped r)) (he : rangeIsEmpty (.stepped r) = true) :
    emptyStepStop r.start r.step r.stop = .ok r.stop := by
  have hend : r.stop.val = r.start.val - (if 0 < r.step.val then 1 else -1) := by
    simpa only [he, ite_true] using hr.2
  change Except.ok (if JuliaLean.base.int.ltSame (int 0) r.step then
    JuliaLean.base.int.sub_int r.start (int 1)
    else JuliaLean.base.int.add_int r.start (int 1)) = _
  rw [scalar7_ltSame]
  change Except.ok (if decide (0 < r.step.val) then
    JuliaLean.base.int.sub r.start (int 1)
    else JuliaLean.base.int.add r.start (int 1)) = _
  by_cases hp : 0 < r.step.val
  · rw [if_pos (decide_eq_true hp)]
    congr 1
    apply Subtype.ext
    rw [sub_int_val]
    change wrapInt .i64 (r.start.val - 1) = r.stop.val
    have hv : r.start.val - 1 = r.stop.val := by simpa only [hp, ite_true] using hend.symm
    rw [hv]
    exact wrapInt_of_inRange .i64 _ r.stop.property
  · rw [if_neg (by simpa only [decide_eq_true_eq] using hp)]
    congr 1
    apply Subtype.ext
    rw [scalar7_add_val]
    change wrapInt .i64 (r.start.val + 1) = r.stop.val
    have hv : r.start.val + 1 = r.stop.val := by
      simp only [hp, ite_false] at hend
      omega
    rw [hv]
    exact wrapInt_of_inRange .i64 _ r.stop.property

 theorem step7_stop_empty (r : JuliaLean.base.range.StepRange I64 I64)
    (hr : RangeConstructible (.stepped r)) (he : rangeIsEmpty (.stepped r) = true) :
    stepStop r.start r.step r.stop = .ok r.stop := by
  have hz := step7_nonzero_test r.step hr.1
  have he' := he
  change ((!JuliaLean.base.int.eqSame r.start r.stop) &&
    (JuliaLean.base.int.ltSame (int 0) r.step !=
      JuliaLean.base.int.ltSame r.start r.stop)) = true at he'
  have hpair := Bool.and_eq_true_iff.mp he'
  have hne : r.start.val ≠ r.stop.val := by
    intro hv
    have hh : JuliaLean.base.int.eqSame r.start r.stop = true := by
      rw [scalar7_eqSame]
      exact decide_eq_true hv
    rw [hh] at hpair
    cases hpair.1
  have hsame : JuliaLean.base.int.eqSame r.stop r.start = false := by
    rw [scalar7_eqSame]
    exact decide_eq_false (fun h => hne h.symm)
  have hguard := hpair.2
  unfold stepStop JuliaLean.base.range.steprange_last
  dsimp only [JuliaLean.base.range.JType.isAbstractFloat,
    JuliaLean.base.range.JType.isInteger, JuliaLean.base.range.JType.isSigned,
    JuliaLean.base.range.JIsinteger.isinteger, JuliaLean.base.range.JZero.zero,
    JuliaLean.base.range.JEq.eq, JuliaLean.base.range.JLt.lt,
    JuliaLean.base.range.JSteprangeLastEmpty.steprangeLastEmpty,
    JuliaLean.base.range.JRangeWrappingSub.rangeWrappingSub, JuliaLean.base.range.JNeg.neg,
    JuliaLean.base.range.JConvert.convert, JuliaLean.base.range.JRem.rem]
  simp only [Bool.false_or, Bool.not_true, Bool.true_and, Bool.false_eq_true, ite_false]
  simp only [hz, hsame, hguard, step7_empty_stop r hr he, Bool.false_eq_true, ↓reduceIte] <;> rfl

def step7_remainder (diff step : I64) : RegionResult I64 :=
  if JuliaLean.base.int.ltSame diff (int 0) then do
    let remainder ← unsignedRemSigned (JuliaLean.base.int.unsigned diff) step
    liftCore (JInt.convert "Int64" .i64 remainder.val)
  else do
    let remainder ← liftCore (JuliaLean.base.int.remSame diff step)
    pure remainder

 theorem step7_remainder_zero (diff step : I64) (hs : step.val ≠ 0)
    (hd : step.val ∣ (JuliaLean.base.int.unsigned diff).val) :
    step7_remainder diff step = .ok (int 0) := by
  unfold step7_remainder
  cases he : JuliaLean.base.int.ltSame diff (int 0) with
  | true =>
    rw [step7_unsignedRemSigned_zero _ _ hs hd]
    rfl
  | false =>
    have hn : 0 ≤ diff.val := by
      rw [scalar7_ltSame] at he
      change decide (diff.val < 0) = false at he
      have := decide_eq_false_iff_not.mp he
      omega
    have hu : (JuliaLean.base.int.unsigned diff).val = diff.val := by
      rw [scalar7_unsigned_val]
      have hb := scalar7_i64_bounds diff
      apply Int.emod_eq_of_lt <;> omega
    rw [hu] at hd
    rw [step7_srem_zero _ _ hs hd]
    rfl



def step7_overflow (diff : I64) (stride : I64 ⊕ I64) : RegionResult I64 :=
  @JuliaLean.base.range.steprange_last.overflow_case I64 (I64 ⊕ I64) U64 U64
    ⟨JuliaLean.base.int.unsigned⟩
    ⟨fun x y => unsignedRemSigned x (sameSum y)⟩
    ⟨fun x => liftCore (JInt.convert "Int64" .i64 x.val)⟩ diff stride

 theorem step7_overflow_zero (diff : I64) (stride : I64 ⊕ I64)
    (hs : (sameSum stride).val ≠ 0)
    (hd : (sameSum stride).val ∣ (JuliaLean.base.int.unsigned diff).val) :
    step7_overflow diff stride = .ok (int 0) := by
  unfold step7_overflow JuliaLean.base.range.steprange_last.overflow_case
  change (do
    let rem ← unsignedRemSigned (JuliaLean.base.int.unsigned diff) (sameSum stride)
    liftCore (JInt.convert "Int64" .i64 rem.val)) = _
  rw [step7_unsignedRemSigned_zero _ _ hs hd]
  rfl

 theorem step7_signed_zero (diff stride : I64) (hs : stride.val ≠ 0)
    (hd : stride.val ∣ (JuliaLean.base.int.unsigned diff).val)
    (he : JuliaLean.base.int.ltSame diff (int 0) = false) :
    JuliaLean.base.int.remSame diff stride = .ok (int 0) := by
  have hn : 0 ≤ diff.val := by
    rw [scalar7_ltSame] at he
    change decide (diff.val < 0) = false at he
    have := decide_eq_false_iff_not.mp he
    omega
  have hu : (JuliaLean.base.int.unsigned diff).val = diff.val := by
    rw [scalar7_unsigned_val]
    have hb := scalar7_i64_bounds diff
    apply Int.emod_eq_of_lt <;> omega
  rw [hu] at hd
  exact step7_srem_zero diff stride hs hd

 theorem step7_stop_up (r : JuliaLean.base.range.StepRange I64 I64)
    (hz : r.step.val ≠ 0) (hne : r.stop.val ≠ r.start.val)
    (hg : (JuliaLean.base.int.ltSame (int 0) r.step !=
      JuliaLean.base.int.ltSame r.start r.stop) = false)
    (hu : JuliaLean.base.int.ltSame r.start r.stop = true)
    (hd : r.step.val ∣ r.stop.val - r.start.val) :
    stepStop r.start r.step r.stop = .ok r.stop := by
  let diff : I64 := JuliaLean.base.int.sub r.stop r.start
  have hup : r.start.val < r.stop.val := by
    rw [scalar7_ltSame] at hu
    exact of_decide_eq_true hu
  have hdiff : (JuliaLean.base.int.unsigned diff).val = r.stop.val - r.start.val :=
    step7_unsigned_difference r.start r.stop (by omega)
  have hdiv : r.step.val ∣ (JuliaLean.base.int.unsigned diff).val := by
    rw [hdiff]
    exact hd
  have hrem := step7_remainder_zero diff r.step hz hdiv
  have hzero := step7_nonzero_test r.step hz
  have hsame : JuliaLean.base.int.eqSame r.stop r.start = false := by
    rw [scalar7_eqSame]
    exact decide_eq_false hne
  unfold stepStop JuliaLean.base.range.steprange_last
  dsimp only [JuliaLean.base.range.JType.isAbstractFloat,
    JuliaLean.base.range.JType.isInteger, JuliaLean.base.range.JType.isSigned,
    JuliaLean.base.range.JIsinteger.isinteger, JuliaLean.base.range.JZero.zero,
    JuliaLean.base.range.JEq.eq, JuliaLean.base.range.JLt.lt,
    JuliaLean.base.range.JSteprangeLastEmpty.steprangeLastEmpty,
    JuliaLean.base.range.JRangeWrappingSub.rangeWrappingSub, JuliaLean.base.range.JNeg.neg,
    JuliaLean.base.range.JConvert.convert, JuliaLean.base.range.JRem.rem]
  simp only [Bool.false_or, Bool.not_true, Bool.true_and, Bool.false_eq_true, ite_false]
  have hg' := hg
  rw [hu] at hg'
  simp only [hzero, hsame, hu, hg', Bool.false_eq_true, ↓reduceIte]
  change (if JuliaLean.base.int.ltSame diff (int 0) then do
    let remainder ← step7_overflow diff (.inl r.step)
    pure (r.stop - remainder)
    else do
      let remainder ← liftCore (JuliaLean.base.int.remSame diff r.step)
      pure (r.stop - remainder)) = .ok r.stop
  rw [step7_overflow_zero diff (.inl r.step) hz hdiv]
  cases hc : JuliaLean.base.int.ltSame diff (int 0) with
  | true =>
    change Except.ok (r.stop - int 0) = Except.ok r.stop
    rw [step7_sub_zero]
  | false =>
    rw [step7_signed_zero diff r.step hz hdiv hc]
    change Except.ok (r.stop - int 0) = Except.ok r.stop
    rw [step7_sub_zero]

 theorem step7_stop_down (r : JuliaLean.base.range.StepRange I64 I64)
    (hz : r.step.val ≠ 0) (hne : r.stop.val ≠ r.start.val)
    (hg : (JuliaLean.base.int.ltSame (int 0) r.step !=
      JuliaLean.base.int.ltSame r.start r.stop) = false)
    (hu : JuliaLean.base.int.ltSame r.start r.stop = false)
    (hd : r.step.val ∣ r.stop.val - r.start.val) :
    stepStop r.start r.step r.stop = .ok r.stop := by
  let diff : I64 := JuliaLean.base.int.sub r.start r.stop
  let stride : I64 := JuliaLean.base.int.neg_int r.step
  have hdown : r.stop.val ≤ r.start.val := by
    rw [scalar7_ltSame] at hu
    have := decide_eq_false_iff_not.mp hu
    omega
  have hdiff : (JuliaLean.base.int.unsigned diff).val = r.start.val - r.stop.val :=
    step7_unsigned_difference r.stop r.start hdown
  have hdneg : r.step.val ∣ r.start.val - r.stop.val := by
    have hh := Int.dvd_neg.mpr hd
    have heq : -(r.stop.val - r.start.val) = r.start.val - r.stop.val := by omega
    rw [heq] at hh
    exact hh
  have hdiv : stride.val ∣ (JuliaLean.base.int.unsigned diff).val := by
    rw [hdiff]
    exact step7_neg_dvd r.step _ hdneg
  have hstride : stride.val ≠ 0 := step7_neg_ne_zero r.step hz
  have hrem := step7_remainder_zero diff stride hstride hdiv
  have hzero := step7_nonzero_test r.step hz
  have hsame : JuliaLean.base.int.eqSame r.stop r.start = false := by
    rw [scalar7_eqSame]
    exact decide_eq_false hne
  unfold stepStop JuliaLean.base.range.steprange_last
  dsimp only [JuliaLean.base.range.JType.isAbstractFloat,
    JuliaLean.base.range.JType.isInteger, JuliaLean.base.range.JType.isSigned,
    JuliaLean.base.range.JIsinteger.isinteger, JuliaLean.base.range.JZero.zero,
    JuliaLean.base.range.JEq.eq, JuliaLean.base.range.JLt.lt,
    JuliaLean.base.range.JSteprangeLastEmpty.steprangeLastEmpty,
    JuliaLean.base.range.JRangeWrappingSub.rangeWrappingSub, JuliaLean.base.range.JNeg.neg,
    JuliaLean.base.range.JConvert.convert, JuliaLean.base.range.JRem.rem]
  simp only [Bool.false_or, Bool.not_true, Bool.true_and, Bool.false_eq_true, ite_false]
  have hg' := hg
  rw [hu] at hg'
  simp only [hzero, hsame, hu, hg', Bool.false_eq_true, ↓reduceIte]
  change (if JuliaLean.base.int.ltSame diff (int 0) then do
    let remainder ← step7_overflow diff (.inr stride)
    pure (r.stop + remainder)
    else do
      let remainder ← liftCore (JuliaLean.base.int.remSame diff stride)
      pure (r.stop + remainder)) = .ok r.stop
  rw [step7_overflow_zero diff (.inr stride) hstride hdiv]
  cases hc : JuliaLean.base.int.ltSame diff (int 0) with
  | true =>
    change Except.ok (r.stop + int 0) = Except.ok r.stop
    rw [step7_add_zero]
  | false =>
    rw [step7_signed_zero diff stride hstride hdiv hc]
    change Except.ok (r.stop + int 0) = Except.ok r.stop
    rw [step7_add_zero]

 theorem step7_stop_normalized (r : JuliaLean.base.range.StepRange I64 I64)
    (hr : RangeConstructible (.stepped r)) :
    stepStop r.start r.step r.stop = .ok r.stop := by
  by_cases hs : r.start = r.stop
  · rw [hs]
    exact step7_stop_same r.stop r.step hr.1
  · cases he : rangeIsEmpty (.stepped r) with
    | true => exact step7_stop_empty r hr he
    | false =>
      have hne : r.stop.val ≠ r.start.val := by
        intro hv
        exact hs (Subtype.ext hv.symm)
      have hsame : JuliaLean.base.int.eqSame r.start r.stop = false := by
        rw [scalar7_eqSame]
        exact decide_eq_false (fun hv => hne hv.symm)
      have hg := he
      change ((!JuliaLean.base.int.eqSame r.start r.stop) &&
        (JuliaLean.base.int.ltSame (int 0) r.step !=
          JuliaLean.base.int.ltSame r.start r.stop)) = false at hg
      rw [hsame] at hg
      change (JuliaLean.base.int.ltSame (int 0) r.step !=
        JuliaLean.base.int.ltSame r.start r.stop) = false at hg
      have hm : (r.stop.val - r.start.val) % r.step.val = 0 := by
        simpa only [he, Bool.false_eq_true, ite_false] using hr.2
      have hd := Int.dvd_of_emod_eq_zero hm
      cases hu : JuliaLean.base.int.ltSame r.start r.stop with
      | true => exact step7_stop_up r hr.1 hne hg hu hd
      | false => exact step7_stop_down r hr.1 hne hg hu hd

 theorem step7_rangeStepped_normalized (r : JuliaLean.base.range.StepRange I64 I64)
    (hr : RangeConstructible (.stepped r)) :
    rangeStepped r.start r.step r.stop = .ok (.stepped r) := by
  have hm : makeStep r.start r.step r.stop = .ok r := by
    change (do let last ← stepStop r.start r.step r.stop
               pure (JuliaLean.base.range.StepRange.mk r.start r.step last)) = _
    rw [step7_stop_normalized r hr]
    rfl
  unfold rangeStepped
  rw [hm]
  rfl

 theorem Models1G5RegionMixedConstructor_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionMixedConstructorCorrect :=
  mix7_correct_of_step_normalization step7_rangeStepped_normalized

end Models1Group5.Topic9


namespace Models1Group5.Topic9
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5

abbrev idx7_Input := JuliaLean.base.tuple.Index

def idx7_ScalarOutcome (input : idx7_Input) (outcome : Result I64) : Prop :=
  match outcome with
  | .ok result => ToIndicesArgumentConvertible (.scalar input) ∧ result.val = input.value
  | .error (.argumentError _) => ∃ value : Bool, input = .bool value
  | .error (.inexactError _) => input.value < IntTy.min .i64 ∨ IntTy.max .i64 < input.value
  | .error _ => False

theorem idx7_scalar_spec (array : Region64) (input : idx7_Input) :
    idx7_ScalarOutcome input (IndexNormalization.scalar array input) := by
  cases input with
  | bool value => exact ⟨value, rfl⟩
  | integer t value =>
    by_cases h : IntTy.min .i64 ≤ value.val ∧ value.val ≤ IntTy.max .i64
    · simp only [IndexNormalization.scalar, JuliaLean.base.indices.to_index_A_i,
        IndexNormalization.scalarCore, JuliaLean.base.indices.to_index,
        JuliaLean.base.indices.to_index_Integer, JuliaLean.base.indices.convert_Int_BitInteger,
        JuliaLean.base.int.convert, JInt.convert, h, dite_eq_left,
        Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
      exact ⟨h, rfl⟩
    · simp only [IndexNormalization.scalar, JuliaLean.base.indices.to_index_A_i,
        IndexNormalization.scalarCore, JuliaLean.base.indices.to_index,
        JuliaLean.base.indices.to_index_Integer, JuliaLean.base.indices.convert_Int_BitInteger,
        JuliaLean.base.int.convert, JInt.convert, h, dite_eq_right,
        Except.mapError, Bind.bind, Except.bind]
      change value.val < IntTy.min .i64 ∨ IntTy.max .i64 < value.val
      omega
  | big value =>
    by_cases h : IntTy.min .i64 ≤ value ∧ value ≤ IntTy.max .i64
    · simp only [IndexNormalization.scalar, JuliaLean.base.indices.to_index_A_i,
        IndexNormalization.scalarCore, JuliaLean.base.indices.to_index_Integer,
        JInt.convert, h, dite_eq_left, Except.mapError, Bind.bind, Except.bind]
      exact ⟨h, rfl⟩
    · simp only [IndexNormalization.scalar, JuliaLean.base.indices.to_index_A_i,
        IndexNormalization.scalarCore, JuliaLean.base.indices.to_index_Integer,
        JInt.convert, h, dite_eq_right, Except.mapError, Bind.bind, Except.bind]
      change value < IntTy.min .i64 ∨ IntTy.max .i64 < value
      omega

theorem idx7_scalar_i64 (array : Region64) (value : I64) :
    IndexNormalization.scalar array (.integer .i64 value) = .ok value := by
  simp only [IndexNormalization.scalar, JuliaLean.base.indices.to_index_A_i,
    IndexNormalization.scalarCore, JuliaLean.base.indices.to_index,
    JuliaLean.base.indices.to_index_Integer, JuliaLean.base.indices.convert_Int_BitInteger,
    JuliaLean.base.int.convert, JInt.convert, value.property, and_self, dite_true, ite_true,
    Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem idx7_ordinal (array : Region64) (value : OrdinalRange64) :
    IndexNormalization.ordinal array value = .ok (.ordinal value) := rfl

theorem idx7_int_nat (n : Nat) (hn : (n : Int) ≤ IntTy.max .i64) :
    (int n).val = n := by
  exact wrapInt_of_inRange .i64 (n : Int)
    ⟨by change (-9223372036854775808 : Int) ≤ (n : Int); omega, hn⟩

theorem idx7_split_nat {A : Type} (axes : List A) (n : Nat)
    (hn : (n : Int) ≤ IntTy.max .i64) :
    splitTupleChecked axes (.machine (int n)) = .ok (axes.take n, axes.drop n) := by
  have hv := idx7_int_nat n hn
  have hnot : ¬ (int n).val < 0 := by omega
  simp only [splitTupleChecked, referenceTuple, hnot, ite_false]
  simp only [hv, Int.toNat_natCast]
  have h := split1_and_rest_eq axes (List.replicate n true)
  simp only [List.length_replicate] at h
  change Except.ok (split1Dispatch axes (List.replicate n true),
    splitrestDispatch axes (List.replicate n true)) = _
  rw [h.1, h.2]


def idx7_head (array : Region64) (axes : IndexAxes64) :
    IndexArgument64 → Result (List NormalizedIndex64)
  | .scalar value => do
    let value ← IndexNormalization.scalar array value
    return [.scalar value]
  | .cartesian values => .ok (values.map NormalizedIndex64.scalar)
  | .region [] => .ok [.region []]
  | .region values => .ok (values.map NormalizedIndex64.ordinal)
  | .ordinal value => .ok [.ordinal value]
  | .colon => .ok [IndexNormalization.colon axes]

def idx7_run (array : Region64) (axes : IndexAxes64) :
    List IndexArgument64 → Result (List NormalizedIndex64)
  | [] => .ok []
  | input :: inputs => do
    let first ← idx7_head array axes input
    let rest ← idx7_run array (axes.drop (ToIndicesAxisConsumption input)) inputs
    return first ++ rest

theorem idx7_map_ordinals (array : Region64) (values : Region64) :
    values.mapM (IndexNormalization.ordinal array) =
      .ok (values.map NormalizedIndex64.ordinal) := by
  induction values with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, idx7_ordinal, List.map_cons, ih,
      Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem idx7_map_cartesian (array : Region64) (values : CI) :
    values.mapM (fun coordinate => NormalizedIndex64.scalar <$>
      IndexNormalization.scalar array (.integer .i64 coordinate)) =
      .ok (values.map NormalizedIndex64.scalar) := by
  induction values with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, idx7_scalar_i64, List.map_cons, ih,
      Functor.map, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure] at ih ⊢
    rw [ih]

section

theorem idx7_model_step (array : Region64) (input : IndexArgument64)
    (inputs : List IndexArgument64) (valid : ToIndicesArgumentValid input)
    (ih : ∀ axes, toIndicesOnRegion array axes inputs = idx7_run array axes inputs)
    (axes : IndexAxes64) :
    toIndicesOnRegion array axes (input :: inputs) = idx7_run array axes (input :: inputs) := by
  cases input with
  | scalar value =>
    rw [toIndicesOnRegion.eq_def]
    change (do
      let head ← IndexNormalization.scalar array value
      let remaining ← toIndicesOnRegion array axes.tail inputs
      return NormalizedIndex64.scalar head :: remaining) = _
    rw [ih axes.tail]
    change (do
      let head ← IndexNormalization.scalar array value
      let remaining ← idx7_run array axes.tail inputs
      return NormalizedIndex64.scalar head :: remaining) = (do
        let front ← idx7_head array axes (.scalar value)
        let rest ← idx7_run array (axes.drop 1) inputs
        return front ++ rest)
    rw [List.drop_one]
    simp only [idx7_head]
    cases IndexNormalization.scalar array value <;> rfl
  | ordinal value =>
    rw [toIndicesOnRegion.eq_def]
    change (do
      let head ← IndexNormalization.ordinal array value
      let remaining ← toIndicesOnRegion array axes.tail inputs
      return head :: remaining) = _
    rw [idx7_ordinal, ih axes.tail]
    change (do
      let remaining ← idx7_run array axes.tail inputs
      return NormalizedIndex64.ordinal value :: remaining) = (do
        let remaining ← idx7_run array (axes.drop 1) inputs
        return NormalizedIndex64.ordinal value :: remaining)
    rw [List.drop_one]
  | colon =>
    rw [toIndicesOnRegion.eq_def]
    change (do
      let remaining ← toIndicesOnRegion array axes.tail inputs
      return IndexNormalization.colon axes :: remaining) = _
    rw [ih axes.tail]
    change (do
      let remaining ← idx7_run array axes.tail inputs
      return IndexNormalization.colon axes :: remaining) = (do
        let remaining ← idx7_run array (axes.drop 1) inputs
        return IndexNormalization.colon axes :: remaining)
    rw [List.drop_one]
  | cartesian values =>
    rw [toIndicesOnRegion.eq_def]
    change (do
      let (_, tailaxes) ← splitTupleChecked axes (.machine (int values.length))
      let converted ← values.mapM (fun coordinate => NormalizedIndex64.scalar <$>
        IndexNormalization.scalar array (.integer .i64 coordinate))
      let remaining ← toIndicesOnRegion array tailaxes inputs
      return converted ++ remaining) = _
    rw [idx7_split_nat axes values.length valid]
    change (do
      let converted ← values.mapM (fun coordinate => NormalizedIndex64.scalar <$>
        IndexNormalization.scalar array (.integer .i64 coordinate))
      let remaining ← toIndicesOnRegion array (axes.drop values.length) inputs
      return converted ++ remaining) = _
    rw [idx7_map_cartesian, ih (axes.drop values.length)]
    rfl
  | region values =>
    cases values with
    | nil =>
      rw [toIndicesOnRegion.eq_def]
      change (do
        let remaining ← toIndicesOnRegion array axes inputs
        return NormalizedIndex64.region [] :: remaining) = _
      rw [ih axes]
      rfl
    | cons axis values =>
      rw [toIndicesOnRegion.eq_def]
      change (do
        let (_, tailaxes) ← splitTupleChecked axes (.machine (int (axis :: values).length))
        let converted ← (axis :: values).mapM (IndexNormalization.ordinal array)
        let remaining ← toIndicesOnRegion array tailaxes inputs
        return converted ++ remaining) = _
      rw [idx7_split_nat axes (axis :: values).length valid.1]
      change (do
        let converted ← (axis :: values).mapM (IndexNormalization.ordinal array)
        let remaining ← toIndicesOnRegion array (axes.drop (axis :: values).length) inputs
        return converted ++ remaining) = _
      rw [idx7_map_ordinals, ih (axes.drop (axis :: values).length)]
      rfl

theorem idx7_model (array : Region64) (inputs : List IndexArgument64)
    (valid : ∀ input ∈ inputs, ToIndicesArgumentValid input) :
    ∀ axes, toIndicesOnRegion array axes inputs = idx7_run array axes inputs := by
  induction inputs with
  | nil => intro axes; rw [toIndicesOnRegion.eq_def]; rfl
  | cons input inputs ih =>
    have hv := valid input (List.mem_cons_self ..)
    have ht : ∀ item ∈ inputs, ToIndicesArgumentValid item :=
      fun item hm => valid item (List.mem_cons_of_mem _ hm)
    exact idx7_model_step array input inputs hv (ih ht)

end

theorem idx7_get_map_prefix {A B : Type} (f : A → B) (xs : List A) (ys : List B)
    (k : Nat) (x : A) (h : xs[k]? = some x) :
    (xs.map f ++ ys)[k]? = some (f x) := by
  induction xs generalizing k with
  | nil => simp only [List.getElem?_nil] at h; cases h
  | cons a xs ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero] at h
      cases h
      rfl
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.map_cons, List.cons_append, List.getElem?_cons_succ]
      exact ih k h


def idx7_HeadOutcome (axes : IndexAxes64) (input : IndexArgument64)
    (outcome : Result (List NormalizedIndex64)) : Prop :=
  match outcome with
  | .ok fields =>
    ToIndicesArgumentConvertible input ∧ fields.length = ToIndicesOutputWidth input ∧
      ∀ tail, ToIndicesOutputPosition axes [input] (fields ++ tail) 0 input
  | .error (.argumentError _) => ∃ value : Bool, input = .scalar (.bool value)
  | .error (.inexactError _) => ∃ value : idx7_Input, input = .scalar value ∧
      (value.value < IntTy.min .i64 ∨ IntTy.max .i64 < value.value)
  | .error _ => False

theorem idx7_head_spec (array : Region64) (axes : IndexAxes64) (input : IndexArgument64) :
    idx7_HeadOutcome axes input (idx7_head array axes input) := by
  cases input with
  | scalar value =>
    have spec := idx7_scalar_spec array value
    cases hs : IndexNormalization.scalar array value with
    | ok converted =>
      rw [hs] at spec
      simp only [idx7_head, hs, Bind.bind, Except.bind, Pure.pure, Except.pure]
      refine ⟨spec.1, rfl, ?_⟩
      intro tail
      exact ⟨converted, rfl, spec.2⟩
    | error error =>
      rw [hs] at spec
      simp only [idx7_head, hs, Bind.bind, Except.bind]
      cases error <;> try exact False.elim spec
      · obtain ⟨b, hb⟩ := spec
        exact ⟨b, congrArg IndexArgument64.scalar hb⟩
      · exact ⟨value, rfl, spec⟩
  | ordinal value => exact ⟨True.intro, rfl, fun _ => rfl⟩
  | cartesian values =>
    refine ⟨True.intro, List.length_map _, ?_⟩
    intro tail component coordinate h
    simpa only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add] using
      idx7_get_map_prefix NormalizedIndex64.scalar values tail component coordinate h
  | region values =>
    cases values with
    | nil => exact ⟨True.intro, rfl, fun _ => rfl⟩
    | cons axis axes' =>
      refine ⟨True.intro, List.length_map _, ?_⟩
      intro tail component coordinate h
      simpa only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add] using
        idx7_get_map_prefix NormalizedIndex64.ordinal (axis :: axes') tail component coordinate h
  | colon =>
    refine ⟨True.intro, rfl, ?_⟩
    intro tail
    cases axes with
    | nil =>
      refine ⟨⟨.oneTo (JInt.lit .i64 1)⟩, ?_, rfl⟩
      change some (IndexNormalization.colon []) =
        some (.slice ⟨.oneTo (JInt.lit .i64 1)⟩)
      decide
    | cons axis axes => exact ⟨⟨axis⟩, rfl, rfl⟩


theorem idx7_get_suffix {A : Type} (front rest : List A) (k : Nat) :
    (front ++ rest)[front.length + k]? = rest[k]? := by
  rw [List.getElem?_append_right (by omega)]
  congr 1
  omega

theorem idx7_shift_position (axes : IndexAxes64) (head : IndexArgument64)
    (inputs : List IndexArgument64) (front output : List NormalizedIndex64)
    (hlen : front.length = ToIndicesOutputWidth head)
    (position : Nat) (input : IndexArgument64)
    (h : ToIndicesOutputPosition (axes.drop (ToIndicesAxisConsumption head))
      inputs output position input) :
    ToIndicesOutputPosition axes (head :: inputs) (front ++ output) (position + 1) input := by
  have hget (k : Nat) :
      (front ++ output)[ToIndicesOutputWidth head + k]? = output[k]? := by
    rw [← hlen, idx7_get_suffix]
  simpa only [ToIndicesOutputPosition, List.take_succ_cons, List.map_cons,
    List.sum_cons, Nat.add_assoc, hget, List.getElem?_drop] using h

theorem idx7_earlier_cons (head : IndexArgument64) (inputs : List IndexArgument64)
    (position : Nat) (hhead : ToIndicesArgumentConvertible head)
    (hprior : ToIndicesEarlierValid inputs position) :
    ToIndicesEarlierValid (head :: inputs) (position + 1) := by
  intro earlier input hlt hget
  cases earlier with
  | zero =>
    simp only [List.getElem?_cons_zero] at hget
    cases hget
    exact hhead
  | succ earlier =>
    exact hprior earlier input (by omega) hget

theorem idx7_run_spec (array : Region64) (inputs : List IndexArgument64) :
    ∀ axes, ToIndicesOutcome axes inputs (idx7_run array axes inputs) := by
  induction inputs with
  | nil =>
    intro axes
    refine ⟨?_, rfl, ?_⟩
    · intro input hm
      cases hm
    · intro position input hget
      simp only [List.getElem?_nil] at hget
      cases hget
  | cons head inputs ih =>
    intro axes
    rw [idx7_run]
    have first := idx7_head_spec array axes head
    cases hfirst : idx7_head array axes head with
    | error error =>
      rw [hfirst] at first
      simp only [ hfirst, Bind.bind, Except.bind]
      cases error <;> try exact False.elim first
      · obtain ⟨value, hvalue⟩ := first
        subst head
        refine ⟨0, value, rfl, ?_⟩
        intro earlier input hearlier _
        omega
      · obtain ⟨value, hvalue, houtside⟩ := first
        subst head
        refine ⟨0, value, rfl, houtside, ?_⟩
        intro earlier input hearlier _
        omega
    | ok front =>
      rw [hfirst] at first
      have rest := ih (axes.drop (ToIndicesAxisConsumption head))
      cases hrest : idx7_run array (axes.drop (ToIndicesAxisConsumption head)) inputs with
      | error error =>
        rw [hrest] at rest
        simp only [ hfirst, hrest, Bind.bind, Except.bind]
        cases error <;> try exact False.elim rest
        · obtain ⟨position, value, hget, hearlier⟩ := rest
          exact ⟨position + 1, value, hget, idx7_earlier_cons head inputs position first.1 hearlier⟩
        · obtain ⟨position, value, hget, houtside, hearlier⟩ := rest
          exact ⟨position + 1, value, hget, houtside,
            idx7_earlier_cons head inputs position first.1 hearlier⟩
      | ok output =>
        rw [hrest] at rest
        simp only [ hfirst, hrest, Bind.bind, Except.bind, Pure.pure, Except.pure]
        refine ⟨?_, ?_, ?_⟩
        · intro input hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact first.1
          · exact rest.1 input hm
        · simp only [List.length_append, first.2.1, rest.2.1, List.map_cons, List.sum_cons]
        · intro position input hget
          cases position with
          | zero =>
            simp only [List.getElem?_cons_zero] at hget
            cases hget
            exact first.2.2 output
          | succ position =>
            exact idx7_shift_position axes head inputs front output first.2.1 position input
              (rest.2.2 position input hget)

theorem Models1G5ToIndicesRegionHead_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group5.ToIndicesRegionHeadCorrect := by
  intro array axes head tail domain _
  rw [idx7_model array (.region head :: tail) domain.2.2.2.2.1]
  exact idx7_run_spec array (.region head :: tail) axes

theorem Models1G5ToIndicesZeroRegionHead_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group5.ToIndicesZeroRegionHeadCorrect := by
  intro array axes tail domain
  rw [idx7_model array (.region [] :: tail) domain.2.2.2.2.1]
  exact idx7_run_spec array (.region [] :: tail) axes

end Models1Group5.Topic9


set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Models1Group5.Topic9
open JuliaLean JuliaLean.base.array

theorem collect7_ival_wrap (z : Int)
    (h : -9223372036854775808 ≤ z ∧ z ≤ 9223372036854775807) :
    (JInt.wrap .i64 z).val = z := wrapInt_of_inRange .i64 z h

theorem collect7_fromJInt_toNat (x : I) :
    ((JuliaLean.C.fromJInt x).toNat : Int) = x.val % 18446744073709551616 := by
  change ((BitVec.ofInt 64 x.val).toNat : Int) = _
  rw [BitVec.toNat_ofInt]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

theorem collect7_ule_typemax (x : I) :
    JuliaLean.base.int.ule_int typemaxInt x = decide (x.val < 0 ∨ x.val = 9223372036854775807) := by
  have htv : typemaxInt.val = 9223372036854775807 := collect7_ival_wrap _ (by decide)
  have hx : ((JuliaLean.C.fromJInt x).toNat : Int) = x.val % 18446744073709551616 := by
    exact collect7_fromJInt_toNat x
  have ht : ((JuliaLean.C.fromJInt typemaxInt).toNat : Int) = 9223372036854775807 := by
    rw [collect7_fromJInt_toNat, htv]; rfl
  have hb := scalar7_i64_bounds x
  simp only [JuliaLean.base.int.ule_int, JuliaLean.C.jlUleInt]
  by_cases hl : x.val < 0 ∨ x.val = 9223372036854775807
  · simp [hl]; omega
  · simp [hl]; omega

theorem collect7_checkedSmulInt_fst (a b : I) : (checkedSmulInt a b).1.val = wrapInt .i64 (a.val * b.val) :=
  mul_int_val a b

theorem collect7_checkedSmulInt_snd (a b : I) :
    (checkedSmulInt a b).2 =
      !decide (-9223372036854775808 ≤ a.val * b.val ∧ a.val * b.val ≤ 9223372036854775807) := rfl

theorem collect7_checkedSmulInt_exact (a b : I)
    (h : -9223372036854775808 ≤ a.val * b.val ∧ a.val * b.val ≤ 9223372036854775807) :
    (checkedSmulInt a b).1.val = a.val * b.val := by
  rw [collect7_checkedSmulInt_fst]; exact wrapInt_of_inRange .i64 _ h


def collect7_badDim (x : I) : Prop := x.val < 0 ∨ x.val = 9223372036854775807

instance collect7_badDimDecidable : DecidablePred collect7_badDim := fun x => by unfold collect7_badDim; infer_instance


def collect7_dimProd (d : List I) : Int := (d.map (·.val)).prod

theorem collect7_loop_neg (rest : List I) : ∀ (a : I) (ov neg z : Bool),
    (neg = true ∨ ∃ x ∈ rest, collect7_badDim x) → (checkedMulDimsLoop rest a ov neg z).2 = true := by
  induction rest with
  | nil =>
    intro a ov neg z h
    rcases h with h | ⟨x, hx, _⟩
    · simp [checkedMulDimsLoop, h]
    · cases hx
  | cons di rest ih =>
    intro a ov neg z h
    simp only [checkedMulDimsLoop]
    apply ih
    rcases h with h | ⟨x, hx, hb⟩
    · left; simp [h]
    · rcases List.mem_cons.mp hx with he | hx'
      · left; subst he; simp only [collect7_ule_typemax]; unfold collect7_badDim at hb; simp [hb]
      · right; exact ⟨x, hx', hb⟩


theorem collect7_loop_good (rest : List I) : ∀ (a : I) (ov z : Bool) (Q : Int),
    0 ≤ Q → (∀ x ∈ rest, ¬ collect7_badDim x) →
    (ov = false → z = false → a.val = Q ∧ Q ≤ 9223372036854775807) →
    (ov = true → z = false → 9223372036854775807 < Q) →
    (z = true → Q = 0 ∧ a.val = 0) →
    (checkedMulDimsLoop rest a ov false z).2 = decide (9223372036854775807 < Q * collect7_dimProd rest) ∧
    ((checkedMulDimsLoop rest a ov false z).2 = false →
      (checkedMulDimsLoop rest a ov false z).1.val = Q * collect7_dimProd rest) := by
  induction rest with
  | nil =>
    intro a ov z Q hQ _ h1 h2 h3
    simp only [checkedMulDimsLoop, collect7_dimProd, List.map_nil, List.prod_nil, Int.mul_one,
      Bool.false_or]
    cases z
    · cases ov
      · obtain ⟨ha, hle⟩ := h1 rfl rfl
        have : ¬ 9223372036854775807 < Q := by omega
        simp [this, ha]
      · have := h2 rfl rfl
        simp [this]
    · obtain ⟨hq, ha⟩ := h3 rfl
      subst hq
      simp [ha]
  | cons di rest ih =>
    intro a ov z Q hQ hgood h1 h2 h3
    have hdi := hgood di (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, ¬ collect7_badDim x := fun x hx => hgood x (List.mem_cons_of_mem _ hx)
    unfold collect7_badDim at hdi
    have hdb := scalar7_i64_bounds di
    have hab := scalar7_i64_bounds a
    have hneg : JuliaLean.base.int.ule_int typemaxInt di = false := by
      rw [collect7_ule_typemax]; simp only [decide_eq_false_iff_not]; exact hdi
    have hprod : Q * collect7_dimProd (di :: rest) = (Q * di.val) * collect7_dimProd rest := by
      simp only [collect7_dimProd, List.map_cons, List.prod_cons]; rw [Int.mul_assoc]
    simp only [checkedMulDimsLoop, hneg, Bool.false_or]
    rw [hprod]
    have hQd : 0 ≤ Q * di.val := Int.mul_nonneg hQ (by omega)
    apply ih _ _ _ _ hQd hrest
    · -- no overflow, no zero yet
      intro hov hz
      simp only [Bool.or_eq_false_iff] at hov hz
      obtain ⟨hov0, hov1⟩ := hov
      obtain ⟨hz0, hz1⟩ := hz
      obtain ⟨ha, hle⟩ := h1 hov0 hz0
      rw [collect7_checkedSmulInt_snd, Bool.not_eq_false', decide_eq_true_eq] at hov1
      rw [collect7_checkedSmulInt_exact _ _ hov1, ha]
      exact ⟨rfl, by rw [← ha]; exact hov1.2⟩
    · intro hov hz
      simp only [Bool.or_eq_false_iff] at hz
      obtain ⟨hz0, hz1⟩ := hz
      have hd1 : 1 ≤ di.val := by simp at hz1; omega
      have hmono : Q ≤ Q * di.val := by
        have := Int.mul_nonneg hQ (show 0 ≤ di.val - 1 by omega)
        rw [Int.mul_sub, Int.mul_one] at this; omega
      cases ov
      · simp only [Bool.false_or, collect7_checkedSmulInt_snd, Bool.not_eq_true',
          decide_eq_false_iff_not] at hov
        obtain ⟨ha, _⟩ := h1 rfl hz0
        rw [ha] at hov
        omega
      · have := h2 rfl hz0; omega
    · intro hz
      cases hz0 : z
      · rw [hz0] at hz
        simp only [Bool.false_or, decide_eq_true_eq] at hz
        rw [hz, Int.mul_zero]
        refine ⟨rfl, ?_⟩
        rw [collect7_checkedSmulInt_fst, hz, Int.mul_zero]; rfl
      · obtain ⟨hq, ha⟩ := h3 hz0
        rw [hq, Int.zero_mul]
        refine ⟨rfl, ?_⟩
        rw [collect7_checkedSmulInt_fst, ha, Int.zero_mul]; rfl


theorem collect7_checkedMulDims_spec (d : List I) (hd : 2 ≤ d.length) :
    ((∃ x ∈ d, collect7_badDim x) → (checkedMulDims d).2 = true) ∧
    ((∀ x ∈ d, ¬ collect7_badDim x) →
      (checkedMulDims d).2 = decide (9223372036854775807 < collect7_dimProd d) ∧
      ((checkedMulDims d).2 = false → (checkedMulDims d).1.val = collect7_dimProd d)) := by
  match d, hd with
  | [m, n], _ =>
    have hmb := scalar7_i64_bounds m
    have hnb := scalar7_i64_bounds n
    simp only [checkedMulDims, checkedMulDims2, collect7_ule_typemax]
    refine ⟨fun ⟨x, hx, hb⟩ => ?_, fun hg => ?_⟩
    · unfold collect7_badDim at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [hb]
    · have hm := hg m (by simp)
      have hn := hg n (by simp)
      unfold collect7_badDim at hm hn
      have hp : 0 ≤ m.val * n.val := Int.mul_nonneg (by omega) (by omega)
      have hdp : collect7_dimProd [m, n] = m.val * n.val := by simp [collect7_dimProd]
      rw [hdp]
      simp only [hm, hn, decide_false, Bool.or_false, collect7_checkedSmulInt_snd]
      by_cases hle : m.val * n.val ≤ 9223372036854775807
      · have hr : -9223372036854775808 ≤ m.val * n.val ∧ m.val * n.val ≤ 9223372036854775807 :=
          ⟨by omega, hle⟩
        have : ¬ 9223372036854775807 < m.val * n.val := by omega
        simp only [hr, this, decide_true, decide_false, Bool.not_true, true_and]
        intro _
        exact collect7_checkedSmulInt_exact _ _ hr
      · have hr : ¬ (-9223372036854775808 ≤ m.val * n.val ∧ m.val * n.val ≤ 9223372036854775807) := by
          omega
        have : 9223372036854775807 < m.val * n.val := by omega
        simp [hr, this]
  | m :: n :: o :: rest, _ =>
    have hmb := scalar7_i64_bounds m
    simp only [checkedMulDims, checkedMulDimsMany]
    refine ⟨fun ⟨x, hx, hb⟩ => ?_, fun hg => ?_⟩
    · rcases List.mem_cons.mp hx with he | hx'
      · subst he
        apply collect7_loop_neg
        left; rw [collect7_ule_typemax]; unfold collect7_badDim at hb; simp [hb]
      · exact collect7_loop_neg _ _ _ _ _ (Or.inr ⟨x, hx', hb⟩)
    · have hm := hg m (by simp)
      unfold collect7_badDim at hm
      have hneg : JuliaLean.base.int.ule_int typemaxInt m = false := by
        rw [collect7_ule_typemax]; simp only [decide_eq_false_iff_not]; exact hm
      rw [hneg]
      have hdp : collect7_dimProd (m :: n :: o :: rest) = m.val * collect7_dimProd (n :: o :: rest) := by
        simp [collect7_dimProd]
      rw [hdp]
      exact collect7_loop_good _ m false false m.val (by omega)
        (fun x hx => hg x (List.mem_cons_of_mem _ hx))
        (fun _ _ => ⟨rfl, by omega⟩) (fun h => by cases h) (fun h => by cases h)

theorem collect7_dimProd_nonneg (d : List I) (h : ∀ x ∈ d, 0 ≤ x.val) : 0 ≤ collect7_dimProd d := by
  induction d with
  | nil => simp [collect7_dimProd]
  | cons x d ih =>
    have hd : ∀ y ∈ d, 0 ≤ y.val := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := ih hd
    simp only [collect7_dimProd, List.map_cons, List.prod_cons] at this ⊢
    exact Int.mul_nonneg (h x (List.mem_cons_self ..)) this

theorem collect7_dimProd_toNat (d : List I) (h : ∀ x ∈ d, 0 ≤ x.val) :
    ((d.map (·.val)).map Int.toNat).prod = (collect7_dimProd d).toNat := by
  induction d with
  | nil => simp [collect7_dimProd]
  | cons x d ih =>
    have hx := h x (List.mem_cons_self ..)
    have hd : ∀ y ∈ d, 0 ≤ y.val := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hp := collect7_dimProd_nonneg d hd
    simp only [List.map_cons, List.prod_cons, ih hd]
    simp only [collect7_dimProd, List.map_cons, List.prod_cons] at hp ⊢
    rw [Int.toNat_mul hx hp]


end Models1Group5.Topic9

end
end JuliaLean.Proofs.base.multidimensional
namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean JuliaLean.base.multidimensional JuliaLean.Registry
section

namespace Models1Group6.Topic9

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group6.NativePrechecked
open JuliaLean.Proofs.base.multidimensional.Models1Group6.NativePrechecked

theorem rt_convert_self {t : IntTy} (value : JInt t) :
    JuliaLean.base.int.convert t value = .ok value := by
  simp only [JuliaLean.base.int.convert, JInt.convert, dif_pos value.property]

theorem rt_native_first (range : UnitRangeFields) :
    NativePrechecked.first range = .ok (FirstFieldValue range) := by
  induction range with
  | oneToBits type range => rfl
  | unitBits type range =>
    change (do
      let value ← JuliaLean.base.range.liftJl (JuliaLean.base.int.convert type range.start)
      pure (IntegerValue.bits type value)) = .ok (.bits type range.start)
    rw [rt_convert_self]
    rfl
  | oneToBool range => rfl
  | unitBool range => rfl
  | slice indices ih =>
    simpa only [NativePrechecked.first, JuliaLean.base.indices.first_Slice,
      FirstFieldValue] using ih
  | identity indices ih =>
    simpa only [NativePrechecked.first, JuliaLean.base.indices.first_IdentityUnitRange,
      FirstFieldValue] using ih

theorem Models1G6PrecheckedUnitFirstFields_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.NativePrechecked.UnitFirstFields := by
  intro range
  simp only [NativePrechecked.unitFirst, rt_native_first]
  rfl

theorem rt_native_unit_length_ok (range : NativePartitionUnitRange) :
    ∃ value, nativePartitionUnitLength range = .ok value := by
  unfold nativePartitionUnitLength JuliaLean.base.range.length_AbstractUnitRange
  change ∃ value, (do
    let start ← JuliaLean.base.range.liftJl (JuliaLean.base.int.convert .i64 range.start)
    let stop ← JuliaLean.base.range.liftJl (JuliaLean.base.int.convert .i64 range.stop)
    if true || JuliaLean.base.int.le start stop then
      pure (JuliaLean.base.int.add (int 1) (JuliaLean.base.int.sub stop start))
    else pure (JuliaLean.base.int.zero (int 0))) = .ok value
  rw [rt_convert_self, rt_convert_self]
  exact ⟨_, rfl⟩

theorem rt_identity_first (range : UnitRangeFields) :
    FirstFieldValue (identityRange range) = FirstFieldValue range := by
  cases range <;> rfl

theorem rt_linear_axis_first (axis : LinearAxis) :
    (do NativePrechecked.first (← axes1 axis)) = .ok (LinearAxisFirst axis) := by
  cases axis with
  | oneTo range => rfl
  | unitRange range =>
    obtain ⟨value, hvalue⟩ := rt_native_unit_length_ok range
    simp only [axes1, hvalue]
    rfl
  | slice indices =>
    by_cases h : isOneTo indices = true
    · simp only [axes1, h, ite_true]
      change NativePrechecked.first indices = .ok (FirstFieldValue indices)
      exact rt_native_first indices
    · simp only [axes1, h, ite_false]
      change NativePrechecked.first (identityRange indices) = .ok (FirstFieldValue indices)
      rw [rt_native_first, rt_identity_first]
  | identity indices =>
    by_cases h : isOneTo indices = true
    · simp only [axes1, h, ite_true]
      change NativePrechecked.first indices = .ok (FirstFieldValue indices)
      exact rt_native_first indices
    · simp only [axes1, h, ite_false, Bool.false_eq_true]
      change NativePrechecked.first (.identity indices) = .ok (FirstFieldValue indices)
      simpa only [FirstFieldValue] using rt_native_first (.identity indices)

theorem rt_linear_first_value (iterator : LinearFields) :
    linearFirstValue iterator = .ok (LinearFirstReference iterator) := by
  rcases iterator with ⟨axes, arity⟩
  cases axes with
  | nil => rfl
  | cons axis tail =>
    cases tail with
    | nil => exact rt_linear_axis_first axis
    | cons axis' tail => rfl

theorem Models1G6PrecheckedLinearFirstFields_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.NativePrechecked.LinearFirstFields := by
  intro iterator
  simp only [linearFirst, rt_linear_first_value]
  rfl

theorem rt_component_first (component : NativeBounds.Component) :
    NativeBounds.componentFirst component =
      (JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBounds.ComponentEndpoints component).1 := by
  cases component <;> rfl

theorem rt_map_pure (values : List I64) :
    values.mapM (fun value => (pure value : JuliaLean.base.range.JlX I64)) = .ok values := by
  induction values with
  | nil => rfl
  | cons value tail ih =>
    simp only [List.mapM_cons, ih]
    rfl

theorem rt_cartesian_first_value (iterator : CartesianFields) :
    cartesianFirstValue iterator = .ok (iterator.ranges.map fun component =>
      (JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBounds.ComponentEndpoints component).1) := by
  unfold cartesianFirstValue cartesianTuple cartesianInner
  rw [rt_map_pure]
  congr 1
  apply List.map_congr_left
  intro component _
  exact rt_component_first component

theorem Models1G6PrecheckedCartesianFirstFields_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.NativePrechecked.CartesianFirstFields := by
  intro iterator
  simp only [cartesianFirst, rt_cartesian_first_value]
  rfl

theorem rt_ofBool_val (type : IntTy) (value : Bool) :
    (JuliaLean.base.int.ofBool type value).val = if value then 1 else 0 := by
  cases type <;> cases value <;> decide

theorem rt_remBool_val (type : IntTy) (value : Bool) :
    (JuliaLean.base.int.rem_Bool_Type type value).val = if value then 1 else 0 := by
  cases type <;> cases value <;> decide

theorem rt_binop_eq (op : {r : IntTy} → JInt r → JInt r → JInt r)
    {s t : IntTy} (x : JInt s) (y : JInt t) :
    JuliaLean.base.int.binop op x y =
      op (JuliaLean.base.int.remT (s.promote t) x)
        (JuliaLean.base.int.remT (s.promote t) y) := by
  unfold JuliaLean.base.int.binop JuliaLean.base.int.op_Integer
  split <;> rfl

theorem rt_native_successor (state : IntegerValue) :
    NativePrechecked.add state (.bits .i64 (int 1)) =
      .bits (AdditionType (ValueType state) (.bits .i64))
        (JInt.wrap (AdditionType (ValueType state) (.bits .i64))
          (ValueInteger state + 1)) := by
  cases state with
  | bits type value =>
    simp only [NativePrechecked.add, ValueType, ValueInteger, AdditionType]
    congr 1
    apply Subtype.ext
    rw [rt_binop_eq]
    change (JuliaLean.base.int.add_int _ _).val = _
    rw [JuliaLean.Proofs.base.int.add_int_val, JuliaLean.Proofs.base.int.remT_val, JuliaLean.Proofs.base.int.remT_val, int_one,
      JuliaLean.Proofs.base.int.wrapInt_add_left, JuliaLean.Proofs.base.int.wrapInt_add_right]
    rfl
  | boolean value =>
    simp only [NativePrechecked.add, ValueType, ValueInteger, AdditionType,
      JuliaLean.base.int.op_Integer]
    congr 1
    apply Subtype.ext
    change (JuliaLean.base.int.add_int _ _).val = _
    rw [JuliaLean.Proofs.base.int.add_int_val, rt_remBool_val, JuliaLean.Proofs.base.int.remT_val, int_one,
      JuliaLean.Proofs.base.int.wrapInt_add_right]
    rfl

theorem Models1G6PrecheckedLinearSuccessor_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.NativePrechecked.LinearSuccessorArithmetic := by
  intro Iterator iterator state
  simp only [linearNext, rt_native_successor]

theorem rt_toInt64_of_fit (value : IntegerValue)
    (fits : Fits (.bits .i64) (ValueInteger value)) :
    NativeSpecial.toInt64 value = .ok ⟨ValueInteger value, fits⟩ := by
  cases value with
  | bits type value =>
    change IntTy.i64.min ≤ value.val ∧ value.val ≤ IntTy.i64.max at fits
    change JuliaLean.base.range.liftJl (JInt.convert _ .i64 value.val) = _
    rw [JInt.convert, dif_pos fits]
    rfl
  | boolean value =>
    change Except.ok (JuliaLean.base.int.ofBool .i64 value) = _
    congr 1
    apply Subtype.ext
    exact rt_ofBool_val .i64 value

theorem rt_toInt64_of_not_fit (value : IntegerValue)
    (fits : ¬ Fits (.bits .i64) (ValueInteger value)) :
    ∃ name, NativeSpecial.toInt64 value = .error (.jl (.inexactError name)) ∧
      JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeSpecial.Int64FailureName
        (ValueType value) = some name := by
  cases value with
  | bits type value =>
    change ¬ (IntTy.i64.min ≤ value.val ∧ value.val ≤ IntTy.i64.max) at fits
    refine ⟨if IntTy.i64.bits = type.bits then "convert" else "trunc", ?_, ?_⟩
    · change JuliaLean.base.range.liftJl (JInt.convert _ .i64 value.val) = _
      rw [JInt.convert, dif_neg fits]
      rfl
    · cases type <;> rfl
  | boolean value =>
    exact False.elim (fits (by cases value <;> simp only [Fits, ValueInteger] <;> decide))

theorem rt_special_axis_first (axis : LinearAxis) :
    FirstFieldValue (axisRange axis) = SpecialAxisFirst axis := by
  cases axis <;> rfl

theorem rt_special_first_value {Parameter : Type} (K : Parameter) (axis : LinearAxis) :
    specialFirstValue K axis = (do
      let coordinate ← NativeSpecial.toInt64 (SpecialAxisFirst axis)
      pure (SpecialIndex.mk (int 1) coordinate)) := by
  unfold specialFirstValue
  rw [rt_native_first, rt_special_axis_first]
  cases SpecialAxisFirst axis <;> rfl

theorem Models1G6PrecheckedSpecialFirstFields_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.NativePrechecked.SpecialFirstFields := by
  intro Parameter K axis
  unfold specialFirst
  rw [rt_special_first_value]
  by_cases fits : Fits (.bits .i64) (ValueInteger (SpecialAxisFirst axis))
  · rw [rt_toInt64_of_fit _ fits]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨name, herror, _⟩ := rt_toInt64_of_not_fit _ fits
    rw [herror]
    exact fits

theorem rt_native_less (left right : IntegerValue) :
    NativeSpecial.less left right = decide (ValueInteger left < ValueInteger right) := by
  cases left with
  | bits leftType left =>
    cases right with
    | bits rightType right => exact JuliaLean.Proofs.base.int.lt_eq left right
    | boolean right =>
      simp only [NativeSpecial.less, JuliaLean.Proofs.base.int.lt_eq, rt_ofBool_val, ValueInteger]
      rfl
  | boolean left =>
    cases right with
    | bits rightType right =>
      simp only [NativeSpecial.less, JuliaLean.Proofs.base.int.lt_eq, rt_ofBool_val, ValueInteger]
      rfl
    | boolean right => cases left <;> cases right <;> decide

def rt_special_pair_spec (K left right : IntegerValue)
    (actual : JuliaLean.base.range.JlX
      (SpecialIndex IntegerValue K × SpecialIndex IntegerValue K)) : Prop :=
  match actual with
  | .ok (value, nextState) =>
      Fits (.bits .i64) (ValueInteger left) ∧
      Fits (.bits .i64) (ValueInteger right) ∧
      value.i.val = ValueInteger left ∧ value.j.val = ValueInteger right ∧
      nextState.i = value.i ∧ nextState.j = value.j
  | .error (.jl (.inexactError name)) =>
      (¬ Fits (.bits .i64) (ValueInteger left) ∧
        JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeSpecial.Int64FailureName
          (ValueType left) = some name) ∨
      (Fits (.bits .i64) (ValueInteger left) ∧
        ¬ Fits (.bits .i64) (ValueInteger right) ∧
        JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeSpecial.Int64FailureName
          (ValueType right) = some name)
  | .error _ => False

theorem rt_construct_pair_spec (K left right : IntegerValue) :
    rt_special_pair_spec K left right (do
      let index ← NativeSpecial.construct K left right
      pure (index, index)) := by
  unfold NativeSpecial.construct
  by_cases hl : Fits (.bits .i64) (ValueInteger left)
  · rw [rt_toInt64_of_fit _ hl]
    by_cases hr : Fits (.bits .i64) (ValueInteger right)
    · rw [rt_toInt64_of_fit _ hr]
      exact ⟨hl, hr, rfl, rfl, rfl, rfl⟩
    · obtain ⟨name, herror, hname⟩ := rt_toInt64_of_not_fit _ hr
      rw [herror]
      exact Or.inr ⟨hl, hr, hname⟩
  · obtain ⟨name, herror, hname⟩ := rt_toInt64_of_not_fit _ hl
    rw [herror]
    exact Or.inl ⟨hl, hname⟩

theorem Models1G6NativeSpecialSuccessor_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeSpecial.SuccessorCoordinatesAndFirstFailure := by
  intro K state
  unfold JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeSpecial.Destination
  unfold NativeSpecial.next
  rw [rt_native_less]
  by_cases h : ValueInteger state.i < ValueInteger K
  · simp only [h, ite_true, decide_true]
    rw [rt_native_successor]
    exact rt_construct_pair_spec K
      (.bits (AdditionType (ValueType state.i) (.bits .i64))
        (JInt.wrap (AdditionType (ValueType state.i) (.bits .i64))
          (ValueInteger state.i + 1))) state.j
  · simp only [h, ite_false, decide_false, Bool.false_eq_true]
    rw [rt_native_successor]
    have result := rt_construct_pair_spec K (.bits .i64 (int 1))
      (.bits (AdditionType (ValueType state.j) (.bits .i64))
        (JInt.wrap (AdditionType (ValueType state.j) (.bits .i64))
          (ValueInteger state.j + 1)))
    exact result

end Models1Group6.Topic9


namespace Models1Group6.Topic9

section NativeTupleWork

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6.NativeTupleIteration

theorem tp_length_value {Value : Type} (fields : Fields Value) :
    (int (JuliaLean.base.tuple.lengthTuple fields.items)).val =
      (fields.items.length : Int) := by
  change wrapInt .i64 (fields.items.length : Int) = (fields.items.length : Int)
  exact wrapInt_of_inRange .i64 (fields.items.length : Int)
    ⟨Int.le_trans (by decide) (Int.natCast_nonneg _), fields.lengthFits⟩

theorem tp_successor_value (position : I64) :
    (JuliaLean.base.int.add position (int 1)).val =
      wrapInt .i64 (position.val + 1) := by
  rw [JuliaLean.base.int.add, JuliaLean.Proofs.base.int.add_int_val, int_one]

theorem tp_iterate_eq {Value : Type} (fields : Fields Value) (position : I64) :
    iterateInt fields position =
      .ok (if 1 ≤ position.val then
        fields.items[(position.val - 1).toNat]?.map
          (fun value => (value, JuliaLean.base.int.add position (int 1)))
        else none) := by
  by_cases hlo : 1 ≤ position.val
  · by_cases hhi : position.val ≤ (fields.items.length : Int)
    · have hk : (position.val - 1).toNat < fields.items.length := by omega
      obtain ⟨value, hvalue⟩ : ∃ value,
          fields.items[(position.val - 1).toNat]? = some value :=
        ⟨fields.items[(position.val - 1).toNat], List.getElem?_eq_getElem hk⟩
      have hindex : (position.val - 1).toNat = position.val.toNat - 1 := by omega
      rw [hindex] at hvalue
      simp [iterateInt, JuliaLean.Proofs.base.int.le_eq, int_one, tp_length_value,
        hlo, hhi, JuliaLean.base.tuple.getindexInt, JuliaLean.base.tuple.getfield,
        hvalue, bind, Except.bind, pure, Except.pure]
    · have hk : fields.items.length ≤ (position.val - 1).toNat := by omega
      have hvalue := List.getElem?_eq_none hk
      have hindex : (position.val - 1).toNat = position.val.toNat - 1 := by omega
      rw [hindex] at hvalue
      simp [iterateInt, JuliaLean.Proofs.base.int.le_eq, int_one, tp_length_value,
        hlo, hhi, hvalue, bind, Except.bind, pure, Except.pure]
  · simp [iterateInt, JuliaLean.Proofs.base.int.le_eq, int_one, hlo,
      bind, Except.bind, pure, Except.pure]

theorem Models1G6NativeTupleFirst_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeTupleIteration.FirstIsHead := by
  intro Value fields
  rw [first, tp_iterate_eq]
  cases fields.items <;> rfl

theorem tp_native_position_outcome {Value Other : Type}
    (fields : Fields Value) (position : I64) :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeTupleIteration.PositionOutcome
      fields (State.native (Other := Other) position) (iterateInt fields position) := by
  rw [tp_iterate_eq]
  unfold JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeTupleIteration.PositionOutcome
  refine ⟨⟨_, rfl⟩, ?_, ?_⟩
  · constructor
    · intro hnone entry hentry hposition
      have hlo : 1 ≤ position.val := by omega
      have hk : (position.val - 1).toNat = entry.2 := by omega
      have hget := List.mem_zipIdx_iff_getElem?.mp hentry
      rw [if_pos hlo, hk, hget] at hnone
      cases hnone
    · intro hpositions
      by_cases hlo : 1 ≤ position.val
      · rw [if_pos hlo]
        cases hget : fields.items[(position.val - 1).toNat]? with
        | none => rfl
        | some value =>
          have hmem : (value, (position.val - 1).toNat) ∈ fields.items.zipIdx :=
            List.mk_mem_zipIdx_iff_getElem?.mpr hget
          have hposition : ((position.val - 1).toNat : Int) + 1 = position.val := by omega
          exact False.elim (hpositions (value, (position.val - 1).toNat) hmem hposition)
      · rw [if_neg hlo]
  · intro value cursor
    constructor
    · intro hresult
      by_cases hlo : 1 ≤ position.val
      · rw [if_pos hlo] at hresult
        cases hget : fields.items[(position.val - 1).toNat]? with
        | none =>
          rw [hget] at hresult
          cases hresult
        | some selected =>
          rw [hget] at hresult
          have hpair := Option.some.inj (Except.ok.inj hresult)
          have hvalue : selected = value := congrArg Prod.fst hpair
          have hcursor : JuliaLean.base.int.add position (int 1) = cursor :=
            congrArg Prod.snd hpair
          refine ⟨(position.val - 1).toNat, ?_, ?_, ?_⟩
          · rw [hget, hvalue]
          · omega
          · rw [← hcursor, tp_successor_value]
            congr 1
            omega
      · rw [if_neg hlo] at hresult
        cases hresult
    · rintro ⟨index, hget, hposition, hcursor⟩
      have hlo : 1 ≤ position.val := by omega
      have hk : (position.val - 1).toNat = index := by omega
      have hnext : JuliaLean.base.int.add position (int 1) = cursor := by
        apply Subtype.ext
        rw [tp_successor_value, hcursor]
        congr 1
        omega
      rw [if_pos hlo, hk, hget, hnext]
      rfl

theorem Models1G6NativeTupleNext_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeTupleIteration.NextMatchesPositions := by
  intro Value Other fields state
  cases state with
  | nonInt value => rfl
  | native position => exact tp_native_position_outcome fields position

end NativeTupleWork

end Models1Group6.Topic9


end
section

namespace Models1Group6.Topic9Group19
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.Proofs.base.multidimensional.Models1Group6

 theorem bit_int_val (x : Int) (h : IntTy.min .i64 ≤ x ∧ x ≤ IntTy.max .i64) :
    (int x).val = x := wrapInt_of_inRange .i64 x h

theorem bit_wrap_mod (a : Int) :
    wrapInt .i64 a % 18446744073709551616 = a % 18446744073709551616 :=
  wrapInt_emod_self .i64 a

theorem bit_wrap_add (a b : Int) :
    wrapInt .i64 (wrapInt .i64 a + wrapInt .i64 b) = wrapInt .i64 (a + b) := by
  rw [JuliaLean.Proofs.base.int.wrapInt_add_left, JuliaLean.Proofs.base.int.wrapInt_add_right]

theorem bit_wrap_mul (a b : Int) :
    wrapInt .i64 (wrapInt .i64 a * wrapInt .i64 b) = wrapInt .i64 (a * b) := by
  rw [JuliaLean.Proofs.base.int.wrapInt_mul_left, JuliaLean.Proofs.base.int.wrapInt_mul_right]

theorem bit_wrap_mul_left (a b : Int) :
    wrapInt .i64 (wrapInt .i64 a * b) = wrapInt .i64 (a * b) :=
  wrapInt_mul_left .i64 a b

theorem bit_add_val (x y : I64) :
    (JuliaLean.base.int.add x y).val = wrapInt .i64 (x.val + y.val) :=
  JuliaLean.Proofs.base.int.add_int_val x y

theorem bit_sub_val (x y : I64) :
    (JuliaLean.base.int.sub x y).val = wrapInt .i64 (x.val - y.val) :=
  sub_int_val x y

theorem bit_mul_val (x y : I64) :
    (JuliaLean.base.int.mul x y).val = wrapInt .i64 (x.val * y.val) :=
  mul_int_val x y

def bitDimension {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank) (d : Nat) : I64 :=
  ((bitArraySize B)[d]?).getD (int 1)

theorem bitDimension_value {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank) (d : Nat) :
    (bitDimension B d).val = BitDimensionValue B d := by
  unfold bitDimension bitArraySize BitDimensionValue
  split
  · cases d with
    | zero => rfl
    | succ d => rfl
  · cases B.storedDims.val[d]? <;> rfl

theorem bitSizeDim_list (sizes : List I64) (dimension : I64) (d : Nat)
    (value : dimension.val = (d : Int) + 1) :
    JuliaLean.base.abstractarray.sizeDim (fun i => .ok i)
      (fun (_ : Unit) => .ok sizes) () dimension =
      .ok ((sizes[d]?).getD (int 1)) := by
  change (if dimension.val ≤ (sizes.length : Int) then
    JuliaLean.base.abstractarray.tupleGet sizes dimension
    else .ok (JuliaLean.base.abstractarray.int 1)) = _
  rw [value]
  by_cases inside : d < sizes.length
  · have bounds : (d : Int) + 1 ≤ (sizes.length : Int) := by omega
    rw [if_pos bounds]
    unfold JuliaLean.base.abstractarray.tupleGet
    rw [value]
    have notLow : ¬ ((d : Int) + 1 < 1) := by omega
    rw [if_neg notLow]
    simp only [Int.add_sub_cancel, Int.toNat_natCast, List.getElem?_eq_getElem inside]
    rfl
  · have noBounds : ¬ ((d : Int) + 1 ≤ (sizes.length : Int)) := by omega
    rw [if_neg noBounds, List.getElem?_eq_none (by omega)]
    rfl

theorem bitSizeDim_value {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank) (d : Nat)
    (fits : (d : Int) + 1 ≤ IntTy.max .i64) :
    bitArraySizeDim B (int ((d : Int) + 1)) = .ok (bitDimension B d) := by
  have hi : (int ((d : Int) + 1)).val = (d : Int) + 1 := by
    apply bit_int_val
    have low : IntTy.min .i64 ≤ 0 := by decide
    constructor <;> omega
  exact bitSizeDim_list (bitArraySize B) (int ((d : Int) + 1)) d hi

abbrev BitLoopState := Option Bool × I64 × I64 × I64

def bitLoopStep {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank) (bounds : Bool)
    (entry : I64 × Nat) (state : BitLoopState) :
    JuliaLean.base.abstractarray.Result (ForInStep BitLoopState) := do
  match entry with
  | (next, dimension) => do
    let size ← bitArraySizeDim B (int ((dimension : Int) + 1))
    let stride := JuliaLean.base.int.mul state.2.1 size
    if bounds && !(int 1 ≤ state.2.2.2 ∧ state.2.2.2 ≤ size) then
      return .done (some false, stride, state.2.2.1, state.2.2.2)
    else
      let index := JuliaLean.base.int.add state.2.2.1
        (JuliaLean.base.int.mul (JuliaLean.base.int.sub next (int 1)) stride)
      return .yield (none, stride, index, next)

def bitRun {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank) (bounds : Bool)
    (inputs : CI) (d : Nat) (stride index previous : I64) :
    JuliaLean.base.abstractarray.Result Bool := do
  let state ← forIn (inputs.zipIdx d) (none, stride, index, previous) (bitLoopStep B bounds)
  match state.1 with
  | some result => pure result
  | none => pure (bitArrayAssignedLinear B state.2.2.1)

theorem bitRun_start {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank)
    (I0 : I64) (I : CI) (bounds : Bool) :
    bitArrayIsassigned B I0 I bounds = bitRun B bounds I 0 (int 1) I0 I0 := by
  unfold bitArrayIsassigned bitRun
  dsimp only [bitLoopStep]
  congr 1
  funext state
  cases state.1 <;> rfl

theorem bitRun_nil {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank) (bounds : Bool)
    (d : Nat) (stride index previous : I64) :
    bitRun B bounds [] d stride index previous = .ok (bitArrayAssignedLinear B index) := rfl

theorem bitForIn_cons_bind {ε S A V : Type}
    (step : A → S → Except ε (ForInStep S)) (finish : S → Except ε V)
    (head : A) (tail : List A) (state : S) :
    (forIn (head :: tail) state step >>= finish) =
      (step head state >>= fun next => match next with
        | .done final => finish final
        | .yield final => forIn tail final step >>= finish) := by
  rw [List.forIn_cons, bind_assoc]
  congr 1
  funext next
  cases next <;> simp only [pure_bind]

theorem bitLoopStep_ok {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank) (bounds : Bool)
    (next : I64) (d : Nat) (stride index previous : I64)
    (fits : (d : Int) + 1 ≤ IntTy.max .i64) :
    bitLoopStep B bounds (next, d) (none, stride, index, previous) =
      if bounds && !(int 1 ≤ previous ∧ previous ≤ bitDimension B d) then
        .ok (.done (some false, JuliaLean.base.int.mul stride (bitDimension B d), index, previous))
      else .ok (.yield (none, JuliaLean.base.int.mul stride (bitDimension B d),
        JuliaLean.base.int.add index (JuliaLean.base.int.mul (JuliaLean.base.int.sub next (int 1))
          (JuliaLean.base.int.mul stride (bitDimension B d))), next)) := by
  unfold bitLoopStep
  dsimp only
  rw [bitSizeDim_value B d fits]
  rfl

theorem bitRun_cons {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank) (bounds : Bool)
    (next : I64) (rest : CI) (d : Nat) (stride index previous : I64)
    (fits : (d : Int) + 1 ≤ IntTy.max .i64) :
    bitRun B bounds (next :: rest) d stride index previous =
      if bounds && !(int 1 ≤ previous ∧ previous ≤ bitDimension B d) then .ok false
      else bitRun B bounds rest (d + 1)
        (JuliaLean.base.int.mul stride (bitDimension B d))
        (JuliaLean.base.int.add index (JuliaLean.base.int.mul
          (JuliaLean.base.int.sub next (int 1))
          (JuliaLean.base.int.mul stride (bitDimension B d)))) next := by
  unfold bitRun
  rw [List.zipIdx_cons, bitForIn_cons_bind, bitLoopStep_ok B bounds next d stride index previous fits]
  by_cases h : (bounds && !decide (int 1 ≤ previous ∧ previous ≤ bitDimension B d)) = true
  · rw [if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h]
    rfl

def bitPrefix {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank) (d : Nat) : Int :=
  ((List.range d).map (BitDimensionValue B)).prod

def bitSuffix {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank) (d : Nat) (inputs : CI) : Int :=
  ((inputs.zipIdx d).map (fun (coordinate, dimension) =>
    (coordinate.val - 1) * bitPrefix B (dimension + 1))).sum

def bitLeading {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank)
    (d : Nat) (previous : I64) (inputs : CI) : Bool :=
  (((previous :: inputs).take inputs.length).zipIdx d).all (fun (coordinate, dimension) =>
    decide (1 ≤ coordinate.val ∧ coordinate.val ≤ BitDimensionValue B dimension))

theorem bitPrefix_succ {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank) (d : Nat) :
    bitPrefix B (d + 1) = bitPrefix B d * BitDimensionValue B d := by
  simp only [bitPrefix, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.prod_append, List.prod_cons, List.prod_nil, Int.mul_one]

theorem bitSuffix_nil {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank) (d : Nat) :
    bitSuffix B d [] = 0 := rfl

theorem bitSuffix_cons {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank)
    (d : Nat) (next : I64) (rest : CI) :
    bitSuffix B d (next :: rest) =
      (next.val - 1) * bitPrefix B (d + 1) + bitSuffix B (d + 1) rest := rfl

theorem bitLeading_nil {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank)
    (d : Nat) (previous : I64) : bitLeading B d previous [] = true := rfl

theorem bitLeading_cons {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank)
    (d : Nat) (previous next : I64) (rest : CI) :
    bitLeading B d previous (next :: rest) =
      (decide (1 ≤ previous.val ∧ previous.val ≤ BitDimensionValue B d) &&
      bitLeading B (d + 1) next rest) := rfl

theorem bit_bool_guard (ε : Type) (bounds valid leading final : Bool) :
    (if bounds && !valid then (.ok false : Except ε Bool)
      else .ok ((!bounds || leading) && final)) =
      .ok ((!bounds || (valid && leading)) && final) := by
  cases bounds <;> cases valid <;> cases leading <;> cases final <;> rfl

theorem bitRun_correct {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank) (bounds : Bool)
    (inputs : CI) (d : Nat) (stride index previous : I64) (address : Int)
    (fits : (d : Int) + inputs.length ≤ IntTy.max .i64)
    (strideValue : stride.val = wrapInt .i64 (bitPrefix B d))
    (indexValue : index.val = wrapInt .i64 address) :
    bitRun B bounds inputs d stride index previous =
      .ok ((!bounds || bitLeading B d previous inputs) &&
        decide (1 ≤ wrapInt .i64 (address + bitSuffix B d inputs) ∧
          wrapInt .i64 (address + bitSuffix B d inputs) ≤ B.len.val)) := by
  induction inputs generalizing d stride index previous address with
  | nil =>
      rw [bitRun_nil, bitLeading_nil, bitSuffix_nil, Int.add_zero]
      simp only [Bool.or_true, Bool.true_and]
      congr 1
      change decide ((int 1).val ≤ index.val ∧ index.val ≤ B.len.val) = _
      rw [int_one, indexValue]
  | cons next rest ih =>
      have fitsFirst : (d : Int) + 1 ≤ IntTy.max .i64 := by
        simp only [List.length_cons, Int.natCast_add, Int.natCast_one] at fits
        omega
      have fitsRest : ((d + 1 : Nat) : Int) + rest.length ≤ IntTy.max .i64 := by
        simp only [List.length_cons, Int.natCast_add, Int.natCast_one] at fits ⊢
        omega
      have nextStride : (JuliaLean.base.int.mul stride (bitDimension B d)).val =
          wrapInt .i64 (bitPrefix B (d + 1)) := by
        rw [bit_mul_val, strideValue, bitDimension_value, bit_wrap_mul_left, ← bitPrefix_succ]
      have nextIndex : (JuliaLean.base.int.add index (JuliaLean.base.int.mul
          (JuliaLean.base.int.sub next (int 1))
          (JuliaLean.base.int.mul stride (bitDimension B d)))).val =
          wrapInt .i64 (address + (next.val - 1) * bitPrefix B (d + 1)) := by
        rw [bit_add_val, indexValue, bit_mul_val, bit_sub_val, int_one,
          nextStride, bit_wrap_mul, bit_wrap_add]
      have recursive := ih (d + 1)
        (JuliaLean.base.int.mul stride (bitDimension B d))
        (JuliaLean.base.int.add index (JuliaLean.base.int.mul
          (JuliaLean.base.int.sub next (int 1))
          (JuliaLean.base.int.mul stride (bitDimension B d)))) next
        (address + (next.val - 1) * bitPrefix B (d + 1)) fitsRest nextStride nextIndex
      have checked : decide (int 1 ≤ previous ∧ previous ≤ bitDimension B d) =
          decide (1 ≤ previous.val ∧ previous.val ≤ BitDimensionValue B d) := by
        change decide ((int 1).val ≤ previous.val ∧ previous.val ≤ (bitDimension B d).val) = _
        rw [int_one, bitDimension_value]
      rw [bitRun_cons B bounds next rest d stride index previous fitsFirst, checked, recursive]
      rw [bitLeading_cons, bitSuffix_cons]
      simp only [Int.add_assoc]
      exact bit_bool_guard _ bounds _ _ _


theorem Models1G6BitassignedCompilerContext_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.BitAssignedCompilerContextProtocol := by
  intro rank B I0 I bounds _ fits
  rw [bitRun_start]
  have outcome := bitRun_correct B bounds I 0 (int 1) I0 I0 I0.val
    (by simpa only [Int.natCast_zero, Int.zero_add] using fits)
    rfl (wrapInt_of_inRange .i64 I0.val I0.property).symm
  exact outcome


theorem Models1G6BitassignedModularProtocol_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.BitAssignedModularProtocol := by
  intro rank B I0 I rankFits indexFits
  have outcome := Models1G6BitassignedCompilerContext_proven rank B I0 I true rankFits indexFits
  simpa only [Bool.not_true, Bool.false_or] using outcome

end Models1Group6.Topic9Group19

namespace Models1Group6.Topic9Group19
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.Proofs.base.multidimensional.Models1Group6



open JuliaLean.base.multidimensional.Models1Group6.NativeBitAssigned


theorem nb_oneTo (stop coordinate : I64) :
    JuliaLean.base.abstractarray.checkindexOneTo stop coordinate =
      JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBitAssigned.AxisAllows
        stop.val coordinate.val := by
  change decide ((wrapInt .i64 (coordinate.val - 1)) % 18446744073709551616 <
      stop.val % 18446744073709551616) = _
  rw [bit_wrap_mod]
  unfold JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBitAssigned.AxisAllows
  have hs := stop.property
  have hc := coordinate.property
  change -9223372036854775808 ≤ stop.val ∧ stop.val ≤ 9223372036854775807 at hs
  change -9223372036854775808 ≤ coordinate.val ∧ coordinate.val ≤ 9223372036854775807 at hc
  split <;> apply Bool.eq_iff_iff.mpr <;> simp only [decide_eq_true_eq] <;> omega

theorem nb_eq (x y : I64) :
    JuliaLean.base.int.eq x y = decide (x.val = y.val) :=
  JuliaLean.Proofs.base.int.eq_eq x y

theorem nb_eq_one (size : I64) :
    JuliaLean.base.int.eq size (int 1) = decide (size.val = 1) := by
  calc
    JuliaLean.base.int.eq size (int 1) = decide (size.val = (int 1).val) := nb_eq size (int 1)
    _ = decide (size.val = 1) := rfl

def nbWithin : CI → CI → Bool
  | sizes, [] => sizes.all (fun size => decide (size.val = 1))
  | [], coordinate :: coordinates => decide (coordinate.val = 1) && nbWithin [] coordinates
  | size :: sizes, coordinate :: coordinates =>
      JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBitAssigned.AxisAllows
        size.val coordinate.val && nbWithin sizes coordinates

theorem nb_remaining (sizes : CI) :
    JuliaLean.base.multidimensional.Models1Group6.NativeBounds.remainingSingleton
      (sizes.map (fun size =>
        JuliaLean.base.multidimensional.Models1Group6.NativeBounds.Axis.oneTo ⟨size⟩)) =
      .ok (sizes.all (fun size => decide (size.val = 1))) := by
  induction sizes with
  | nil => rfl
  | cons size sizes ih =>
      simp only [List.map_cons, List.all_cons,
        JuliaLean.base.multidimensional.Models1Group6.NativeBounds.remainingSingleton,
        JuliaLean.base.multidimensional.Models1Group6.NativeBounds.axisLength,
        JuliaLean.base.range.length_OneTo_bigints, Bind.bind, Except.bind,
        Pure.pure, Except.pure, nb_eq_one]
      rw [ih]
      simp only [decide_eq_true_eq]
      by_cases h : size.val = 1 <;> simp only [h, decide_true, decide_false, ite_true, ite_false,
        Bool.false_and, Bool.true_and]

theorem nb_checkTuple (sizes coordinates : CI) :
    JuliaLean.base.multidimensional.Models1Group6.NativeBounds.checkScalarTuple
      (sizes.map (fun size =>
        JuliaLean.base.multidimensional.Models1Group6.NativeBounds.Axis.oneTo ⟨size⟩)) coordinates =
      .ok (nbWithin sizes coordinates) := by
  induction coordinates generalizing sizes with
  | nil => simpa only [JuliaLean.base.multidimensional.Models1Group6.NativeBounds.checkScalarTuple, nbWithin] using nb_remaining sizes
  | cons coordinate coordinates ih =>
      cases sizes with
      | nil =>
          have h1 : JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBitAssigned.AxisAllows
              1 coordinate.val = decide (coordinate.val = 1) := by
            unfold JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBitAssigned.AxisAllows
            rw [ite_eq_left (by decide)]
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq]
            omega
          simp only [JuliaLean.base.multidimensional.Models1Group6.NativeBounds.checkScalarTuple,
            List.map_nil, List.headD_nil, List.tail_nil,
            JuliaLean.base.multidimensional.Models1Group6.NativeBounds.oneToOne,
            JuliaLean.base.multidimensional.Models1Group6.NativeBounds.checkScalar,
            nb_oneTo, int_one, h1, nbWithin]
          have ih0 := ih []
          simp only [List.map_nil] at ih0
          rw [ih0]
          cases decide (coordinate.val = 1) <;> simp only [Bool.false_eq_true, ite_false, ite_true,
            Bool.false_and, Bool.true_and] <;> rfl
      | cons size sizes =>
          simp only [JuliaLean.base.multidimensional.Models1Group6.NativeBounds.checkScalarTuple,
            List.map_cons, List.headD_cons, List.tail_cons,
            JuliaLean.base.multidimensional.Models1Group6.NativeBounds.checkScalar,
            nb_oneTo, nbWithin]
          rw [ih sizes]
          cases JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBitAssigned.AxisAllows
            size.val coordinate.val <;> simp only [Bool.false_eq_true, ite_false, ite_true,
            Bool.false_and, Bool.true_and] <;> rfl


theorem nbWithin_spec (sizes coordinates : CI) :
    nbWithin sizes coordinates =
      ((sizes.zip coordinates).all (fun pair =>
        JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBitAssigned.AxisAllows
          pair.1.val pair.2.val) &&
      (coordinates.drop sizes.length).all (fun coordinate => decide (coordinate.val = 1)) &&
      (sizes.drop coordinates.length).all (fun size => decide (size.val = 1))) := by
  induction coordinates generalizing sizes with
  | nil =>
      simp only [nbWithin, List.zip_nil_right, List.all_nil, List.drop_nil,
        List.length_nil, List.drop_zero, Bool.true_and]
  | cons coordinate coordinates ih =>
      cases sizes with
      | nil =>
          simp only [nbWithin, ih, List.zip_nil_left, List.all_nil, List.drop_nil,
            List.length_nil, List.drop_zero, List.all_cons, Bool.true_and, Bool.and_true]
      | cons size sizes =>
          simp only [nbWithin, ih, List.zip_cons_cons, List.all_cons,
            List.length_cons, List.drop_succ_cons, Bool.and_assoc]

theorem nb_shape {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank) :
    (bitArraySize B).map (·.val) = BitShapeValues B := by
  unfold bitArraySize BitShapeValues
  split <;> rfl

theorem nbWithin_fields {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank) (coordinates : CI) :
    nbWithin (bitArraySize B) coordinates =
      JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBitAssigned.CoordinatesWithin B coordinates := by
  unfold JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBitAssigned.CoordinatesWithin
  rw [← nb_shape B]
  simp only [List.zip_map_left, List.all_map, List.length_map, ← List.map_drop, Function.comp_def, Prod.map, id_eq]
  exact nbWithin_spec (bitArraySize B) coordinates

theorem nb_axes {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank) :
    JuliaLean.base.multidimensional.Models1Group6.NativeBitAssigned.axes B =
      .ok ((bitArraySize B).map (fun size => (⟨size⟩ : Axis))) := rfl

theorem nb_checkBounds {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank) (coordinates : CI) :
    checkBoundsNonSingle B coordinates = .ok
      (JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBitAssigned.CoordinatesWithin B coordinates) := by
  simp only [checkBoundsNonSingle, nb_axes, Except.mapError, Bind.bind, Except.bind,
    List.map_map, Function.comp_def]
  rw [nb_checkTuple, nbWithin_fields]


theorem nb_wrap_add_left (a b : Int) :
    wrapInt .i64 (wrapInt .i64 a + b) = wrapInt .i64 (a + b) :=
  JuliaLean.Proofs.base.int.wrapInt_add_left .i64 a b

theorem nb_wrap_add_right (a b : Int) :
    wrapInt .i64 (a + wrapInt .i64 b) = wrapInt .i64 (a + b) :=
  JuliaLean.Proofs.base.int.wrapInt_add_right .i64 a b

def nbOffsetSum : CI → CI → Int
  | _, [] => 0
  | [], coordinate :: coordinates => (coordinate.val - 1) + nbOffsetSum [] coordinates
  | size :: sizes, coordinate :: coordinates =>
      (coordinate.val - 1) + size.val * nbOffsetSum sizes coordinates

theorem nb_sub2indLoop (sizes coordinates : CI) (stride index : I64) :
    sub2indLoop (sizes.map (fun size => (⟨size⟩ : Axis))) stride index coordinates =
      .ok (int (index.val + stride.val * nbOffsetSum sizes coordinates)) := by
  induction coordinates generalizing sizes stride index with
  | nil =>
      simp only [sub2indLoop, JuliaLean.base.abstractarray.sub2indRecurseDone,
        nbOffsetSum, Int.mul_zero, Int.add_zero]
      congr 1
      exact (Subtype.ext (wrapInt_of_inRange _ _ index.property)).symm
  | cons coordinate coordinates ih =>
      cases sizes with
      | nil =>
          have hrec := ih [] stride
            (JuliaLean.base.int.add index
              (JuliaLean.base.int.mul (JuliaLean.base.int.sub coordinate (int 1)) stride))
          simp only [List.map_nil] at hrec
          simp only [List.map_nil, sub2indLoop, JuliaLean.base.abstractarray.sub2indRecurseEmpty,
            Bind.bind, Except.bind]
          change sub2indLoop [] stride
            (JuliaLean.base.int.add index (JuliaLean.base.int.mul
              (JuliaLean.base.int.sub coordinate (int 1)) stride)) coordinates = _
          rw [hrec]
          congr 1
          apply Subtype.ext
          change wrapInt .i64 _ = wrapInt .i64 _
          simp only [bit_add_val, bit_mul_val, bit_sub_val, int_one, nbOffsetSum]
          rw [bit_wrap_mul_left, nb_wrap_add_right, nb_wrap_add_left]
          congr 1
          simp only [Int.mul_add, Int.add_assoc, Int.mul_comm]
      | cons size sizes =>
          have hrec := ih sizes (JuliaLean.base.int.mul stride size)
            (JuliaLean.base.int.add index
              (JuliaLean.base.int.mul (JuliaLean.base.int.sub coordinate (int 1)) stride))
          simp only [List.map_cons, sub2indLoop, JuliaLean.base.abstractarray.sub2indRecurse,
            nextStride, JuliaLean.base.abstractarray.nextLRange,
            JuliaLean.base.range.length_OneTo_bigints, offset,
            JuliaLean.base.abstractarray.offsetinRange, JuliaLean.base.range.first_OneTo,
            Bind.bind, Except.bind]
          rw [hrec]
          congr 1
          apply Subtype.ext
          change wrapInt .i64 _ = wrapInt .i64 _
          simp only [bit_add_val, bit_mul_val, bit_sub_val, int_one, nbOffsetSum]
          rw [bit_wrap_mul_left, nb_wrap_add_right]
          rw [← nb_wrap_add_right
            (wrapInt .i64 (index.val + (coordinate.val - 1) * stride.val))
            (wrapInt .i64 (stride.val * size.val) * nbOffsetSum sizes coordinates),
            bit_wrap_mul_left, bit_wrap_add]
          congr 1
          simp only [Int.mul_add, Int.add_assoc, Int.mul_comm, Int.mul_assoc]

theorem nb_weight_factor (pairs : List (I64 × Nat)) (sizes : List Int) (s : Int) :
    (pairs.map (fun pair => (pair.1.val - 1) * (s * (sizes.take pair.2).prod))).sum =
      s * (pairs.map (fun pair => (pair.1.val - 1) * (sizes.take pair.2).prod)).sum := by
  induction pairs with
  | nil => simp only [List.map_nil, List.sum_nil, Int.mul_zero]
  | cons pair pairs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, Int.mul_add]
      congr 1
      simp only [Int.mul_assoc, Int.mul_comm]

theorem nbOffsetSum_formula (sizes coordinates : CI) :
    nbOffsetSum sizes coordinates =
      (coordinates.zipIdx.map (fun pair =>
        (pair.1.val - 1) * ((sizes.map (·.val)).take pair.2).prod)).sum := by
  induction coordinates generalizing sizes with
  | nil => rfl
  | cons coordinate coordinates ih =>
      cases sizes with
      | nil =>
          simp only [nbOffsetSum, List.map_nil, List.zipIdx_cons, List.map_cons,
            List.sum_cons, List.take_nil, List.prod_nil, Int.mul_one, ih]
          rw [List.zipIdx_succ]
          simp only [List.map_map, Function.comp_def]
      | cons size sizes =>
          simp only [nbOffsetSum, List.map_cons, List.zipIdx_cons, List.sum_cons,
            List.take_zero, List.prod_nil, Int.mul_one, ih]
          rw [List.zipIdx_succ]
          simp only [List.map_map, Function.comp_def, List.take_succ_cons, List.prod_cons]
          rw [nb_weight_factor]


theorem nb_sub2ind_dispatch (sizes : CI) (first second : I64) (rest : CI) :
    sub2ind (sizes.map (fun size => (⟨size⟩ : Axis))) (first :: second :: rest) =
      sub2indLoop (sizes.map (fun size => (⟨size⟩ : Axis))) (int 1) (int 1)
        (first :: second :: rest) := by
  cases sizes with
  | nil => rfl
  | cons size sizes => cases sizes <;> rfl

theorem nb_sub2ind_many (sizes : CI) (first second : I64) (rest : CI) :
    sub2ind (sizes.map (fun size => (⟨size⟩ : Axis))) (first :: second :: rest) =
      .ok (int (1 + nbOffsetSum sizes (first :: second :: rest))) := by
  rw [nb_sub2ind_dispatch, nb_sub2indLoop]
  simp only [int_one, Int.one_mul]

theorem nb_emptyLinear {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank) :
    emptyLinearIndex B = .ok (int 1) := by
  simp only [emptyLinearIndex, JuliaLean.base.abstractarray.toLinearEmpty, nb_axes,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  split <;> rfl

theorem nb_toLinear {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank)
    (input : JuliaLean.base.multidimensional.Models1Group6.NativeBitAssigned.NonSingleIndices) :
    toLinearIndex B input.coordinates = .ok (int
      (JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBitAssigned.LinearAddress
        B input.coordinates)) := by
  cases input with
  | empty => exact nb_emptyLinear B
  | multiple first second rest =>
      simp only [NonSingleIndices.coordinates, toLinearIndex,
        JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBitAssigned.LinearAddress]
      by_cases hr : rank = 1
      · rw [ite_eq_left hr, ite_eq_left hr]
        change (Except.ok first : JuliaLean.base.abstractarray.Result I64) = .ok (int first.val)
        congr 1
        exact (Subtype.ext (wrapInt_of_inRange _ _ first.property)).symm
      · rw [ite_eq_right hr, ite_eq_right hr]
        simp only [JuliaLean.base.abstractarray.toLinearMany,
          JuliaLean.base.abstractarray.sub2indArray, nb_axes, Bind.bind, Except.bind]
        rw [nb_sub2ind_many, nbOffsetSum_formula, nb_shape]

theorem nb_scalar {rank : Nat}
    (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank) (index : Int) :
    bitArrayAssignedLinear B (int index) =
      decide (1 ≤ wrapInt .i64 index ∧ wrapInt .i64 index ≤ B.len.val) := rfl


theorem Models1G6NativeBitassignedIntegerBranch_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBitAssigned.IntegerBranchProtocol := by
  intro rank B input boundsChecks _ _
  have hlinear := nb_toLinear B input
  have hbounds := nb_checkBounds B input.coordinates
  cases input with
  | empty =>
      cases boundsChecks <;>
        simp only [integersNonSingle, NonSingleIndices.coordinates,
          JuliaLean.base.indices.to_indices_A_Tuple0,
          Bool.false_eq_true, ite_false, ite_true] at hlinear hbounds ⊢
      · rw [hlinear]
        simp only [Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure,
          nb_scalar, Bool.not_false, Bool.true_or, Bool.true_and]
        rfl
      · rw [hbounds]
        simp only [Bind.bind, Except.bind, Bool.not_true, Bool.false_or]
        cases JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBitAssigned.CoordinatesWithin B [] <;>
          simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
            Bool.false_and, Bool.true_and]
        · rfl
        · rw [hlinear]
          simp only [Except.mapError, Pure.pure, Except.pure, nb_scalar]
          rfl
  | multiple first second rest =>
      cases boundsChecks <;>
        simp only [integersNonSingle, NonSingleIndices.coordinates,
          JuliaLean.base.indices.to_indices_A_Ints,
          Bool.false_eq_true, ite_false, ite_true] at hlinear hbounds ⊢
      · rw [hlinear]
        simp only [Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure,
          nb_scalar, Bool.not_false, Bool.true_or, Bool.true_and]
        rfl
      · rw [hbounds]
        simp only [Bind.bind, Except.bind, Bool.not_true, Bool.false_or]
        cases JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBitAssigned.CoordinatesWithin
          B (first :: second :: rest) <;>
          simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
            Bool.false_and, Bool.true_and]
        · rfl
        · rw [hlinear]
          simp only [Except.mapError, Pure.pure, Except.pure, nb_scalar]
          rfl

private theorem hw1_i64 : wrapInt .i64 1 = 1 :=
  wrapInt_of_inRange .i64 1 (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits])

theorem nativeBitassignedCartesian_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBitAssigned.CartesianProtocol := by
  intro rank B indices boundsChecks hrank hind
  unfold JuliaLean.base.multidimensional.Models1Group6.NativeBitAssigned.cartesian
    JuliaLean.base.multidimensional.Models1Group6.NativeBitAssigned.tupleDispatch
    cartesianToTuple JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBitAssigned.CartesianOutcome
  cases indices with
  | nil =>
      have h := Models1G6NativeBitassignedIntegerBranch_proven
        rank B .empty boundsChecks hrank hind
      rw [h]
      simp only [NonSingleIndices.coordinates,
        JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBitAssigned.LinearAddress,
        hw1_i64, Int.le_refl, true_and]
  | cons first rest =>
      cases rest with
      | nil =>
          dsimp only
          unfold bitArrayAssignedLinear
            JuliaLean.Proofs.base.multidimensional.Models1Group6.BitLeadingCoordinatesWithin
            JuliaLean.Proofs.base.multidimensional.Models1Group6.BitExactLinearIndex
          change Except.ok (decide ((int 1).val ≤ first.val ∧ first.val ≤ B.len.val)) = _
          simp only [List.length_nil, List.take_zero, List.zipIdx_nil, List.all_nil, List.map_nil,
            List.sum_nil, Int.add_zero, Bool.or_true, Bool.true_and]
          rw [int_one, wrapInt_of_inRange .i64 first.val first.property]
      | cons second tail =>
          have h := Models1G6BitassignedCompilerContext_proven
            rank B first (second :: tail) boundsChecks hrank
            (by simp only [List.length_cons] at hind ⊢; omega)
          dsimp only
          rw [h]
          rfl

end Models1Group6.Topic9Group19

end
end JuliaLean.Proofs.base.multidimensional


namespace JuliaLean.Proofs.base.multidimensional.Models2Group3
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models2Group3

/-- Actual Julia tuple arity, without restricting coordinate magnitudes. -/
def TupleArity {α : Type} (xs : List α) : Prop :=
  (xs.length : Int) ≤ IntTy.max .i64

/-- Nontermination, return, and throw are distinct. State survives exceptions. -/
abbrev ConstructorObservationM (Extra S : Type) :=
  ExceptT (Sum Error Extra) (StateT S Option)

/-- The model's built-in Error exceptions inject into the left alternative;
custom operations may throw arbitrary Extra values through the right one.
Catching a built-in error never intercepts a custom thrown value. -/
local instance constructorObservationError {Extra S : Type} :
    MonadExceptOf Error (ConstructorObservationM Extra S) where
  throw error := ExceptT.mk fun state => some (.error (.inl error), state)
  tryCatch action handler := ExceptT.mk fun state =>
    match action.run state with
    | none => none
    | some (.ok value, state') => some (.ok value, state')
    | some (.error (.inl error), state') => (handler error).run state'
    | some (.error (.inr error), state') => some (.error (.inr error), state')

/-- Specification observations of reached dispatch/memory calls. The original
arguments and actual returns are retained, with no correctness laws. -/
inductive ConstructorEvent (Extra B P C O : Type) where
  | custom (value : C) (result : Except (Sum Error Extra) (Sum I64 O))
  | size (reference : B) (result : Except (Sum Error Extra) (JInt .i32))
  | data (reference : B) (result : Except (Sum Error Extra) P)
  | limb (pointer : P) (result : Except (Sum Error Extra) (JInt .u64))
  | tupleConvert (xs : List (MixedInteger B C))
      (result : Except (Sum Error Extra) (Sum (List (Sum I64 O)) O))
  | innerConstructor (rank : I64) (xs : List (MixedInteger B C)) (result : Except (Sum Error Extra) (Sum CI O))
  | tupleConstructor (xs : List (MixedInteger B C)) (result : Except (Sum Error Extra) (Sum CI O))

/-- Before/after state snapshots and a call event, used only in specifications. -/
abbrev ConstructorRecord (Extra S B P C O : Type) := S × S × ConstructorEvent Extra B P C O

/-- Instrument an arbitrary action without changing its return, exception,
or mutation. Nontermination has no completed call observation. -/
def observeConstructorAction {Extra S Event α : Type}
    (action : ConstructorObservationM Extra S α) (event : Except (Sum Error Extra) α → Event) :
    ConstructorObservationM Extra (S × List (S × S × Event)) α :=
  ExceptT.mk fun (state, events) =>
    match action.run state with
    | none => none
    | some (result, state') =>
        some (result, (state', events ++ [(state, state', event result)]))


theorem observeConstructorAction_run {Extra S Event A : Type}
    (action : Models2Group3.ConstructorObservationM Extra S A)
    (event : Except (Sum Error Extra) A → Event)
    (state : S) (events : List (S × S × Event)) :
    (Models2Group3.observeConstructorAction action event).run (state, events) =
      match action.run state with
      | none => none
      | some (result, state') =>
          some (result, (state', events ++ [(state, state', event result)])) := rfl

theorem observeConstructorAction_bind_run {Extra S Event A B : Type}
    (action : Models2Group3.ConstructorObservationM Extra S A)
    (event : Except (Sum Error Extra) A → Event)
    (next : A → Models2Group3.ConstructorObservationM Extra (S × List (S × S × Event)) B)
    (state : S) (events : List (S × S × Event)) :
    (Bind.bind (Models2Group3.observeConstructorAction action event) next).run (state, events) =
      match action.run state with
      | none => none
      | some (.error err, state') =>
          some (.error err, (state', events ++ [(state, state', event (.error err))]))
      | some (.ok val, state') =>
          (next val).run (state', events ++ [(state, state', event (.ok val))]) := by
  simp only [Models2Group3.observeConstructorAction, ExceptT.run, ExceptT.mk, Bind.bind,
    ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind]
  cases action state with
  | none => rfl
  | some p => rcases p with ⟨res, s'⟩; cases res <;> rfl

theorem wrapInt_sub_self_mod (z : Int) :
    (wrapInt .i64 z - z) % (2 ^ 64 : Int) = 0 := by
  have h := Models1Group5.Topic9.scalar7_wrap_mod z
  omega

theorem tupleMapDispatch_ok {E A B NotTuple : Type}
    (ops : Models2Group3.TupleMapOps (Except E) A B NotTuple) (g : A → B)
    (hsel : ∀ f xs, ops.selected f xs = none)
    (values : List A) (h : ∀ x ∈ values, ops.element x = .ok (g x)) :
    JuliaLean.base.multidimensional.Models2Group3.tupleMapDispatch ops values =
      .ok (.inl (values.map g)) := by
  induction values with
  | nil =>
      rw [JuliaLean.base.multidimensional.Models2Group3.tupleMapDispatch.eq_def]
      rfl
  | cons a rest ih =>
      rw [JuliaLean.base.multidimensional.Models2Group3.tupleMapDispatch.eq_def]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hsel]
      by_cases h32 : 32 ≤ (a :: rest).length
      · simp only [h32, ↓reduceIte]
        rw [Models1Group5.Topic9.ctor7_mapM_ok ops.element g (a :: rest) h]
        rfl
      · simp only [h32, ↓reduceIte]
        have ha := h a List.mem_cons_self
        cases rest with
        | nil => simp [ha, Bind.bind, Except.bind, Pure.pure, Except.pure]
        | cons b rest1 =>
            have hb := h b (List.mem_cons_of_mem a List.mem_cons_self)
            cases rest1 with
            | nil => simp [ha, hb, Bind.bind, Except.bind, Pure.pure, Except.pure]
            | cons c rest2 =>
                have hc := h c (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
                cases rest2 with
                | nil => simp [ha, hc, hb, Bind.bind, Except.bind, Pure.pure, Except.pure]
                | cons d rest3 =>
                    have hih := ih (fun y hy => h y (List.mem_cons_of_mem a hy))
                    simp [ha, hih, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Instrument only genuinely selected calls; default Base paths stay closed.
All calls share one arbitrary state, preserving custom/BigInt aliasing. -/
def observeConstructorOps {Extra S B P C O : Type}
    (ops : ConstructorOps (ConstructorObservationM Extra S) B P C O) :
    ConstructorOps (ConstructorObservationM Extra (S × List (ConstructorRecord Extra S B P C O)))
      B P C O where
  bigReads := {
    readSize := fun ref => observeConstructorAction (ops.bigReads.readSize ref) (.size ref)
    readData := fun ref => observeConstructorAction (ops.bigReads.readData ref) (.data ref)
    loadLimb := fun ptr => observeConstructorAction (ops.bigReads.loadLimb ptr) (.limb ptr) }
  customConvert := fun value =>
    observeConstructorAction (ops.customConvert value) (.custom value)
  tupleConvert := fun xs => (ops.tupleConvert xs).map fun action =>
    observeConstructorAction action (.tupleConvert xs)
  innerConstructor := fun rank xs => (ops.innerConstructor rank xs).map fun action =>
    observeConstructorAction action (.innerConstructor rank xs)
  tupleConstructor := fun xs => (ops.tupleConstructor xs).map fun action =>
    observeConstructorAction action (.tupleConstructor xs)

def constructorCustomInputs {B C : Type} (xs : List (MixedInteger B C)) : List C :=
  xs.filterMap fun x => match x with
    | .custom value => some value
    | _ => none

def constructorCustomCalls {Extra B P C O : Type}
    (events : List (ConstructorEvent Extra B P C O)) : List C :=
  events.filterMap fun event => match event with
    | .custom value _ => some value
    | _ => none

def constructorCustomResults {Extra B P C O : Type}
    (events : List (ConstructorEvent Extra B P C O)) : List (Except (Sum Error Extra) (Sum I64 O)) :=
  events.filterMap fun event => match event with
    | .custom _ result => some result
    | _ => none

def constructorEventError {Extra B P C O : Type} : ConstructorEvent Extra B P C O → Option (Sum Error Extra)
  | .custom _ (.error error) => some error
  | .size _ (.error error) => some error
  | .data _ (.error error) => some error
  | .limb _ (.error error) => some error
  | .tupleConvert _ (.error error) => some error
  | .innerConstructor _ _ (.error error) => some error
  | .tupleConstructor _ (.error error) => some error
  | _ => none

def constructorWrongReturn {Extra B P C O : Type} : ConstructorEvent Extra B P C O → Prop
  | .custom _ (.ok (.inr _)) => True
  | _ => False

def constructorExtension {Extra B P C O : Type} : ConstructorEvent Extra B P C O → Bool
  | .innerConstructor _ _ _ => true
  | .tupleConstructor _ _ => true
  | _ => false

def tupleConversionExtension {Extra B P C O : Type} : ConstructorEvent Extra B P C O → Bool
  | .tupleConvert _ _ => true
  | _ => false

/-- Independent state discipline: no caller mutation surrounds the reached
interface calls, including when the final result is an exception. -/
def ConstructorStateThread {S Event : Type} (initial final : S)
    (records : List (S × S × Event)) : Prop :=
  (match records.head? with
   | none => final = initial
   | some record => record.1 = initial) ∧
  (∀ (record : S × S × Event), records.getLast? = some record → final = record.2.1) ∧
  (∀ (k : Nat) (left right : S × S × Event),
    records[k]? = some left → records[k + 1]? = some right →
    left.2.1 = right.1)

/-- Coordinate preservation by the closed Base constructor path, expressed
positionally rather than by reproducing a conversion algorithm. -/
def ConstructorCoordinates {Extra B P C O : Type} (xs : List (MixedInteger B C))
    (events : List (ConstructorEvent Extra B P C O)) (index : CI) : Prop :=
  index.length = xs.length ∧
  (∀ (k : Nat) (ty : IntTy) (value : JInt ty), xs[k]? = some (.bits ty value) →
    ∃ stored : I64, index[k]? = some stored ∧ stored.val = value.val) ∧
  (∀ (k : Nat) (value : Bool), xs[k]? = some (.bool value) →
    ∃ stored : I64, index[k]? = some stored ∧ stored.val = (if value then 1 else 0)) ∧
  (∀ (k : Nat) (value : C), xs[k]? = some (.custom value) →
    ∃ stored : I64, index[k]? = some stored ∧
      (constructorCustomResults events)[(constructorCustomInputs (xs.take k)).length]? =
        some (.ok (.inl stored)))

/-- Selected constructors receive the original tuple and inferred rank once.
Their possibly non-Cartesian returns are preserved. -/
def ConstructorExtensionObservation {Extra B P C O : Type}
    (xs : List (MixedInteger B C)) (result : Except (Sum Error Extra) (Sum CI O))
    (events : List (ConstructorEvent Extra B P C O)) : Prop :=
  ∀ event ∈ events, match event with
    | .innerConstructor rank actual returned =>
        rank.val = (xs.length : Int) ∧ actual = xs ∧ events = [event] ∧ result = returned
    | .tupleConstructor actual returned =>
        actual = xs ∧ events = [event] ∧ result = returned
    | _ => True

/-- Stored-field type invariant after selected whole-tuple conversion.
Correct native tuples of the required rank are retained exactly. -/
def TupleConversionObservation {Extra B P C O : Type}
    (xs : List (MixedInteger B C)) (result : Except (Sum Error Extra) (Sum CI O))
    (events : List (ConstructorEvent Extra B P C O)) : Prop :=
  ∀ event ∈ events, match event with
    | .tupleConvert actual returned =>
        actual = xs ∧ events = [event] ∧
        match returned with
        | .error error => result = .error error
        | .ok (.inr _) => result = .error (.inl .typeError)
        | .ok (.inl fields) =>
          match result with
          | .ok (.inl index) =>
              index.length = xs.length ∧ fields.length = index.length ∧
              ∀ (k : Nat) (value : I64),
                fields[k]? = some (.inl value) ↔ index[k]? = some value
          | .error (.inl .typeError) =>
              fields.length ≠ xs.length ∨ ∃ value : O, Sum.inr value ∈ fields
          | _ => False
    | _ => True

/-- Native coordinate representability, stated mathematically. -/
def NativeCoordinateFits (value : Int) : Prop :=
  IntTy.min .i64 ≤ value ∧ value ≤ IntTy.max .i64

/-- Full-domain observation invariant. User scalar conversions form a
source-order prefix, and every reached interface exception remains the final
exception. State is threaded across effects, including failure. The closed
Base path preserves rank and positions and rejects wrong-type fields only
after conversions. Selected constructor and tuple-conversion paths retain
their separate invariants. No callee-correctness law is assumed. -/
def ConstructorObservation {Extra S B P C O : Type}
    (xs : List (MixedInteger B C)) (initial : S)
    (outcome : Option (Except (Sum Error Extra) (Sum CI O) × (S × List (ConstructorRecord Extra S B P C O)))) : Prop :=
  match outcome with
  | none => True
  | some (result, (final, records)) =>
      let events := records.map (fun record => record.2.2)
      ConstructorStateThread initial final records ∧
      (∃ remaining, constructorCustomCalls events ++ remaining = constructorCustomInputs xs) ∧
      (∀ (k : Nat) (event : ConstructorEvent Extra B P C O), events[k]? = some event →
        ∀ error : Sum Error Extra, constructorEventError event = some error →
          k + 1 = events.length ∧ result = .error error) ∧
      ConstructorExtensionObservation xs result events ∧
      TupleConversionObservation xs result events ∧
      ((∀ event ∈ events, constructorExtension event = false) →
        (match result with
         | .ok (.inl index) => index.length = xs.length
         | .ok (.inr _) => False
         | .error _ => True) ∧
        ((∀ event ∈ events, tupleConversionExtension event = false) →
          (match result with
           | .ok (.inl index) =>
               ConstructorCoordinates xs events index ∧
               constructorCustomCalls events = constructorCustomInputs xs ∧
               (∀ event ∈ events,
                 constructorEventError event = none ∧ ¬constructorWrongReturn event)
           | .ok (.inr _) => False
           | .error _ => True) ∧
          (result = .error (.inl .typeError) →
            (∀ event ∈ events, constructorEventError event = none) →
            constructorCustomCalls events = constructorCustomInputs xs ∧
            (∃ event ∈ events, constructorWrongReturn event) ∧
            (∀ (ty : IntTy) (value : JInt ty), MixedInteger.bits ty value ∈ xs →
              NativeCoordinateFits value.val))))

/-- All four integer constructors: arbitrary user scalar/tuple conversion,
selected constructor dispatch, mutable BigInt aliases, arbitrary thrown values, and
nontermination are admitted without callee laws. Only actual tuple arity is
a precondition. Observations specify positions, mutation, failure, and type
invariants independently of the model's traversal.
Source: base/multidimensional.jl:75-82; base/essentials.jl:653-667;
doc/src/manual/arrays.md:800-820;
doc/src/manual/conversion-and-promotion.md:102-110,147-155. -/
def IntegerConstructorObservations : Prop :=
  ∀ (Extra S B P C O : Type)
    (ops : ConstructorOps (ConstructorObservationM Extra S) B P C O)
    (xs : List (MixedInteger B C)) (state : S), TupleArity xs →
    let observed := observeConstructorOps ops
    let inner : ConstructorObservationM Extra
        (S × List (ConstructorRecord Extra S B P C O)) (Sum CI O) := do
      return .inl (← constructorInner observed xs)
    ConstructorObservation xs state (inner.run (state, [])) ∧
    ConstructorObservation xs state ((constructorTuple observed xs).run (state, [])) ∧
    ConstructorObservation xs state ((constructorVarargs observed xs).run (state, [])) ∧
    ConstructorObservation xs state ((constructorSizedVarargs observed xs).run (state, []))

private theorem integerConstructorSelectedObservation {Extra S B P C O : Type}
    (xs : List (MixedInteger B C)) (initial : S)
    (action : ConstructorObservationM Extra S (Sum CI O))
    (event : Except (Sum Error Extra) (Sum CI O) → ConstructorEvent Extra B P C O)
    (selected : ∀ reply, event reply = .tupleConstructor xs reply ∨
      ∃ rank, rank.val = (xs.length : Int) ∧ event reply = .innerConstructor rank xs reply) :
    ConstructorObservation xs initial ((observeConstructorAction action event).run (initial, [])) := by
  rw [observeConstructorAction_run]
  cases action.run initial with
  | none => trivial
  | some pair =>
      obtain ⟨reply, final⟩ := pair
      rcases selected reply with tuple | ⟨rank, rankEq, inner⟩
      all_goals
        simp only [ConstructorObservation, List.nil_append, List.map_cons, List.map_nil, *]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · refine ⟨rfl, ?_, ?_⟩
          · intro record found
            cases found
            rfl
          · intro k left right found later
            cases k <;> simp at later
        · exact ⟨constructorCustomInputs xs, rfl⟩
        · intro k reached found
          cases k with
          | zero =>
              cases found
              cases reply <;> simp [constructorEventError]
          | succ k => simp at found
        · simp [ConstructorExtensionObservation, *]
        · simp [TupleConversionObservation]
        · intro noExtension
          have impossible := noExtension _ (List.mem_cons_self)
          cases impossible

theorem integerConstructorSelectedTuple {Extra S B P C O : Type}
    (ops : ConstructorOps (ConstructorObservationM Extra S) B P C O)
    (xs : List (MixedInteger B C)) (initial : S)
    (action : ConstructorObservationM Extra S (Sum CI O))
    (custom : hasCustomInteger xs = true) (selected : ops.tupleConstructor xs = some action) :
    ConstructorObservation xs initial
      ((constructorVarargs (observeConstructorOps ops) xs).run (initial, [])) := by
  unfold constructorVarargs
  simp only [custom, if_true, observeConstructorOps, selected, Option.map_some]
  exact integerConstructorSelectedObservation xs initial action _ (fun _ => Or.inl rfl)

theorem integerConstructorSelectedInner {Extra S B P C O : Type}
    (ops : ConstructorOps (ConstructorObservationM Extra S) B P C O)
    (xs : List (MixedInteger B C)) (initial : S)
    (action : ConstructorObservationM Extra S (Sum CI O)) (arity : TupleArity xs)
    (custom : hasCustomInteger xs = true)
    (selected : ops.innerConstructor (int xs.length) xs = some action) :
    ConstructorObservation xs initial
      ((constructorTuple (observeConstructorOps ops) xs).run (initial, [])) ∧
    ConstructorObservation xs initial
      ((constructorSizedVarargs (observeConstructorOps ops) xs).run (initial, [])) := by
  have rank : (int (xs.length : Int) : I64).val = xs.length := by
    change wrapInt .i64 (xs.length : Int) = xs.length
    exact wrapInt_of_inRange .i64 _ ⟨Int.le_trans (by decide) (Int.natCast_nonneg _), arity⟩
  have done := integerConstructorSelectedObservation (P := P) xs initial action
    (.innerConstructor (int xs.length) xs) (fun _ => Or.inr ⟨_, rank, rfl⟩)
  constructor <;>
    simp only [constructorTuple, constructorSizedVarargs, custom, if_true,
      observeConstructorOps, selected, Option.map_some] <;> exact done

private theorem integerConstructorNativeFields {O : Type} (fields : List (Sum I64 O)) :
    (∀ native, nativeFields fields = some native → fields = native.map Sum.inl) ∧
    (nativeFields fields = none → ∃ value, Sum.inr value ∈ fields) := by
  induction fields with
  | nil =>
      refine ⟨?_, ?_⟩
      · intro _ projected
        cases projected
        rfl
      · intro failed
        cases failed
  | cons field tail ih =>
      cases field with
      | inr value =>
          refine ⟨?_, fun _ => ⟨value, List.mem_cons_self⟩⟩
          intro _ projected
          cases projected
      | inl value =>
          cases h : nativeFields tail with
          | none =>
              obtain ⟨other, member⟩ := ih.2 h
              refine ⟨?_, fun _ => ⟨other, List.mem_cons_of_mem _ member⟩⟩
              intro _ projected
              simp [nativeFields, h] at projected
          | some rest =>
              refine ⟨?_, ?_⟩
              · intro fields projected
                simp only [nativeFields, h, Option.map_some, Option.some.injEq] at projected
                subst fields
                simp only [List.map_cons, ih.1 rest h]
              · intro failed
                simp [nativeFields, h] at failed

private theorem integerConstructorThrowBind {Extra S A B : Type} (error : Error)
    (next : A → ConstructorObservationM Extra S B) :
    ((throwThe Error error : ConstructorObservationM Extra S A) >>= next) =
      throwThe Error error := rfl

private theorem integerConstructorThrowRun {Extra S A : Type} (error : Error) (state : S) :
    (throwThe Error error : ConstructorObservationM Extra S A).run state =
      some (.error (.inl error), state) := rfl

theorem integerConstructorSelectedConversion {Extra S B P C O : Type}
    (xs : List (MixedInteger B C)) (initial : S)
    (ops : ConstructorOps (ConstructorObservationM Extra S) B P C O)
    (action : ConstructorObservationM Extra S (Sum (List (Sum I64 O)) O))
    (custom : hasCustomInteger xs = true) (selected : ops.tupleConvert xs = some action) :
    ConstructorObservation xs initial
      (((do return .inl (← constructorInner (observeConstructorOps ops) xs)) :
        ConstructorObservationM Extra (S × List (ConstructorRecord Extra S B P C O)) (Sum CI O)).run
        (initial, [])) := by
  unfold constructorInner
  simp only [observeConstructorOps, custom, if_true, selected, Option.map_some, bind_assoc]
  rw [observeConstructorAction_bind_run]
  cases action.run initial with
  | none => trivial
  | some pair =>
      obtain ⟨reply, final⟩ := pair
      rcases reply with error | reply
      · simp [ConstructorObservation, ConstructorStateThread, ConstructorExtensionObservation,
          TupleConversionObservation, constructorCustomCalls, constructorEventError,
          constructorExtension, tupleConversionExtension, List.getElem?_cons]
      · rcases reply with fields | value
        · simp only [List.nil_append, pure_bind]
          by_cases same : fields.length = xs.length
          · have equal : (fields.length != xs.length) = false := by simp [same]
            simp only [equal, Bool.false_eq_true, if_false]
            cases projected : nativeFields fields with
            | none =>
                have other := (integerConstructorNativeFields fields).2 projected
                change ConstructorObservation xs initial (some (.error (.inl Error.typeError),
                  (final, [(initial, final, .tupleConvert xs (.ok (.inl fields)))])))
                simp [ConstructorObservation, ConstructorStateThread, ConstructorExtensionObservation,
                  TupleConversionObservation, constructorCustomCalls, constructorEventError,
                  constructorExtension, tupleConversionExtension, integerConstructorThrowBind,
                  integerConstructorThrowRun, List.getElem?_cons, projected, other]
            | some contents =>
                have shape := (integerConstructorNativeFields fields).1 contents projected
                have rank : contents.length = xs.length := by simpa only [shape, List.length_map] using same
                change ConstructorObservation xs initial (some (.ok (.inl contents),
                  (final, [(initial, final, .tupleConvert xs (.ok (.inl fields)))])))
                simp [ConstructorObservation, ConstructorStateThread, ConstructorExtensionObservation,
                  TupleConversionObservation, constructorCustomCalls, constructorEventError,
                  constructorExtension, tupleConversionExtension, List.getElem?_cons, projected,
                  rank, shape, List.getElem?_map, ExceptT.run, StateT.pure]
          · have wrong : (fields.length != xs.length) = true := by simpa using same
            simp only [wrong, if_true]
            change ConstructorObservation xs initial (some (.error (.inl Error.typeError),
              (final, [(initial, final, .tupleConvert xs (.ok (.inl fields)))])))
            simp [ConstructorObservation, ConstructorStateThread, ConstructorExtensionObservation,
              TupleConversionObservation, constructorCustomCalls, constructorEventError,
              constructorExtension, tupleConversionExtension, List.getElem?_cons, wrong,
              integerConstructorThrowBind, integerConstructorThrowRun, same]
        · change ConstructorObservation xs initial (some (.error (.inl Error.typeError),
            (final, [(initial, final, .tupleConvert xs (.ok (.inr value)))])))
          simp [ConstructorObservation, ConstructorStateThread, ConstructorExtensionObservation,
            TupleConversionObservation, constructorCustomCalls, constructorEventError,
            constructorExtension, tupleConversionExtension, integerConstructorThrowBind,
            integerConstructorThrowRun, List.getElem?_cons, pure_bind]

private theorem integerConstructorBitsConversion (ty : IntTy) (value : JInt ty) :
    match (JuliaLean.base.tuple.convertIndex (.integer ty value)).mapError Models1Group5.adaptTupleError with
    | .ok stored => stored.val = value.val
    | .error error => error ≠ Error.typeError := by
  cases ty <;> first
    | rfl
    | (by_cases fits : IntTy.min .i64 ≤ value.val ∧ value.val ≤ IntTy.max .i64 <;>
        simp [JuliaLean.base.tuple.convertIndex, JuliaLean.base.int.convert, JInt.convert,
          JuliaLean.base.tuple.liftJ, Except.mapError, Models1Group5.adaptTupleError,
          fromCoreError, fits])

private theorem integerConstructorBoolConversion (value : Bool) :
    match (JuliaLean.base.tuple.convertIndex (.bool value)).mapError Models1Group5.adaptTupleError with
    | .ok stored => stored.val = (if value then 1 else 0)
    | .error _ => False := by
  cases value <;> rfl

private theorem integerConstructorBindRun {E S A B : Type}
    (action : ConstructorObservationM E S A) (next : A → ConstructorObservationM E S B) (state : S) :
    (action >>= next).run state =
      match action.run state with
      | none => none
      | some (.error error, final) => some (.error error, final)
      | some (.ok value, final) => (next value).run final := by
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind]
  cases action state with
  | none => rfl
  | some pair => obtain ⟨reply, _⟩ := pair; cases reply <;> rfl

private inductive IntegerConstructorChain {S Event : Type} :
    S → S → List (S × S × Event) → Prop where
  | nil (state : S) : IntegerConstructorChain state state []
  | cons (initial middle final : S) (event : Event) (tail : List (S × S × Event)) :
      IntegerConstructorChain middle final tail →
      IntegerConstructorChain initial final ((initial, middle, event) :: tail)

private theorem integerConstructorChainAppend {S Event : Type} {initial middle final : S}
    {prior fresh : List (S × S × Event)}
    (before : IntegerConstructorChain initial middle prior)
    (after : IntegerConstructorChain middle final fresh) :
    IntegerConstructorChain initial final (prior ++ fresh) := by
  induction before with
  | nil _ => exact after
  | cons start next _ event tail _ ih => exact .cons start next final event _ (ih after)

private theorem integerConstructorChainThread {S Event : Type} {initial final : S}
    {records : List (S × S × Event)} (chain : IntegerConstructorChain initial final records) :
    ConstructorStateThread initial final records := by
  induction chain with
  | nil state => simp [ConstructorStateThread]
  | cons start middle final event tail chain ih =>
      refine ⟨rfl, ?_, ?_⟩
      · intro record found
        cases tail with
        | nil => cases found; exact ih.1
        | cons head tail => exact ih.2.1 record found
      · intro i left right found later
        cases i with
        | zero =>
            cases found
            cases tail with
            | nil => cases later
            | cons head tail => cases later; exact ih.1.symm
        | succ i => exact ih.2.2 i left right found later

private def IntegerConstructorRecords {E S Event A : Type}
    (action : ConstructorObservationM E (S × List (S × S × Event)) A)
    (valid : List Event → Except (Sum Error E) A → Prop) : Prop :=
  ∀ initial past, match action.run (initial, past) with
  | none => True
  | some (reply, (final, records)) =>
      ∃ fresh, records = past ++ fresh ∧ IntegerConstructorChain initial final fresh ∧
        valid (fresh.map fun r => r.2.2) reply

private theorem integerConstructorObserve {E S Event A : Type}
    (action : ConstructorObservationM E S A) (event : Except (Sum Error E) A → Event) :
    IntegerConstructorRecords (observeConstructorAction action event) (fun events reply => events = [event reply]) := by
  intro initial past
  rw [observeConstructorAction_run]
  cases action.run initial with
  | none => trivial
  | some pair =>
      obtain ⟨reply, final⟩ := pair
      exact ⟨[(initial, final, event reply)], rfl, .cons _ _ _ _ _ (.nil _), rfl⟩

private theorem integerConstructorRecordsBind {E S Event A B : Type}
    {first : ConstructorObservationM E (S × List (S × S × Event)) A}
    {next : A → ConstructorObservationM E (S × List (S × S × Event)) B}
    {firstValid : List Event → Except (Sum Error E) A → Prop}
    {nextValid : A → List Event → Except (Sum Error E) B → Prop}
    {valid : List Event → Except (Sum Error E) B → Prop}
    (firstProof : IntegerConstructorRecords first firstValid)
    (nextProof : ∀ value, IntegerConstructorRecords (next value) (nextValid value))
    (errorCase : ∀ events error, firstValid events (.error error) → valid events (.error error))
    (successCase : ∀ firstEvents nextEvents v reply, firstValid firstEvents (.ok v) →
      nextValid v nextEvents reply → valid (firstEvents ++ nextEvents) reply) :
    IntegerConstructorRecords (first >>= next) valid := by
  intro initial past
  rw [integerConstructorBindRun]
  have firstOutcome := firstProof initial past
  cases run : first.run (initial, past) with
  | none => trivial
  | some pair =>
      obtain ⟨reply, middle, records⟩ := pair
      rw [run] at firstOutcome
      obtain ⟨prefixRecords, prefixEq, threaded, prefixValid⟩ := firstOutcome
      cases reply with
      | error error =>
          exact ⟨prefixRecords, prefixEq, threaded, errorCase _ _ prefixValid⟩
      | ok value =>
          dsimp only
          have nextOutcome := nextProof value middle records
          cases ran : (next value).run (middle, records) with
          | none => trivial
          | some nextPair =>
              obtain ⟨reply, final, allRecords⟩ := nextPair
              rw [ran] at nextOutcome
              obtain ⟨suffixRecords, suffixEq, nextThread, suffixValid⟩ := nextOutcome
              refine ⟨prefixRecords ++ suffixRecords, ?_, integerConstructorChainAppend threaded nextThread, ?_⟩
              · rw [suffixEq, prefixEq, List.append_assoc]
              · rw [List.map_append]
                exact successCase _ _ _ _ prefixValid suffixValid

private def IntegerConstructorReadEvents {E B P C O : Type}
    (events : List (ConstructorEvent E B P C O)) : Prop :=
  ∀ event ∈ events, match event with
    | .size _ _ | .data _ _ | .limb _ _ => True
    | _ => False

private def IntegerConstructorErrors {E B P C O A : Type}
    (events : List (ConstructorEvent E B P C O)) (reply : Except (Sum Error E) A) : Prop :=
  ∀ i event, events[i]? = some event → ∀ error, constructorEventError event = some error →
    i + 1 = events.length ∧ reply = .error error

private theorem integerConstructorErrorsThrough {E B P C O A B' : Type}
    {events : List (ConstructorEvent E B P C O)} {error : Sum Error E}
    (valid : IntegerConstructorErrors events (.error error : Except (Sum Error E) A)) :
    IntegerConstructorErrors events (.error error : Except (Sum Error E) B') := by
  intro i event found error' failed
  obtain ⟨last, same⟩ := valid i event found error' failed
  cases Except.error.inj same
  exact ⟨last, rfl⟩

private theorem integerConstructorErrorsAppend {E B P C O A B' : Type}
    {left right : List (ConstructorEvent E B P C O)} {value : A} {reply : Except (Sum Error E) B'}
    (before : IntegerConstructorErrors left (.ok value))
    (after : IntegerConstructorErrors right reply) :
    IntegerConstructorErrors (left ++ right) reply := by
  intro i event found error failed
  by_cases inside : i < left.length
  · rw [List.getElem?_append_left inside] at found
    cases (before i event found error failed).2
  · rw [List.getElem?_append_right (by omega)] at found
    obtain ⟨last, same⟩ := after (i - left.length) event found error failed
    exact ⟨by simp only [List.length_append]; omega, same⟩

private theorem integerConstructorErrorsSingleton {E B P C O A : Type}
    {event : ConstructorEvent E B P C O} {reply : Except (Sum Error E) A}
    (valid : ∀ error, constructorEventError event = some error → reply = .error error) :
    IntegerConstructorErrors [event] reply := by
  intro i reached found error failed
  cases i with
  | zero => cases found; exact ⟨rfl, valid error failed⟩
  | succ i => simp at found

private theorem integerConstructorRecordsWeaken {E S Event A : Type}
    {action : ConstructorObservationM E (S × List (S × S × Event)) A}
    {p q : List Event → Except (Sum Error E) A → Prop}
    (proof : IntegerConstructorRecords action p) (implies : ∀ events reply, p events reply → q events reply) :
    IntegerConstructorRecords action q := by
  intro initial past
  have ran := proof initial past
  cases outcome : action.run (initial, past) with
  | none => trivial
  | some pair =>
      obtain ⟨reply, final, records⟩ := pair
      rw [outcome] at ran
      obtain ⟨fresh, assembly, thread, valid⟩ := ran
      exact ⟨fresh, assembly, thread, implies _ _ valid⟩

private theorem integerConstructorRecordsPure {E S Event A : Type} (value : A) :
    IntegerConstructorRecords (E := E) (S := S) (Event := Event) (pure value)
      (fun events reply => events = [] ∧ reply = .ok value) :=
  fun initial _ => ⟨[], by simp, .nil initial, rfl, rfl⟩

private theorem integerConstructorRecordsThrow {E S Event A : Type} (error : Error) :
    IntegerConstructorRecords (E := E) (S := S) (Event := Event) (A := A) (throwThe Error error)
      (fun events reply => events = [] ∧ reply = .error (.inl error)) :=
  fun initial _ => ⟨[], by simp, .nil initial, rfl, rfl⟩

private abbrev IntegerConstructorReads {E B P C O A : Type}
    (events : List (ConstructorEvent E B P C O)) (reply : Except (Sum Error E) A) :=
  IntegerConstructorReadEvents events ∧ IntegerConstructorErrors events reply ∧
  (reply = .error (.inl .typeError) →
    ∃ event ∈ events, constructorEventError event = some (.inl .typeError))

private theorem integerConstructorReadsBind {E S B P C O A B' : Type}
    {first : ConstructorObservationM E (S × List (ConstructorRecord E S B P C O)) A}
    {next : A → ConstructorObservationM E (S × List (ConstructorRecord E S B P C O)) B'}
    (start : IntegerConstructorRecords first IntegerConstructorReads)
    (rest : ∀ value, IntegerConstructorRecords (next value) IntegerConstructorReads) :
    IntegerConstructorRecords (first >>= next) IntegerConstructorReads := by
  apply integerConstructorRecordsBind start rest
  · intro events error valid
    exact ⟨valid.1, integerConstructorErrorsThrough valid.2.1, fun same =>
      valid.2.2 (congrArg Except.error (Except.error.inj same))⟩
  · intro left right value reply prior after
    refine ⟨fun event member => (List.mem_append.mp member).elim (prior.1 event) (after.1 event),
      integerConstructorErrorsAppend prior.2.1 after.2.1, ?_⟩
    intro failed
    obtain ⟨event, member, raised⟩ := after.2.2 failed
    exact ⟨event, List.mem_append_right left member, raised⟩

private theorem integerConstructorReadsPure {E S B P C O A : Type} (value : A) :
    IntegerConstructorRecords (E := E) (S := S) (Event := ConstructorEvent E B P C O)
      (pure value) IntegerConstructorReads := by
  apply integerConstructorRecordsWeaken (integerConstructorRecordsPure value)
  rintro _ _ ⟨rfl, rfl⟩
  simp [IntegerConstructorReads, IntegerConstructorReadEvents, IntegerConstructorErrors]

private theorem integerConstructorReadsThrow {E S B P C O A : Type} (error : Error)
    (distinct : error ≠ .typeError) :
    IntegerConstructorRecords (E := E) (S := S) (Event := ConstructorEvent E B P C O) (A := A)
      (throwThe Error error) IntegerConstructorReads := by
  apply integerConstructorRecordsWeaken (integerConstructorRecordsThrow error)
  rintro _ _ ⟨rfl, rfl⟩
  simp [IntegerConstructorReads, IntegerConstructorReadEvents, IntegerConstructorErrors, distinct]

private theorem integerConstructorReadsObserve {E S B P C O A : Type}
    (action : ConstructorObservationM E S A) (emit : Except (Sum Error E) A → ConstructorEvent E B P C O)
    (read : ∀ reply, IntegerConstructorReadEvents [emit reply])
    (errors : ∀ reply error, constructorEventError (emit reply) = some error → reply = .error error)
    (raises : ∀ error, constructorEventError (emit (.error error)) = some error) :
    IntegerConstructorRecords (observeConstructorAction action emit) IntegerConstructorReads := by
  apply integerConstructorRecordsWeaken (integerConstructorObserve action emit)
  rintro _ reply rfl
  refine ⟨read reply, integerConstructorErrorsSingleton (errors reply), ?_⟩
  rintro rfl
  exact ⟨_, List.mem_cons_self, raises _⟩

private theorem integerConstructorBigReads {E S B P C O : Type}
    (ops : ConstructorOps (ConstructorObservationM E S) B P C O) (reference : B) :
    IntegerConstructorRecords
      (Models1Group6.bigIntegerToInt64 (observeConstructorOps ops).bigReads reference)
      IntegerConstructorReads := by
  have size : IntegerConstructorRecords ((observeConstructorOps ops).bigReads.readSize reference)
      IntegerConstructorReads := by
    apply integerConstructorReadsObserve
    · intro; simp [IntegerConstructorReadEvents]
    · intro reply error detected
      cases reply <;> simpa [constructorEventError] using detected
    · intro; rfl
  have data : IntegerConstructorRecords ((observeConstructorOps ops).bigReads.readData reference)
      IntegerConstructorReads := by
    apply integerConstructorReadsObserve
    · intro; simp [IntegerConstructorReadEvents]
    · intro reply error detected
      cases reply <;> simpa [constructorEventError] using detected
    · intro; rfl
  have limb pointer : IntegerConstructorRecords ((observeConstructorOps ops).bigReads.loadLimb pointer)
      IntegerConstructorReads := by
    apply integerConstructorReadsObserve
    · intro; simp [IntegerConstructorReadEvents]
    · intro reply error detected
      cases reply <;> simpa [constructorEventError] using detected
    · intro; rfl
  have remainder : IntegerConstructorRecords
      (Models1Group6.bigIntegerRemainder64 (observeConstructorOps ops).bigReads reference)
      IntegerConstructorReads := by
    simp only [Models1Group6.bigIntegerRemainder64, Models1Group6.bigIntegerIsZero, bind_assoc, pure_bind]
    apply integerConstructorReadsBind size
    intro count
    split
    · exact integerConstructorReadsPure _
    · apply integerConstructorReadsBind data
      intro pointer
      apply integerConstructorReadsBind (limb pointer)
      intro low
      apply integerConstructorReadsBind size
      intro sign
      exact integerConstructorReadsPure _
  simp only [Models1Group6.bigIntegerToInt64, Models1Group6.bigIntegerIsPositive, bind_assoc, pure_bind]
  apply integerConstructorReadsBind size
  intro count
  split
  · exact integerConstructorReadsThrow _ (by decide)
  · apply integerConstructorReadsBind remainder
    intro value
    apply integerConstructorReadsBind size
    intro sign
    split
    · exact integerConstructorReadsThrow _ (by decide)
    · exact integerConstructorReadsPure _

private def IntegerCoordinateTrace {E B P C O : Type} (input : MixedInteger B C)
    (events : List (ConstructorEvent E B P C O)) (reply : Except (Sum Error E) (Sum I64 O)) : Prop :=
  IntegerConstructorErrors events reply ∧
  (reply = .error (.inl .typeError) →
    ∃ event ∈ events, constructorEventError event = some (.inl .typeError)) ∧
  match input with
  | .custom value => events = [.custom value reply]
  | .big _ => IntegerConstructorReadEvents events ∧
      (∀ other, reply ≠ .ok (.inr other))
  | .bits _ value => events = [] ∧
      (∀ coord, reply = .ok coord → ∃ stored, coord = .inl stored ∧ stored.val = value.val)
  | .bool value => events = [] ∧
      (∀ coord, reply = .ok coord → ∃ stored, coord = .inl stored ∧ stored.val = (if value then 1 else 0))

private theorem integerConstructorLiftCoordinate {E S B P C O : Type}
    (result : Result I64) (expected : Int)
    (correct : match result with
      | .ok value => value.val = expected
      | .error error => error ≠ .typeError) :
    IntegerConstructorRecords
      (E := E) (S := S) (Event := ConstructorEvent E B P C O)
      (do let value ← liftResult result; pure (Sum.inl value : Sum I64 O))
      (fun events reply =>
        IntegerConstructorErrors events reply ∧
        (reply = .error (.inl .typeError) →
          ∃ event ∈ events, constructorEventError event = some (.inl .typeError)) ∧
        events = [] ∧
        (∀ coord, reply = .ok coord → ∃ stored, coord = .inl stored ∧ stored.val = expected)) := by
  cases result with
  | ok value =>
      simp only [liftResult, pure_bind]
      apply integerConstructorRecordsWeaken (integerConstructorRecordsPure _)
      rintro _ _ ⟨rfl, rfl⟩
      refine ⟨by simp [IntegerConstructorErrors], by simp, rfl, ?_⟩
      intro coord eq
      cases eq
      exact ⟨value, rfl, correct⟩
  | error error =>
      change IntegerConstructorRecords
        ((throwThe Error error : ConstructorObservationM E (S × List (ConstructorRecord E S B P C O)) I64) >>=
          fun value => pure (Sum.inl value : Sum I64 O)) _
      rw [integerConstructorThrowBind]
      apply integerConstructorRecordsWeaken (integerConstructorRecordsThrow error)
      rintro _ _ ⟨rfl, rfl⟩
      simp [IntegerConstructorErrors, correct]

private theorem integerConstructorCoordinateTrace {E S B P C O : Type}
    (ops : ConstructorOps (ConstructorObservationM E S) B P C O) (input : MixedInteger B C) :
    IntegerConstructorRecords (convertCoordinate (observeConstructorOps ops) input)
      (IntegerCoordinateTrace input) := by
  cases input with
  | custom value =>
      apply integerConstructorRecordsWeaken
        (integerConstructorObserve (ops.customConvert value) (ConstructorEvent.custom (B := B) (P := P) value))
      rintro _ reply rfl
      refine ⟨integerConstructorErrorsSingleton ?_, ?_, rfl⟩
      · intro error detected
        cases reply <;> simpa [constructorEventError] using detected
      · rintro rfl
        exact ⟨_, List.mem_cons_self, rfl⟩
  | big reference =>
      simp only [convertCoordinate]
      apply integerConstructorRecordsBind (integerConstructorBigReads ops reference)
        (fun value => integerConstructorRecordsPure (Sum.inl value : Sum I64 O))
      · intro events error ran
        exact ⟨integerConstructorErrorsThrough ran.2.1, fun same =>
          ran.2.2 (congrArg Except.error (Except.error.inj same)), ran.1, by simp⟩
      · rintro earlier _ value _ ran ⟨rfl, rfl⟩
        simp only [List.append_nil]
        refine ⟨?_, by simp, ran.1, by simp⟩
        intro i event found error detected
        cases (ran.2.1 i event found error detected).2
  | bool value =>
      have correct := integerConstructorBoolConversion value
      refine integerConstructorLiftCoordinate _ _ ?_
      cases reduced : (JuliaLean.base.tuple.convertIndex (.bool value)).mapError Models1Group5.adaptTupleError with
      | ok _ => rw [reduced] at correct; exact correct
      | error _ => rw [reduced] at correct; exact False.elim correct
  | bits type value =>
      cases type
      case i64 =>
        apply integerConstructorRecordsWeaken (integerConstructorRecordsPure (Sum.inl value : Sum I64 O))
        rintro _ _ ⟨rfl, rfl⟩
        refine ⟨by simp [IntegerConstructorErrors], by simp, rfl, ?_⟩
        intro coord eq
        cases eq
        exact ⟨value, rfl, rfl⟩
      all_goals exact integerConstructorLiftCoordinate _ _ (integerConstructorBitsConversion _ value)

private inductive IntegerCoordinateSequence {E B P C O : Type} :
    List (MixedInteger B C) → List (ConstructorEvent E B P C O) →
      Except (Sum Error E) (List (Sum I64 O)) → Prop where
  | empty : IntegerCoordinateSequence [] [] (.ok [])
  | failed {head tail events error} :
      IntegerCoordinateTrace head events (.error error) →
      IntegerCoordinateSequence (head :: tail) events (.error error)
  | converted {head tail before after value reply} :
      IntegerCoordinateTrace head before (.ok value) →
      IntegerCoordinateSequence tail after reply →
      IntegerCoordinateSequence (head :: tail) (before ++ after) (reply.map (value :: ·))

private theorem integerConstructorSequence {E S B P C O : Type}
    (ops : ConstructorOps (ConstructorObservationM E S) B P C O) (inputs : List (MixedInteger B C)) :
    IntegerConstructorRecords (inputs.mapM (convertCoordinate (observeConstructorOps ops)))
      (IntegerCoordinateSequence inputs) := by
  induction inputs with
  | nil =>
      apply integerConstructorRecordsWeaken (integerConstructorRecordsPure [])
      rintro _ _ ⟨rfl, rfl⟩
      exact .empty
  | cons head tail ih =>
      rw [List.mapM_cons]
      apply integerConstructorRecordsBind (integerConstructorCoordinateTrace ops head)
        (nextValid := fun value events reply =>
          ∃ earlierReply, IntegerCoordinateSequence tail events earlierReply ∧ reply = earlierReply.map (value :: ·))
      · intro value
        apply integerConstructorRecordsBind ih (fun fields => integerConstructorRecordsPure (value :: fields))
        · intro events error trace
          exact ⟨.error error, trace, rfl⟩
        · rintro left right fields reply trace ⟨rfl, rfl⟩
          exact ⟨.ok fields, by simpa using trace, rfl⟩
      · intro events error trace
        exact .failed trace
      · rintro earlier later value _ trace ⟨reply, rest, rfl⟩
        exact .converted trace rest

private theorem integerConstructorSequenceErrors {E B P C O : Type}
    {input : List (MixedInteger B C)} {events : List (ConstructorEvent E B P C O)}
    {reply : Except (Sum Error E) (List (Sum I64 O))}
    (trace : IntegerCoordinateSequence input events reply) :
    IntegerConstructorErrors events reply ∧
    (reply = .error (.inl .typeError) →
      ∃ event ∈ events, constructorEventError event = some (.inl .typeError)) := by
  induction trace with
  | empty => simp [IntegerConstructorErrors]
  | failed first => exact ⟨integerConstructorErrorsThrough first.1, fun h =>
      first.2.1 (congrArg Except.error (Except.error.inj h))⟩
  | @converted head tail before after value reply first rest ih =>
      cases reply with
      | ok values =>
          refine ⟨integerConstructorErrorsAppend first.1 ?_, by simp [Except.map]⟩
          intro i event found error failed
          cases (ih.1 i event found error failed).2
      | error err =>
          refine ⟨integerConstructorErrorsAppend first.1 (integerConstructorErrorsThrough ih.1), ?_⟩
          intro failed
          obtain ⟨event, member, raised⟩ := ih.2 failed
          exact ⟨event, List.mem_append_right _ member, raised⟩

private theorem integerCoordinateLayout {E B P C O : Type}
    {input : MixedInteger B C} {events : List (ConstructorEvent E B P C O)}
    {reply : Except (Sum Error E) (Sum I64 O)}
    (trace : IntegerCoordinateTrace input events reply) :
    constructorCustomCalls events = constructorCustomInputs [input] ∧
    (∀ event ∈ events, constructorExtension event = false ∧ tupleConversionExtension event = false) := by
  cases input with
  | custom value => simp [trace.2.2, constructorCustomCalls, constructorCustomInputs,
      constructorExtension, tupleConversionExtension]
  | big reference =>
      have reads := trace.2.2.1
      refine ⟨?_, ?_⟩
      · simp only [constructorCustomCalls, constructorCustomInputs, List.filterMap_cons,
          List.filterMap_nil, List.filterMap_eq_nil_iff]
        intro event member
        have read := reads event member
        cases event <;> simp_all
      · intro event member
        have read := reads event member
        cases event <;> simp_all [constructorExtension, tupleConversionExtension]
  | bits type value =>
      simp [trace.2.2.1, constructorCustomCalls, constructorCustomInputs]
  | bool value =>
      simp [trace.2.2.1, constructorCustomCalls, constructorCustomInputs]

private theorem integerSequenceLayout {E B P C O : Type}
    {input : List (MixedInteger B C)} {events : List (ConstructorEvent E B P C O)}
    {reply : Except (Sum Error E) (List (Sum I64 O))}
    (trace : IntegerCoordinateSequence input events reply) :
    (∃ remaining, constructorCustomCalls events ++ remaining = constructorCustomInputs input) ∧
    (∀ event ∈ events, constructorExtension event = false ∧ tupleConversionExtension event = false) ∧
    (∀ fields, reply = .ok fields →
      constructorCustomCalls events = constructorCustomInputs input ∧ fields.length = input.length) := by
  induction trace with
  | empty => simp [constructorCustomCalls, constructorCustomInputs]
  | @failed head tail events error first =>
      obtain ⟨calls, valid⟩ := integerCoordinateLayout first
      refine ⟨⟨constructorCustomInputs tail, ?_⟩, valid, by simp⟩
      rw [calls]
      exact (List.filterMap_append (l := [head]) (l' := tail)).symm
  | @converted head tail before after value reply first rest ih =>
      obtain ⟨headCalls, headValid⟩ := integerCoordinateLayout first
      obtain ⟨⟨remaining, tailCalls⟩, tailValid, complete⟩ := ih
      have calls : constructorCustomCalls (before ++ after) =
          constructorCustomCalls before ++ constructorCustomCalls after := List.filterMap_append
      have inputs : constructorCustomInputs (head :: tail) =
          constructorCustomInputs [head] ++ constructorCustomInputs tail :=
        List.filterMap_append (l := [head]) (l' := tail)
      refine ⟨⟨remaining, by rw [calls, List.append_assoc, headCalls, tailCalls, inputs]⟩,
        fun event member => (List.mem_append.mp member).elim (headValid event) (tailValid event), ?_⟩
      intro fields finished
      cases reply with
      | error _ => cases finished
      | ok values =>
          change Except.ok (value :: values) = Except.ok fields at finished
          cases finished
          obtain ⟨ordered, length⟩ := complete values rfl
          exact ⟨by rw [calls, headCalls, ordered, inputs], by simp [length]⟩

private def IntegerFieldPosition {E B P C O : Type}
    (input : MixedInteger B C) (events : List (ConstructorEvent E B P C O))
    (customIndex : Nat) (field : Sum I64 O) : Prop :=
  match input with
  | .bits _ value => ∃ stored, field = .inl stored ∧ stored.val = value.val
  | .bool value => ∃ stored, field = .inl stored ∧ stored.val = (if value then 1 else 0)
  | .custom _ => (constructorCustomResults events)[customIndex]? = some (.ok field)
  | .big _ => ∃ stored, field = .inl stored

private theorem integerFieldHead {E B P C O : Type}
    {input : MixedInteger B C} {events later : List (ConstructorEvent E B P C O)}
    {field : Sum I64 O} (trace : IntegerCoordinateTrace input events (.ok field)) :
    IntegerFieldPosition input (events ++ later) 0 field ∧
    (∀ other, field = .inr other → ∃ event ∈ events, constructorWrongReturn event) := by
  cases input with
  | bits ty value =>
      obtain ⟨stored, eq, exactValue⟩ := trace.2.2.2 field rfl
      exact ⟨⟨stored, eq, exactValue⟩, by intro _ bad; rw [eq] at bad; cases bad⟩
  | bool value =>
      obtain ⟨stored, eq, exactValue⟩ := trace.2.2.2 field rfl
      exact ⟨⟨stored, eq, exactValue⟩, by intro _ bad; rw [eq] at bad; cases bad⟩
  | big reference =>
      cases field with
      | inl stored => exact ⟨⟨stored, rfl⟩, by intro _ impossible; cases impossible⟩
      | inr other => exact False.elim (trace.2.2.2 other rfl)
  | custom value =>
      have shape : events = [.custom value (.ok field)] := trace.2.2
      subst events
      refine ⟨rfl, ?_⟩
      rintro other rfl
      exact ⟨_, List.mem_cons_self, trivial⟩

private theorem integerFieldAfterHead {E B P C O : Type}
    {head input : MixedInteger B C} {before after : List (ConstructorEvent E B P C O)}
    {value field : Sum I64 O} {k : Nat} {tail : List (MixedInteger B C)}
    (trace : IntegerCoordinateTrace head before (.ok value))
    (atTail : IntegerFieldPosition input after (constructorCustomInputs (tail.take k)).length field) :
    IntegerFieldPosition input (before ++ after)
      (constructorCustomInputs ((head :: tail).take (k + 1))).length field := by
  cases input with
  | bits | bool | big => exact atTail
  | custom input =>
      have results : constructorCustomResults (before ++ after) =
          constructorCustomResults before ++ constructorCustomResults after := List.filterMap_append
      have count : (constructorCustomResults before).length = (constructorCustomInputs [head]).length := by
        cases head with
        | custom value =>
            have shape : before = [.custom value (.ok _)] := trace.2.2
            simp [shape, constructorCustomResults, constructorCustomInputs]
        | bits | bool =>
            simp [trace.2.2.1, constructorCustomResults, constructorCustomInputs]
        | big reference =>
            have reads := trace.2.2.1
            have empty : constructorCustomResults before = [] := by
              simp only [constructorCustomResults, List.filterMap_eq_nil_iff]
              intro event member
              have read := reads event member
              cases event <;> simp_all
            simp [empty, constructorCustomInputs]
      change (constructorCustomResults (before ++ after))[(_ : Nat)]? = _
      rw [List.take_succ_cons, show constructorCustomInputs (head :: tail.take k) =
        constructorCustomInputs [head] ++ constructorCustomInputs (tail.take k) from
          List.filterMap_append (l := [head]) (l' := tail.take k),
        List.length_append, results, ← count, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact atTail

private theorem integerSequenceFields {E B P C O : Type}
    {input : List (MixedInteger B C)} {events : List (ConstructorEvent E B P C O)}
    {reply : Except (Sum Error E) (List (Sum I64 O))}
    (trace : IntegerCoordinateSequence input events reply) :
    ∀ fields, reply = .ok fields →
      (∀ i arg field, input[i]? = some arg → fields[i]? = some field →
        IntegerFieldPosition arg events (constructorCustomInputs (input.take i)).length field) ∧
      (∀ other, Sum.inr other ∈ fields → ∃ event ∈ events, constructorWrongReturn event) := by
  induction trace with
  | empty =>
      rintro _ ⟨⟩
      simp
  | failed first =>
      intro fields impossible
      cases impossible
  | @converted head tail before after value reply first rest ih =>
      intro fields outcome
      cases reply with
      | error error => cases outcome
      | ok prior =>
          change Except.ok (value :: prior) = Except.ok fields at outcome
          cases outcome
          have headField := integerFieldHead (later := after) first
          obtain ⟨inTail, wrongTail⟩ := ih prior rfl
          refine ⟨?_, ?_⟩
          · intro i arg field argAt fieldAt
            cases i with
            | zero => cases argAt; cases fieldAt; exact headField.1
            | succ k => exact integerFieldAfterHead first (inTail k arg field argAt fieldAt)
          · intro other found
            rcases List.mem_cons.mp found with head | tail
            · obtain ⟨event, member, wrong⟩ := headField.2 other head.symm
              exact ⟨event, List.mem_append_left _ member, wrong⟩
            · obtain ⟨event, member, wrong⟩ := wrongTail other tail
              exact ⟨event, List.mem_append_right _ member, wrong⟩

private theorem integerSequenceCoordinates {E B P C O : Type}
    {input : List (MixedInteger B C)} {events : List (ConstructorEvent E B P C O)}
    {fields : List (Sum I64 O)} {index : CI}
    (trace : IntegerCoordinateSequence input events (.ok fields))
    (projected : nativeFields fields = some index) :
    ConstructorCoordinates input events index := by
  have shape := (integerConstructorNativeFields fields).1 index projected
  have len := ((integerSequenceLayout trace).2.2 fields rfl).2
  have rank : index.length = input.length := by simpa only [shape, List.length_map] using len
  have atField := (integerSequenceFields trace fields rfl).1
  have present (k : Nat) (arg : MixedInteger B C) (found : input[k]? = some arg) :
      ∃ stored, index[k]? = some stored ∧
        IntegerFieldPosition arg events (constructorCustomInputs (input.take k)).length (.inl stored) := by
    have inside := (List.getElem?_eq_some_iff.mp found).1
    have insideIndex : k < index.length := by omega
    refine ⟨index[k], getElem?_pos index k insideIndex, atField k arg _ found ?_⟩
    rw [shape, List.getElem?_map, getElem?_pos index k insideIndex]
    rfl
  refine ⟨rank, ?_, ?_, ?_⟩
  · intro k ty value found
    obtain ⟨stored, atIndex, coordinate, same, exactValue⟩ := present k _ found
    cases same
    exact ⟨stored, atIndex, exactValue⟩
  · intro k value found
    obtain ⟨stored, atIndex, coordinate, same, exactValue⟩ := present k _ found
    cases same
    exact ⟨stored, atIndex, exactValue⟩
  · intro k value found
    exact present k _ found

private theorem integerSequenceBitsFit {E B P C O : Type}
    {input : List (MixedInteger B C)} {events : List (ConstructorEvent E B P C O)}
    {fields : List (Sum I64 O)} (trace : IntegerCoordinateSequence input events (.ok fields)) :
    ∀ ty (value : JInt ty), MixedInteger.bits ty value ∈ input → NativeCoordinateFits value.val := by
  have size := ((integerSequenceLayout trace).2.2 fields rfl).2
  have atField := (integerSequenceFields trace fields rfl).1
  intro ty value present
  obtain ⟨k, inside, found⟩ := List.getElem_of_mem present
  have insideFields : k < fields.length := by omega
  obtain ⟨stored, _, eq⟩ := atField k (.bits ty value) fields[k]
    (by rw [getElem?_pos input k inside, found]) (getElem?_pos fields k insideFields)
  rw [← eq]
  exact stored.property

private theorem integerSequenceClean {E B P C O : Type}
    {input : List (MixedInteger B C)} {events : List (ConstructorEvent E B P C O)}
    {fields : List (Sum I64 O)} (trace : IntegerCoordinateSequence input events (.ok fields)) :
    ∀ event ∈ events, constructorEventError event = none := by
  intro event member
  obtain ⟨k, inside, found⟩ := List.getElem_of_mem member
  cases errorEq : constructorEventError event with
  | none => rfl
  | some error =>
      have atEvent : events[k]? = some event := by rw [getElem?_pos events k inside, found]
      cases ((integerConstructorSequenceErrors trace).1 k event atEvent error errorEq).2

private theorem integerSequenceNoWrong {E B P C O : Type}
    {input : List (MixedInteger B C)} {events : List (ConstructorEvent E B P C O)}
    {reply : Except (Sum Error E) (List (Sum I64 O))}
    (trace : IntegerCoordinateSequence input events reply) :
    ∀ fields, reply = .ok fields → (¬ ∃ other, Sum.inr other ∈ fields) →
      ∀ event ∈ events, ¬ constructorWrongReturn event := by
  induction trace with
  | empty => simp
  | failed first => intro fields impossible; cases impossible
  | @converted head tail before after value reply first rest ih =>
      intro fields outcome noWrong event member
      cases reply with
      | error error => cases outcome
      | ok values =>
          change Except.ok (value :: values) = Except.ok fields at outcome
          cases outcome
          rcases List.mem_append.mp member with here | later
          · cases head with
            | bits | bool =>
                have empty := first.2.2.1
                rw [empty] at here
                cases here
            | big reference =>
                have read := first.2.2.1 event here
                cases event <;> simp_all [constructorWrongReturn]
            | custom c =>
                have shape := first.2.2
                rw [shape] at here
                obtain rfl := List.mem_singleton.mp here
                cases value with
                | inl stored => exact id
                | inr other => exact False.elim (noWrong ⟨other, List.mem_cons_self⟩)
          · exact ih values rfl (fun ⟨other, bad⟩ =>
              noWrong ⟨other, List.mem_cons_of_mem _ bad⟩) event later

private theorem integerSequenceTerminal {E S B P C O : Type}
    {input : List (MixedInteger B C)} {initial final : S}
    {records : List (ConstructorRecord E S B P C O)}
    {reply : Except (Sum Error E) (List (Sum I64 O))}
    (state : IntegerConstructorChain initial final records)
    (trace : IntegerCoordinateSequence input (records.map fun r => r.2.2) reply) :
    let result : Except (Sum Error E) (Sum CI O) := do
      let fields ← reply
      match nativeFields fields with
      | some index => pure (.inl index)
      | none => .error (.inl .typeError)
    ConstructorObservation input initial (some (result, (final, records))) := by
  obtain ⟨prefixCalls, valid, complete⟩ := integerSequenceLayout trace
  have ext (result : Except (Sum Error E) (Sum CI O)) :
      ConstructorExtensionObservation input result (records.map fun r => r.2.2) := by
    intro event present
    have legal := (valid event present).1
    cases event <;> simp_all [constructorExtension]
  dsimp only
  unfold ConstructorObservation
  dsimp only
  refine ⟨integerConstructorChainThread state, prefixCalls, ?_, ext _, ?_, ?_⟩
  · intro i event found error failed
    obtain ⟨last, same⟩ := (integerConstructorSequenceErrors trace).1 i event found error failed
    rw [same]
    exact ⟨last, rfl⟩
  · intro event present
    have legal := (valid event present).2
    cases event <;> simp_all [tupleConversionExtension]
  · intro _
    cases reply with
    | error error =>
        refine ⟨trivial, fun _ => ⟨trivial, ?_⟩⟩
        intro same noErrors
        have typed : (Except.error error : Except (Sum Error E) (List (Sum I64 O))) =
            .error (.inl .typeError) := congrArg Except.error (Except.error.inj same)
        obtain ⟨event, present, failed⟩ := (integerConstructorSequenceErrors trace).2 typed
        rw [noErrors event present] at failed
        cases failed
    | ok fields =>
        simp only [Bind.bind, Except.bind]
        cases result : nativeFields fields with
        | some index =>
            have coords := integerSequenceCoordinates trace result
            refine ⟨coords.1, fun _ => ⟨⟨coords, (complete fields rfl).1, ?_⟩, ?_⟩⟩
            · intro event present
              have clean := integerSequenceClean trace event present
              refine ⟨clean, ?_⟩
              have shape := (integerConstructorNativeFields fields).1 index result
              have noWrong : ¬ ∃ other, Sum.inr other ∈ fields := by simp [shape]
              exact integerSequenceNoWrong trace fields rfl noWrong event present
            · intro impossible _
              cases impossible
        | none =>
            refine ⟨trivial, fun _ => ⟨trivial, ?_⟩⟩
            intro _ _
            obtain ⟨other, member⟩ := (integerConstructorNativeFields fields).2 result
            exact ⟨(complete fields rfl).1,
              (integerSequenceFields trace fields rfl).2 other member, integerSequenceBitsFit trace⟩

private theorem integerConstructorDefault {E S B P C O : Type}
    (ops : ConstructorOps (ConstructorObservationM E S) B P C O)
    (input : List (MixedInteger B C)) (initial : S)
    (unselected : (if hasCustomInteger input then (observeConstructorOps ops).tupleConvert input else none) = none) :
    ConstructorObservation input initial
      (((do return .inl (← constructorInner (observeConstructorOps ops) input)) :
        ConstructorObservationM E (S × List (ConstructorRecord E S B P C O)) (Sum CI O)).run
        (initial, [])) := by
  unfold constructorInner
  simp only [unselected, bind_assoc, integerConstructorBindRun]
  have ran := integerConstructorSequence ops input initial []
  cases outcome : (input.mapM (convertCoordinate (observeConstructorOps ops))).run (initial, []) with
  | none => trivial
  | some pair =>
      obtain ⟨reply, final, records⟩ := pair
      rw [outcome] at ran
      obtain ⟨fresh, assembly, state, events⟩ := ran
      simp only [List.nil_append] at assembly
      subst fresh
      have terminal := integerSequenceTerminal state events
      cases reply with
      | error error => exact terminal
      | ok fields =>
          have length := ((integerSequenceLayout events).2.2 fields rfl).2
          have equal : (fields.length != input.length) = false := by simp [length]
          simp only [equal, Bool.false_eq_true, if_false]
          cases projected : nativeFields fields with
          | none =>
              change ConstructorObservation input initial (some (.error (.inl .typeError), (final, records)))
              simpa only [Bind.bind, Except.bind, projected] using terminal
          | some index =>
              change ConstructorObservation input initial (some (.ok (.inl index), (final, records)))
              simpa only [Bind.bind, Except.bind, projected, Pure.pure, Except.pure] using terminal

theorem IntegerConstructorObservations_proven : IntegerConstructorObservations := by
  intro E S B P C O ops xs initial arity
  let observed := observeConstructorOps ops
  have inner : ConstructorObservation xs initial
      (((do return .inl (← constructorInner observed xs)) :
        ConstructorObservationM E (S × List (ConstructorRecord E S B P C O)) (Sum CI O)).run
        (initial, [])) := by
    by_cases hasCustom : hasCustomInteger xs = true
    · cases selected : ops.tupleConvert xs with
      | none =>
          apply integerConstructorDefault
          simp [observeConstructorOps, hasCustom, selected]
      | some action => exact integerConstructorSelectedConversion xs initial ops action hasCustom selected
    · exact integerConstructorDefault ops xs initial (if_neg hasCustom)
  have tuple : ConstructorObservation xs initial ((constructorTuple observed xs).run (initial, [])) ∧
      ConstructorObservation xs initial ((constructorSizedVarargs observed xs).run (initial, [])) := by
    by_cases hasCustom : hasCustomInteger xs = true
    · cases selected : ops.innerConstructor (int xs.length) xs with
      | none =>
          constructor <;>
            simpa [constructorTuple, constructorSizedVarargs, hasCustom, observed, observeConstructorOps, selected]
              using inner
      | some action => exact integerConstructorSelectedInner ops xs initial action arity hasCustom selected
    · constructor <;> simpa [constructorTuple, constructorSizedVarargs, hasCustom] using inner
  refine ⟨inner, tuple.1, ?_, tuple.2⟩
  by_cases hasCustom : hasCustomInteger xs = true
  · cases selected : ops.tupleConstructor xs with
    | none => simpa [constructorVarargs, hasCustom, observed, observeConstructorOps, selected] using tuple.1
    | some action => exact integerConstructorSelectedTuple ops xs initial action hasCustom selected
  · simpa [constructorVarargs, hasCustom] using tuple.1

/-- Closed concrete Base instantiation: Bool and all ten BitInteger types,
without custom dispatch, BigInt references, or non-Cartesian returns. -/
def primitiveConstructorOps : ConstructorOps Result Empty Empty Empty Empty where
  bigReads := { readSize := Empty.elim, readData := Empty.elim, loadLimb := Empty.elim }
  customConvert := Empty.elim
  tupleConvert := fun _ => none
  innerConstructor := fun _ _ => none
  tupleConstructor := fun _ => none

/-- Mathematical input coordinate; no conversion implementation is consulted. -/
def primitiveIntegerValue : MixedInteger Empty Empty → Int
  | .bits _ value => value.val
  | .bool value => if value then 1 else 0
  | .big impossible => nomatch impossible
  | .custom impossible => nomatch impossible

/-- Exact coordinates or InexactError for an unrepresentable native Int;
other errors, wrapping, and non-Cartesian returns are forbidden. -/
def PrimitiveConstructorOutcome (values : List Int) (outcome : Result (Sum CI Empty)) : Prop :=
  match outcome with
  | .ok (.inl index) => index.map (fun value => value.val) = values
  | .ok (.inr impossible) => nomatch impossible
  | .error (.inexactError _) => ∃ value ∈ values, ¬NativeCoordinateFits value
  | .error _ => False

/-- Coordinate preservation on every Bool and BitInteger input, including
all extrema and values outside native Int. This is a concrete Base
instantiation, not an assumption on a dispatch target.
Source: base/multidimensional.jl:21-39,75-82;
doc/src/manual/arrays.md:800-820;
doc/src/manual/conversion-and-promotion.md:102-110. -/
def PrimitiveIntegerConstructorsCorrect : Prop :=
  ∀ xs : List (MixedInteger Empty Empty), TupleArity xs →
    let values := xs.map primitiveIntegerValue
    PrimitiveConstructorOutcome values
      ((constructorInner primitiveConstructorOps xs).map
        (fun index : CI => (Sum.inl index : Sum CI Empty))) ∧
    PrimitiveConstructorOutcome values (constructorTuple primitiveConstructorOps xs) ∧
    PrimitiveConstructorOutcome values (constructorVarargs primitiveConstructorOps xs) ∧
    PrimitiveConstructorOutcome values (constructorSizedVarargs primitiveConstructorOps xs)

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean.Registry

def entriesModels2Group3Constructors : List Entry := [
  { id := "multidimensional-cartesian-integer-constructor-observations",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["CartesianIndex{N}(index::NTuple{N,Integer}) where {N}",
      "CartesianIndex(index::NTuple{N,Integer}) where {N}",
      "CartesianIndex(index::Integer...)",
      "CartesianIndex{N}(index::Vararg{Integer,N}) where {N}"],
    statement := "Integer constructors preserve rank and coordinate positions on the Base path, invoke selected dispatch in source order, preserve mutations and exceptions, and check the stored tuple type after conversion completes. Selected custom constructor returns remain uncoerced.",
    source := "base/multidimensional.jl:75-82; base/essentials.jl:653-667; doc/src/manual/arrays.md:800-820; doc/src/manual/conversion-and-promotion.md:102-110,147-155",
    status := .todo,
    prop := ``Models2Group3.IntegerConstructorObservations, thm := none,
    notes := "Arbitrary stateful scalar/tuple conversion, selected constructors, BigInt memory operations, and thrown values are quantified without correctness laws. Built-in Error values inject into a disjoint sum with arbitrary extra exceptions. Sole input precondition is machine-constructible tuple arity. Covers conversion/assertion helpers through actual public dependencies." },
  { id := "multidimensional-cartesian-primitive-integer-coordinates",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["CartesianIndex{N}(index::NTuple{N,Integer}) where {N}",
      "CartesianIndex(index::NTuple{N,Integer}) where {N}",
      "CartesianIndex(index::Integer...)",
      "CartesianIndex{N}(index::Vararg{Integer,N}) where {N}"],
    statement := "Every Bool/BitInteger constructor preserves all mathematical coordinates exactly or raises InexactError for an unrepresentable native Int coordinate; it does not wrap or return another type.",
    source := "base/multidimensional.jl:21-39,75-82; doc/src/manual/arrays.md:800-820; doc/src/manual/conversion-and-promotion.md:102-110",
    status := .todo,
    prop := ``Models2Group3.PrimitiveIntegerConstructorsCorrect, thm := none,
    notes := "Concrete Base instantiation of the generic closures, including Bool and all ten BitInteger types without coordinate restrictions. Companion observation property covers arbitrary custom dispatch and mutable BigInt effects." }
]

end JuliaLean.Proofs.base.multidimensional

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3

/-- Reopen the existing specification-only exception injection instance. -/
local instance conversionObservationError {Extra S : Type} :
    MonadExceptOf Error (ConstructorObservationM Extra S) :=
  constructorObservationError

/-- Actual conversion target, raw argument, and arbitrary returned/thrown value. -/
structure ConversionEvent (Extra T A V : Type) where
  target : T
  argument : A
  result : Except (Sum Error Extra) V

abbrev ConversionRecord (Extra S T A V : Type) :=
  S × S × ConversionEvent Extra T A V

/-- Observe one selected call while retaining its before/after shared state.
Neither its return nor its possible arbitrary exception is constrained. -/
def observeConversionAction {Extra S T A V : Type}
    (action : ConstructorObservationM Extra S V) (target : T) (argument : A) :
    ConstructorObservationM Extra (S × List (ConversionRecord Extra S T A V)) V :=
  ExceptT.mk fun (state, events) =>
    match action.run state with
    | none => none
    | some (result, state') =>
        some (result, (state', events ++ [(state, state', ⟨target, argument, result⟩)]))

def observeNumberConversionOps {Extra S T V : Type}
    (ops : NumberConversionOps (ConstructorObservationM Extra S) T V) :
    NumberConversionOps
      (ConstructorObservationM Extra (S × List (ConversionRecord Extra S T I64 V))) T V where
  convert := fun target argument =>
    observeConversionAction (ops.convert target argument) target argument

def observeTupleConversionOps {Extra S T V : Type}
    (ops : TupleConversionOps (ConstructorObservationM Extra S) T V) :
    TupleConversionOps
      (ConstructorObservationM Extra (S × List (ConversionRecord Extra S T CI V))) T V where
  convert := fun target argument =>
    observeConversionAction (ops.convert target argument) target argument

/-- One target-selected conversion occurs on the original target and raw
stored value. There is no additional call, result coercion, invented failure,
or mutation outside that call, including when it throws. -/
def ConversionObservation {Extra S T A V : Type}
    (target : T) (argument : A) (initial : S)
    (outcome : Option (Except (Sum Error Extra) V ×
      (S × List (ConversionRecord Extra S T A V)))) : Prop :=
  match outcome with
  | none => True
  | some (result, (final, events)) =>
      events = [(initial, final, ⟨target, argument, result⟩)]

/-- Complete target-dispatch domain for numeric and tuple conversions. The
rank-one representation ranges over every stored native Int; general tuple
conversion ranges over every constructible CartesianIndex. Type objects,
conversion results, shared mutation, and arbitrary thrown values remain open.
No target conversion law or success assumption is supplied.
Source: base/multidimensional.jl:145-146;
doc/src/manual/conversion-and-promotion.md:45-56,102-110. -/
def CartesianConversionObservations : Prop :=
  (∀ (Extra S T V : Type)
    (ops : NumberConversionOps (ConstructorObservationM Extra S) T V)
    (target : T) (coordinate : I64) (state : S),
    let observed := observeNumberConversionOps ops
    ConversionObservation target coordinate state
      ((convertCartesianNumber observed target coordinate).run (state, []))) ∧
  (∀ (Extra S T V : Type)
    (ops : TupleConversionOps (ConstructorObservationM Extra S) T V)
    (target : T) (index : CI) (state : S), TupleArity index →
    let observed := observeTupleConversionOps ops
    ConversionObservation target index state
      ((convertCartesianTuple observed target index).run (state, [])))

/-- Concrete Number target metadata used only to instantiate the generic
method for an independent mathematical contract. -/
inductive PrimitiveNumberTarget where
  | bits (target : IntTy)
  | boolean

/-- Installed Base conversions, preserving the output's actual integer type. -/
def primitiveNumberConversionOps :
    NumberConversionOps Result PrimitiveNumberTarget JuliaLean.base.tuple.Index where
  convert := fun target coordinate => match target with
    | .bits ty =>
        ((Models1Group5.CartesianConversion.bitsFromInt64 ty coordinate).mapError
          fromCoreError).map (fun value => .integer ty value)
    | .boolean =>
        ((Models1Group5.CartesianConversion.boolFromInt64 coordinate).mapError
          fromCoreError).map JuliaLean.base.tuple.Index.bool

/-- Exact mathematical representability, independent of conversion code. -/
def PrimitiveNumberFits (target : PrimitiveNumberTarget) (value : Int) : Prop :=
  match target with
  | .bits ty => IntTy.min ty ≤ value ∧ value ≤ IntTy.max ty
  | .boolean => value = 0 ∨ value = 1

/-- Observable target type, including Bool's distinction from BitIntegers. -/
def PrimitiveNumberHasType (target : PrimitiveNumberTarget)
    (value : JuliaLean.base.tuple.Index) : Prop :=
  match target, value with
  | .bits requested, .integer actual _ => actual = requested
  | .boolean, .bool _ => True
  | _, _ => False

/-- Successful numeric conversion has exactly the requested type and the
original mathematical coordinate. InexactError is equivalent to failure of
representability; no other outcome is permitted in this concrete instance. -/
def PrimitiveNumberOutcome (target : PrimitiveNumberTarget) (coordinate : I64)
    (outcome : Result JuliaLean.base.tuple.Index) : Prop :=
  (match outcome with
   | .ok value => PrimitiveNumberHasType target value ∧ value.value = coordinate.val
   | .error (.inexactError _) => ¬PrimitiveNumberFits target coordinate.val
   | .error _ => False) ∧
  ((∃ fn, outcome = .error (.inexactError fn)) ↔
    ¬PrimitiveNumberFits target coordinate.val)

/-- Every rank-one native coordinate converted to Bool or any BitInteger
preserves its value exactly when representable, and otherwise raises
InexactError. The domain includes all target widths, signs, and Int64 extrema.
Source: base/multidimensional.jl:145; base/number.jl:6-7;
base/bool.jl:170; doc/src/manual/conversion-and-promotion.md:45-56,119-125. -/
def CartesianPrimitiveNumberConversionCorrect : Prop :=
  ∀ (target : PrimitiveNumberTarget) (coordinate : I64),
    PrimitiveNumberOutcome target coordinate
      (convertCartesianNumber primitiveNumberConversionOps target coordinate)

/-- A concrete Base tuple-target instantiation of the open conversion leaf. -/
def primitiveTupleConversionOps :
    TupleConversionOps Result TupleTarget64 (List JuliaLean.base.tuple.Index) where
  convert := Models1Group5.CartesianConversion.tupleDispatch

/-- Type metadata, like input tuples, has constructible Julia arity. -/
def PrimitiveTupleTargetArity : TupleTarget64 → Prop
  | .tuple => True
  | .fixed fields => TupleArity fields

def PrimitiveTupleFieldFits (target : TupleScalarTarget) (value : Int) : Prop :=
  match target with
  | .bits ty => IntTy.min ty ≤ value ∧ value ≤ IntTy.max ty
  | .boolean => value = 0 ∨ value = 1
  | .any => True

/-- Any retains a native Int's runtime type; other fields use their exact
requested BitInteger or Bool type. This is an observation, not a converter. -/
def PrimitiveTupleFieldHasType (target : TupleScalarTarget)
    (value : JuliaLean.base.tuple.Index) : Prop :=
  match target, value with
  | .bits requested, .integer actual _ => actual = requested
  | .boolean, .bool _ => True
  | .any, .integer actual _ => actual = .i64
  | _, _ => False

/-- An input coordinate and its corresponding requested type are incompatible
mathematically; no field conversion implementation is consulted. -/
def PrimitiveTupleBadField (fields : List TupleScalarTarget) (index : CI) : Prop :=
  ∃ (position : Nat) (field : TupleScalarTarget) (coordinate : I64),
    fields[position]? = some field ∧ index[position]? = some coordinate ∧
      ¬PrimitiveTupleFieldFits field coordinate.val

/-- Position-based expected values and runtime types, independent of the
implementation's isa checks, zip, map, and conversion calls. -/
def PrimitiveTuplePositions (fields : List TupleScalarTarget) (index : CI)
    (values : List JuliaLean.base.tuple.Index) : Prop :=
  values.length = index.length ∧
  ∀ (position : Nat) (field : TupleScalarTarget) (coordinate : I64),
    fields[position]? = some field → index[position]? = some coordinate →
    ∃ value : JuliaLean.base.tuple.Index,
      values[position]? = some value ∧
      PrimitiveTupleFieldHasType field value ∧ value.value = coordinate.val

/-- Incompatible target arity takes MethodError priority even when a supplied
coordinate also fails a requested field conversion. At equal arity,
InexactError occurs iff some paired field is unrepresentable; otherwise all
positions preserve values and exact requested runtime types. -/
def PrimitiveTupleOutcome (target : TupleTarget64) (index : CI)
    (outcome : Result (List JuliaLean.base.tuple.Index)) : Prop :=
  match target with
  | .tuple =>
      match outcome with
      | .ok values =>
          values.length = index.length ∧
          ∀ (position : Nat) (coordinate : I64), index[position]? = some coordinate →
            values[position]? = some (.integer .i64 coordinate)
      | .error _ => False
  | .fixed fields =>
      if fields.length ≠ index.length then
        outcome = .error (.methodError "convert")
      else
        (match outcome with
         | .ok values => PrimitiveTuplePositions fields index values
         | .error (.inexactError _) => PrimitiveTupleBadField fields index
         | .error _ => False) ∧
        ((∃ fn, outcome = .error (.inexactError fn)) ↔ PrimitiveTupleBadField fields index)

/-- Full-domain concrete Base check for Tuple and fixed heterogeneous tuples
of Any, Bool, and all BitInteger types. Includes rank zero, mismatching arities,
all Int64 coordinates, and all constructible type-metadata sizes, with no
success assumptions or numerical-value preconditions.
Source: base/multidimensional.jl:146; base/essentials.jl:650-667;
doc/src/manual/conversion-and-promotion.md:45-56,102-110,119-125. -/
def CartesianPrimitiveTupleConversionCorrect : Prop :=
  ∀ (target : TupleTarget64) (index : CI),
    PrimitiveTupleTargetArity target → TupleArity index →
    PrimitiveTupleOutcome target index
      (convertCartesianTuple primitiveTupleConversionOps target index)

theorem multidimA_conversionObservations : CartesianConversionObservations := by
  constructor
  · intro Extra S T V ops target coordinate state
    have hget : Models1Group5.coordinates [coordinate]
        (.integer .i64 (int 1)) = .ok coordinate := rfl
    simp only [convertCartesianNumber, hget, liftResult, pure_bind]
    unfold observeNumberConversionOps observeConversionAction
    simp only [ExceptT.run_mk, List.nil_append]
    cases (ops.convert target coordinate).run state with
    | none => trivial
    | some pair => cases pair; rfl
  · intro Extra S T V ops target index state _
    unfold convertCartesianTuple observeTupleConversionOps observeConversionAction
    simp only [cartesianToTuple, ExceptT.run_mk, List.nil_append]
    cases (ops.convert target index).run state with
    | none => trivial
    | some pair => cases pair; rfl

open JuliaLean.Registry

/-- Append to the assigned namespace's entriesModels2Group3. -/
def ConversionEntries : List Entry := [
  { id := "multidimensional-cartesian-conversion-observations",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["convert(::Type{T}, index::CartesianIndex{1}) where {T<:Number}",
      "convert(::Type{T}, index::CartesianIndex) where {T<:Tuple}"],
    statement := "Numeric and tuple CartesianIndex conversions make one selected conversion call on the original target type object and raw stored coordinate or tuple, retaining its arbitrary return, thrown value, and shared-state mutations without a new result assertion.",
    source := "base/multidimensional.jl:145-146; doc/src/manual/conversion-and-promotion.md:45-56,102-110",
    status := .proven,
    prop := ``CartesianConversionObservations, thm := some ``multidimA_conversionObservations,
    notes := "All target-selected conversions are quantified without correctness laws. Known native coordinate access and stored-tuple access remain concrete. The observation error carrier includes arbitrary extra thrown values." },
  { id := "multidimensional-cartesian-primitive-number-conversion",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["convert(::Type{T}, index::CartesianIndex{1}) where {T<:Number}"],
    statement := "Converting a rank-one CartesianIndex to Bool or any BitInteger preserves its sole mathematical coordinate and exact requested type when representable; InexactError occurs exactly when that target cannot represent the coordinate.",
    source := "base/multidimensional.jl:145; base/number.jl:6-7; base/bool.jl:170; doc/src/manual/conversion-and-promotion.md:45-56,119-125",
    status := .todo,
    prop := ``CartesianPrimitiveNumberConversionCorrect, thm := none,
    notes := "Concrete Base instantiation of the generic model using installed bitsFromInt64 and boolFromInt64. Quantifies over every target and native coordinate, with no numerical-value restrictions." },
  { id := "multidimensional-cartesian-primitive-tuple-conversion",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["convert(::Type{T}, index::CartesianIndex) where {T<:Tuple}"],
    statement := "Conversion to Tuple or a fixed Any/Bool/BitInteger tuple preserves ordered coordinates and exact runtime field types. Incompatible arity raises MethodError before scalar-conversion errors; at equal arity, InexactError occurs exactly when a paired field is unrepresentable.",
    source := "base/multidimensional.jl:146; base/essentials.jl:650-667; doc/src/manual/conversion-and-promotion.md:45-56,102-110,119-125",
    status := .todo,
    prop := ``CartesianPrimitiveTupleConversionCorrect, thm := none,
    notes := "Concrete Base instantiation uses installed tupleDispatch. Includes heterogeneous fields, empty tuples, mismatched arities, all native coordinates, and machine-constructible input/target tuple sizes. Companion observation property covers open target types and arbitrary dispatch effects." }
]

end JuliaLean.Proofs.base.multidimensional.Models2Group3
/- Append after the constructor observation declarations in the combined
StatementsGroup3.lean. The proof module is not an import. -/
namespace JuliaLean.Proofs.base.multidimensional.Models2Group3
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3

abbrev DimensionObservationM (E S : Type) := ExceptT E (StateT S Option)

inductive DimensionStage where
  | oneto | first | step | last | unitColon | ordinalColon

inductive DimensionEvent (E Input First StepValue Last V : Type) where
  | oneto (input : Input) (result : Except E V)
  | first (input : Input) (result : Except E First)
  | step (input : Input) (result : Except E StepValue)
  | last (input : Input) (result : Except E Last)
  | unitColon (first : First) (last : Last) (result : Except E V)
  | ordinalColon (first : First) (step : StepValue) (last : Last) (result : Except E V)

abbrev DimensionRecord (E S Input First StepValue Last V : Type) :=
  S × S × DimensionEvent E Input First StepValue Last V

def observeDimensionAction {E S Event A : Type}
    (action : DimensionObservationM E S A) (event : Except E A → Event) :
    DimensionObservationM E (S × List (S × S × Event)) A :=
  ExceptT.mk fun (state, events) =>
    match action.run state with
    | none => none
    | some (result, state') =>
        some (result, (state', events ++ [(state, state', event result)]))


theorem observeDimensionAction_run {E S Event A : Type}
    (action : Models2Group3.DimensionObservationM E S A) (event : Except E A → Event)
    (state : S) (events : List (S × S × Event)) :
    (Models2Group3.observeDimensionAction action event).run (state, events) =
      match action.run state with
      | none => none
      | some (result, state') =>
          some (result, (state', events ++ [(state, state', event result)])) := rfl

theorem observeDimensionAction_bind_run {E S Event A B : Type}
    (action : Models2Group3.DimensionObservationM E S A) (event : Except E A → Event)
    (next : A → Models2Group3.DimensionObservationM E (S × List (S × S × Event)) B)
    (state : S) (events : List (S × S × Event)) :
    (Bind.bind (Models2Group3.observeDimensionAction action event) next).run (state, events) =
      match action.run state with
      | none => none
      | some (.error err, state') =>
          some (.error err, (state', events ++ [(state, state', event (.error err))]))
      | some (.ok val, state') =>
          (next val).run (state', events ++ [(state, state', event (.ok val))]) := by
  simp only [Models2Group3.observeDimensionAction, ExceptT.run, ExceptT.mk, Bind.bind,
    ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind]
  cases action state with
  | none => rfl
  | some p => rcases p with ⟨res, s'⟩; cases res <;> rfl

def observeIntegerDimensionOps {E S I V : Type}
    (ops : IntegerDimensionOps (DimensionObservationM E S) I V) :
    IntegerDimensionOps
      (DimensionObservationM E (S × List (DimensionRecord E S I Unit Unit Unit V))) I V where
  oneto := fun input => observeDimensionAction (ops.oneto input) (.oneto input)

def observeUnitDimensionOps {E S R First Last V : Type}
    (ops : UnitDimensionOps (DimensionObservationM E S) R First Last V) :
    UnitDimensionOps
      (DimensionObservationM E (S × List (DimensionRecord E S R First Unit Last V)))
      R First Last V where
  first := fun range => observeDimensionAction (ops.first range) (.first range)
  last := fun range => observeDimensionAction (ops.last range) (.last range)
  colon := fun first last => observeDimensionAction (ops.colon first last) (.unitColon first last)

def observeOrdinalDimensionOps {E S R First StepValue Last V : Type}
    (ops : OrdinalDimensionOps (DimensionObservationM E S) R First StepValue Last V) :
    OrdinalDimensionOps
      (DimensionObservationM E (S × List (DimensionRecord E S R First StepValue Last V)))
      R First StepValue Last V where
  first := fun range => observeDimensionAction (ops.first range) (.first range)
  step := fun range => observeDimensionAction (ops.step range) (.step range)
  last := fun range => observeDimensionAction (ops.last range) (.last range)
  colon := fun first step last =>
    observeDimensionAction (ops.colon first step last) (.ordinalColon first step last)

def dimensionStage {E Input First StepValue Last V : Type} :
    DimensionEvent E Input First StepValue Last V → DimensionStage
  | .oneto _ _ => .oneto
  | .first _ _ => .first
  | .step _ _ => .step
  | .last _ _ => .last
  | .unitColon _ _ _ => .unitColon
  | .ordinalColon _ _ _ _ => .ordinalColon

def dimensionError {E Input First StepValue Last V : Type} :
    DimensionEvent E Input First StepValue Last V → Option E
  | .oneto _ (.error error) => some error
  | .first _ (.error error) => some error
  | .step _ (.error error) => some error
  | .last _ (.error error) => some error
  | .unitColon _ _ (.error error) => some error
  | .ordinalColon _ _ _ (.error error) => some error
  | _ => none

def dimensionReturn {E Input First StepValue Last V : Type} :
    DimensionEvent E Input First StepValue Last V → Option (Except E V)
  | .oneto _ result => some result
  | .unitColon _ _ result => some result
  | .ordinalColon _ _ _ result => some result
  | _ => none

/-- All range observations use the original object. Colon receives precisely
the independently observed endpoint/stride results, with no conversion. -/
def DimensionArgumentCoherence {E Input First StepValue Last V : Type}
    (input : Input) (events : List (DimensionEvent E Input First StepValue Last V)) : Prop :=
  ∀ event ∈ events, match event with
    | .oneto actual _ | .first actual _ | .step actual _ | .last actual _ => actual = input
    | .unitColon first last _ =>
        .first input (.ok first) ∈ events ∧ .last input (.ok last) ∈ events
    | .ordinalColon first step last _ =>
        .first input (.ok first) ∈ events ∧ .step input (.ok step) ∈ events ∧
          .last input (.ok last) ∈ events

def DimensionStateThread {S Event : Type} (initial final : S)
    (records : List (S × S × Event)) : Prop :=
  (match records.head? with
   | none => final = initial
   | some record => record.1 = initial) ∧
  (∀ (record : S × S × Event), records.getLast? = some record → final = record.2.1) ∧
  (∀ (k : Nat) (left right : S × S × Event),
    records[k]? = some left → records[k + 1]? = some right → left.2.1 = right.1)


theorem dimensionStateThread_one {S Event : Type} (s0 s1 : S) (e1 : Event) :
    Models2Group3.DimensionStateThread s0 s1 [(s0, s1, e1)] := by
  refine ⟨rfl, ?_, ?_⟩
  · intro r hr; injection hr with hr; subst hr; rfl
  · intro k l r hl hr; cases k with | zero => cases hr | succ k => cases hl

theorem dimensionStateThread_two {S Event : Type} (s0 s1 s2 : S) (e1 e2 : Event) :
    Models2Group3.DimensionStateThread s0 s2 [(s0, s1, e1), (s1, s2, e2)] := by
  refine ⟨rfl, ?_, ?_⟩
  · intro r hr; injection hr with hr; subst hr; rfl
  · intro k l r hl hr
    cases k with
    | zero => injection hl with hl; injection hr with hr; subst hl hr; rfl
    | succ k => cases k with | zero => cases hr | succ k => cases hl

theorem dimensionStateThread_three {S Event : Type} (s0 s1 s2 s3 : S) (e1 e2 e3 : Event) :
    Models2Group3.DimensionStateThread s0 s3 [(s0, s1, e1), (s1, s2, e2), (s2, s3, e3)] := by
  refine ⟨rfl, ?_, ?_⟩
  · intro r hr; injection hr with hr; subst hr; rfl
  · intro k l r hl hr
    cases k with
    | zero => injection hl with hl; injection hr with hr; subst hl hr; rfl
    | succ k =>
        cases k with
        | zero => injection hl with hl; injection hr with hr; subst hl hr; rfl
        | succ k => cases k with | zero => cases hr | succ k => cases hl

theorem dimensionStateThread_four {S Event : Type} (s0 s1 s2 s3 s4 : S) (e1 e2 e3 e4 : Event) :
    Models2Group3.DimensionStateThread s0 s4 [(s0, s1, e1), (s1, s2, e2), (s2, s3, e3), (s3, s4, e4)] := by
  refine ⟨rfl, ?_, ?_⟩
  · intro r hr; injection hr with hr; subst hr; rfl
  · intro k l r hl hr
    cases k with
    | zero => injection hl with hl; injection hr with hr; subst hl hr; rfl
    | succ k =>
        cases k with
        | zero => injection hl with hl; injection hr with hr; subst hl hr; rfl
        | succ k =>
            cases k with
            | zero => injection hl with hl; injection hr with hr; subst hl hr; rfl
            | succ k => cases k with | zero => cases hr | succ k => cases hl

/-- Independent call-order, argument, and mutation invariant. A failure is
the exact last reached interface failure; success completes every stage and
returns the final oneto/colon result unchanged. -/
def DimensionObservation {E S Input First StepValue Last V : Type}
    (expected : List DimensionStage) (input : Input) (initial : S)
    (outcome : Option (Except E V ×
      (S × List (DimensionRecord E S Input First StepValue Last V)))) : Prop :=
  match outcome with
  | none => True
  | some (result, (final, records)) =>
      let events := records.map (fun record => record.2.2)
      let stages := events.map dimensionStage
      DimensionStateThread initial final records ∧
      DimensionArgumentCoherence input events ∧
      (∃ remaining, stages ++ remaining = expected) ∧
      (∀ (k : Nat) (event : DimensionEvent E Input First StepValue Last V),
        events[k]? = some event → ∀ error : E, dimensionError event = some error →
          k + 1 = events.length ∧ result = .error error) ∧
      match result with
      | .ok value =>
          stages = expected ∧
          ∃ event, events.getLast? = some event ∧ dimensionReturn event = some (.ok value)
      | .error error =>
          ∃ event, events.getLast? = some event ∧ dimensionError event = some error

/-- The three _convert2ind bodies preserve original arguments, source-order
observations, arbitrary intermediate return types, mutations, and exceptions.
No oneto/endpoint/colon correctness law is assumed. These are narrow internal
composition invariants, not an invented geometric contract for custom ranges.
Source: base/multidimensional.jl:311-313. -/
def DimensionNormalizationObservations : Prop :=
  (∀ (E S I V : Type) (ops : IntegerDimensionOps (DimensionObservationM E S) I V)
    (input : I) (state : S),
    DimensionObservation [.oneto] input state
      ((normalizeIntegerDimension (observeIntegerDimensionOps ops) input).run (state, []))) ∧
  (∀ (E S R First Last V : Type)
    (ops : UnitDimensionOps (DimensionObservationM E S) R First Last V)
    (input : R) (state : S),
    DimensionObservation [.first, .last, .unitColon] input state
      ((normalizeUnitDimension (observeUnitDimensionOps ops) input).run (state, []))) ∧
  (∀ (E S R First StepValue Last V : Type)
    (ops : OrdinalDimensionOps (DimensionObservationM E S) R First StepValue Last V)
    (input : R) (state : S),
    DimensionObservation [.first, .step, .last, .ordinalColon] input state
      ((normalizeOrdinalDimension (observeOrdinalDimensionOps ops) input).run (state, [])))

open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies

/-- Both installed native AbstractUnitRange variants, including unchecked
OneTo values whose stored stop may be negative. -/
abbrev NativeUnitInput :=
  Sum (JuliaLean.base.range.OneTo I64) (JuliaLean.base.range.UnitRange I64)

def nativeUnitRange : NativeUnitInput → OrdinalRange64
  | .inl value => .oneTo value
  | .inr value => .unit value

local instance : JuliaLean.base.range.JOneTo1 I64 OrdinalRange64 := ⟨rangeOneTo⟩
local instance : JuliaLean.base.range.JUnitRangeT I64 I64 I64 := ⟨makeUnit⟩

/-- Native instantiations call the installed OneTo/UnitRange/StepRange
constructors and native range observations. The generic models retain their
open dispatch domain; these definitions only provide closed test instances. -/
def nativeIntegerDimensionOps : IntegerDimensionOps RangeResult I64 OrdinalRange64 where
  oneto := JuliaLean.base.range.oneto

def nativeUnitDimensionOps :
    UnitDimensionOps RangeResult NativeUnitInput I64 I64 OrdinalRange64 where
  first := fun range => .ok (rangeFirst (nativeUnitRange range))
  last := fun range => .ok (rangeLast (nativeUnitRange range))
  colon := fun first last =>
    (JuliaLean.base.range.colon_T_T_Real first last).map OrdinalRange64.unit

def nativeOrdinalDimensionOps :
    OrdinalDimensionOps RangeResult OrdinalRange64 I64 I64 I64 OrdinalRange64 where
  first := fun range => .ok (rangeFirst range)
  step := fun range => .ok (rangeStep range)
  last := fun range => .ok (rangeLast range)
  colon := rangeStepped

/-- Mathematical membership in an integer progression, with no machine
length calculation and no copied stop-normalization algorithm. -/
def NativeRangeLattice (first stride last point : Int) : Prop :=
  ∃ k : Nat, point = first + (k : Int) * stride ∧
    ((0 < stride ∧ point ≤ last) ∨ (stride < 0 ∧ last ≤ point))

/-- Independent native consequences: Integer dimensions clamp their length
at zero; unit and stepped normalization preserve the whole mathematical
point set and the starting point/stride, while retaining the constructor's
actual result type. RangeConstructible is the installed representation
invariant, including empty and full-width lazy ranges; no cardinality or
coordinate-value restriction is added.
Source: base/multidimensional.jl:311-313; base/range.jl:41-55,344-349,428,487-491. -/
def NativeDimensionNormalizationCorrect : Prop :=
  (∀ size : I64,
    match normalizeIntegerDimension nativeIntegerDimensionOps size with
    | .ok (.oneTo range) => range.stop.val = max 0 size.val
    | _ => False) ∧
  (∀ input : NativeUnitInput,
    let original := nativeUnitRange input
    match normalizeUnitDimension nativeUnitDimensionOps input with
    | .ok (.unit range) =>
        range.start = rangeFirst original ∧
        ∀ point : Int,
          (range.start.val ≤ point ∧ point ≤ range.stop.val) ↔
            ((rangeFirst original).val ≤ point ∧ point ≤ (rangeLast original).val)
    | _ => False) ∧
  (∀ original : OrdinalRange64, RangeConstructible original →
    match normalizeOrdinalDimension nativeOrdinalDimensionOps original with
    | .ok (.stepped range) =>
        range.start = rangeFirst original ∧ range.step = rangeStep original ∧
        ∀ point : Int,
          NativeRangeLattice range.start.val range.step.val range.stop.val point ↔
            NativeRangeLattice (rangeFirst original).val (rangeStep original).val
              (rangeLast original).val point
    | _ => False)

/-- Reopen the specification-only injection for the constructor's type-bound
failure while allowing arbitrary additional values to be thrown by callees. -/
local instance regionObservationError {Extra S : Type} :
    MonadExceptOf Error (ConstructorObservationM Extra S) :=
  constructorObservationError

inductive RegionEvent (Extra R Native Other : Type) where
  | convert (range : R) (result : Except (Sum Error Extra) (Sum Native Other))
  | selectedMap (ranges : List R)
      (result : Except (Sum Error Extra) (Sum (List (Sum Native Other)) Other))
  | splat (head : Sum Native Other) (tail : Other)
      (result : Except (Sum Error Extra) (List (Sum Native Other)))
  | construct (rank : I64) (fields : List Native)
      (result : Except (Sum Error Extra) (Sum (List Native) Other))

abbrev RegionRecord (Extra S R Native Other : Type) :=
  S × S × RegionEvent Extra R Native Other

def observeOrdinalRegionOps {Extra S R Native Other : Type}
    (ops : OrdinalRegionOps (ConstructorObservationM Extra S) R Native Other) :
    OrdinalRegionOps
      (ConstructorObservationM Extra (S × List (RegionRecord Extra S R Native Other)))
      R Native Other where
  convertRange := fun range =>
    observeConstructorAction (ops.convertRange range) (.convert range)
  selectedMap := fun _ ranges => (ops.selectedMap ops.convertRange ranges).map fun action =>
    observeConstructorAction action (.selectedMap ranges)
  applyIterateOther := fun head tail =>
    observeConstructorAction (ops.applyIterateOther head tail) (.splat head tail)
  selectedConstructor := fun rank fields => (ops.selectedConstructor rank fields).map fun action =>
    observeConstructorAction action (.construct rank fields)

def regionEventError {Extra R Native Other : Type} :
    RegionEvent Extra R Native Other → Option (Sum Error Extra)
  | .convert _ (.error error) => some error
  | .selectedMap _ (.error error) => some error
  | .splat _ _ (.error error) => some error
  | .construct _ _ (.error error) => some error
  | _ => none

def regionMapError {Extra R Native Other : Type} :
    RegionEvent Extra R Native Other → Option (Sum Error Extra)
  | .construct _ _ _ => none
  | event => regionEventError event

def regionConversionValues {Extra R Native Other : Type}
    (events : List (RegionEvent Extra R Native Other)) : List (Sum Native Other) :=
  events.filterMap fun event => match event with
    | .convert _ (.ok value) => some value
    | _ => none

def regionMapEvents {Extra R Native Other : Type}
    (events : List (RegionEvent Extra R Native Other)) :
    List (List R × Except (Sum Error Extra) (Sum (List (Sum Native Other)) Other)) :=
  events.filterMap fun event => match event with
    | .selectedMap ranges result => some (ranges, result)
    | _ => none

def regionSplatEvents {Extra R Native Other : Type}
    (events : List (RegionEvent Extra R Native Other)) :
    List (Sum Native Other × Other × Except (Sum Error Extra) (List (Sum Native Other))) :=
  events.filterMap fun event => match event with
    | .splat head tail result => some (head, tail, result)
    | _ => none

def regionConstructorEvents {Extra R Native Other : Type}
    (events : List (RegionEvent Extra R Native Other)) :
    List (I64 × List Native × Except (Sum Error Extra) (Sum (List Native) Other)) :=
  events.filterMap fun event => match event with
    | .construct rank fields result => some (rank, fields, result)
    | _ => none

/-- Call order as a flat prefix invariant. Each conversion uses the same
original positional reference. A selected map can replace only its actual
whole tuple or recursive suffix; an opaque non-tuple tail is splatted once,
using the immediately preceding converted head. Construction is last. -/
def RegionEventOrder {Extra R Native Other : Type} (ranges : List R)
    (events : List (RegionEvent Extra R Native Other)) : Prop :=
  ∀ (k : Nat) (event : RegionEvent Extra R Native Other), events[k]? = some event →
    match event with
    | .convert range _ =>
        ranges[k]? = some range ∧
        ∀ (j : Nat) (earlier : RegionEvent Extra R Native Other),
          j < k → events[j]? = some earlier →
          ∃ input result, earlier = .convert input result
    | .selectedMap actual _ =>
        actual = ranges.drop k ∧ actual ≠ [] ∧
        (k = 0 ∨ (ranges.length < 32 ∧ 3 ≤ actual.length)) ∧
        ∀ (j : Nat) (earlier : RegionEvent Extra R Native Other),
          j < k → events[j]? = some earlier →
          ∃ input result, earlier = .convert input result
    | .splat head tail _ =>
        ∃ initialPart input rest,
          k = initialPart + 2 ∧
          events[initialPart]? = some (.convert input (.ok head)) ∧
          events[initialPart + 1]? = some (.selectedMap rest (.ok (.inr tail)))
    | .construct rank _ _ =>
        ranges ≠ [] ∧ rank.val = (ranges.length : Int) ∧ k + 1 = events.length

/-- Conservation of mapped fields, expressed by a completed conversion
prefix and at most one substituted suffix. It does not rerun tuple-map
recursion or invoke any model helper. Selected non-tuples at the root remain
non-tuples; a recursive non-tuple tail contributes the actual splat result.
-/
def RegionCompletedMapping {Extra R Native Other : Type} (ranges : List R)
    (events : List (RegionEvent Extra R Native Other))
    (mapped : Sum (List (Sum Native Other)) Other) : Prop :=
  let converted := regionConversionValues events
  match regionMapEvents events with
  | [] =>
      converted.length = ranges.length ∧ regionSplatEvents events = [] ∧
        mapped = .inl converted
  | [(actual, .ok (.inl tail))] =>
      actual = ranges.drop converted.length ∧ regionSplatEvents events = [] ∧
        mapped = .inl (converted ++ tail)
  | [(actual, .ok (.inr other))] =>
      actual = ranges.drop converted.length ∧
      ((converted = [] ∧ regionSplatEvents events = [] ∧ mapped = .inr other) ∨
       ∃ initialPart head fields,
         converted = initialPart ++ [head] ∧
         regionSplatEvents events = [(head, other, .ok fields)] ∧
         mapped = .inl (initialPart ++ fields))
  | _ => False

/-- The field type bound is stated positionally, independently of the
model's native-field projection. -/
def RegionNativeTuple {Native Other : Type}
    (fields : List (Sum Native Other)) (native : List Native) : Prop :=
  fields.length = native.length ∧
  ∀ (k : Nat) (value : Sum Native Other), fields[k]? = some value →
    ∃ stored : Native, native[k]? = some stored ∧ value = .inl stored

/-- Type application precedes constructor dispatch and follows every map
effect. A valid bound stores the exact fields or preserves the selected
constructor return; invalid kinds, arities, or field types raise TypeError
without calling a constructor. -/
def RegionFinalBound {Extra R Native Other : Type} (ranges : List R)
    (events : List (RegionEvent Extra R Native Other))
    (mapped : Sum (List (Sum Native Other)) Other)
    (result : Except (Sum Error Extra) (Sum (List Native) Other)) : Prop :=
  match mapped with
  | .inr _ => result = .error (.inl .typeError) ∧ regionConstructorEvents events = []
  | .inl fields =>
      (∃ native : List Native, fields.length = ranges.length ∧ RegionNativeTuple fields native ∧
        (regionConstructorEvents events = [] ∧ result = .ok (.inl native) ∨
         ∃ rank : I64, rank.val = (ranges.length : Int) ∧
           regionConstructorEvents events = [(rank, native, result)])) ∨
      (result = .error (.inl .typeError) ∧ regionConstructorEvents events = [] ∧
        (fields.length ≠ ranges.length ∨
         ∃ (k : Nat) (other : Other), fields[k]? = some (.inr other)))

def RegionObservation {Extra S R Native Other : Type} (ranges : List R) (initial : S)
    (outcome : Option (Except (Sum Error Extra) (Sum (List Native) Other) ×
      (S × List (RegionRecord Extra S R Native Other)))) : Prop :=
  match outcome with
  | none => True
  | some (result, (final, records)) =>
      let events := records.map (fun record => record.2.2)
      ConstructorStateThread initial final records ∧ RegionEventOrder ranges events ∧
      (∀ (k : Nat) (event : RegionEvent Extra R Native Other), events[k]? = some event →
        ∀ error, regionEventError event = some error →
          k + 1 = events.length ∧ result = .error error) ∧
      ((∀ event ∈ events, regionMapError event = none) →
        ∃ mapped, RegionCompletedMapping ranges events mapped ∧
          RegionFinalBound ranges events mapped result)

/-- The full source domain, including custom OrdinalRange conversion,
selected whole/tail maps, non-tuple splatting, selected constructors, aliasing,
arbitrary thrown values, and mutation before a final type-bound error. Wrong
conversion types cannot terminate the conversion prefix early. The only
input premise is constructible Julia tuple arity.
Source: base/multidimensional.jl:294-302; base/tuple.jl:358-401. -/
def OrdinalRegionObservations : Prop :=
  ∀ (Extra S R Native Other : Type)
    (ops : OrdinalRegionOps (ConstructorObservationM Extra S) R Native Other)
    (ranges : List R) (state : S), TupleArity ranges →
    RegionObservation ranges state
      ((regionFromOrdinalRanges (observeOrdinalRegionOps ops) ranges).run (state, []))

open JuliaLean.Registry

/-- Append to the assigned namespace's entriesModels2Group3. -/
def RegionConstructEntries : List Entry := [
  { id := "multidimensional-ordinal-region-constructor-observations",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["CartesianIndices(inds::NTuple{N,OrdinalRange{<:Integer, <:Integer}}) where {N}"],
    statement := "Ordinal-range tuple construction preserves the ordered conversion prefix, genuinely selected whole/tail maps and non-tuple splatting, then checks tuple kind, original arity and every OrdinalRangeInt field before constructor dispatch. All completed map effects survive a type-bound error; selected exceptions, mutations and constructor returns remain exact.",
    source := "base/multidimensional.jl:294-302; base/tuple.jl:358-401",
    status := .todo,
    prop := ``OrdinalRegionObservations, thm := none,
    notes := "All conversion, selected-map, iterator and constructor interfaces are quantified with no correctness laws. Native represents every OrdinalRange{Int,Int} subtype. Covers regionNativeFields and shared tupleMapDispatch, including default finite traversal and selected recursive-tail maps. Tuple arity is the sole input representation premise." },
  { id := "multidimensional-dimension-normalization-observations",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["_convert2ind(sz::Integer)", "_convert2ind(sz::AbstractUnitRange)",
      "_convert2ind(sz::OrdinalRange)"],
    statement := "Integer normalization preserves its oneto call; unit and ordinal normalization read the original range in source order and pass the exact independently typed first/step/last results to colon. Every error stops later calls and retains prior shared-state mutations; success returns the selected oneto or colon result unchanged.",
    source := "base/multidimensional.jl:311-313",
    status := .todo,
    prop := ``DimensionNormalizationObservations, thm := none,
    notes := "Narrow internal composition invariant over all selected callees, arbitrary intermediate types, effects and thrown values, with no geometric correctness assumptions for custom ranges. The separate Bool overload is not substituted for the Integer method body." },
  { id := "multidimensional-native-dimension-normalization",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["_convert2ind(sz::Integer)", "_convert2ind(sz::AbstractUnitRange)",
      "_convert2ind(sz::OrdinalRange)"],
    statement := "For installed native Base range instances, Integer dimensions produce OneTo with stop max(0,size); unit normalization preserves the closed integer interval and start; ordinal normalization preserves the entire integer progression, start and stride, while returning the prescribed UnitRange or StepRange type.",
    source := "base/multidimensional.jl:311-313; base/range.jl:41-55,344-349,428,487-491",
    status := .todo,
    prop := ``NativeDimensionNormalizationCorrect, thm := none,
    notes := "Concrete instantiations reuse installed native observations and OneTo/UnitRange/StepRange constructors. Includes negative sizes, unchecked negative OneTo stops, empty ranges and full-width lazy ranges. RangeConstructible is the installed actual range representation invariant; no numerical or length convenience bound is imposed." }
]

end JuliaLean.Proofs.base.multidimensional.Models2Group3
namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.base.multidimensional.Models2Group3

inductive SingletonIncrementEvent (E R StepValue LastValue Coordinate Valid : Type) where
  | step (range : R) (result : Except E StepValue)
  | add (state : I64) (stride : StepValue) (result : Except E Coordinate)
  | last (range : R) (result : Except E LastValue)
  | notEqual (state : I64) (last : LastValue) (result : Except E Valid)

def singletonIncrementPhase {E R StepValue LastValue Coordinate Valid : Type} :
    SingletonIncrementEvent E R StepValue LastValue Coordinate Valid → Nat
  | .step _ _ => 0
  | .add _ _ _ => 1
  | .last _ _ => 2
  | .notEqual _ _ _ => 3

def singletonIncrementError {E R StepValue LastValue Coordinate Valid : Type} :
    SingletonIncrementEvent E R StepValue LastValue Coordinate Valid → Option E
  | .step _ (.error error) => some error
  | .add _ _ (.error error) => some error
  | .last _ (.error error) => some error
  | .notEqual _ _ (.error error) => some error
  | _ => none

def observeSingletonIncrementOps {E S R StepValue LastValue Coordinate Valid : Type}
    (ops : SingletonIncrementOps (DimensionObservationM E S)
      R StepValue LastValue Coordinate Valid) :
    SingletonIncrementOps
      (DimensionObservationM E
        (S × List (S × S × SingletonIncrementEvent E R StepValue LastValue Coordinate Valid)))
      R StepValue LastValue Coordinate Valid where
  step := fun range => observeDimensionAction (ops.step range) (.step range)
  wrappingAdd := fun state stride =>
    observeDimensionAction (ops.wrappingAdd state stride) (.add state stride)
  last := fun range => observeDimensionAction (ops.last range) (.last range)
  notEqual := fun state last =>
    observeDimensionAction (ops.notEqual state last) (.notEqual state last)

/-- Argument identity and actual data dependencies, without any arithmetic
or observation law for the selected methods. -/
def SingletonIncrementArguments {E R StepValue LastValue Coordinate Valid : Type}
    (state : I64) (range : R)
    (events : List (SingletonIncrementEvent E R StepValue LastValue Coordinate Valid)) : Prop :=
  ∀ event ∈ events, match event with
    | .step actual _ | .last actual _ => actual = range
    | .add actual stride _ =>
        actual = state ∧ .step range (.ok stride) ∈ events
    | .notEqual actual last _ =>
        actual = state ∧ .last range (.ok last) ∈ events

/-- A singleton output is preserved even when validity is false or has a
custom type. Completed operations form the exact source-order prefix; errors
are the last operation's exact error and all state changes remain visible. -/
def SingletonIncrementObservation {E S R StepValue LastValue Coordinate Valid : Type}
    (state : I64) (range : R) (initial : S)
    (outcome : Option (Except E (Valid × List Coordinate) ×
      (S × List (S × S × SingletonIncrementEvent E R StepValue LastValue Coordinate Valid)))) : Prop :=
  match outcome with
  | none => True
  | some (result, (final, records)) =>
      let events := records.map (fun record => record.2.2)
      let phases := events.map singletonIncrementPhase
      DimensionStateThread initial final records ∧
      SingletonIncrementArguments state range events ∧
      (∃ remaining, phases ++ remaining = [0, 1, 2, 3]) ∧
      (∀ (k : Nat) (event : SingletonIncrementEvent E R StepValue LastValue Coordinate Valid),
        events[k]? = some event → ∀ error, singletonIncrementError event = some error →
          k + 1 = events.length ∧ result = .error error) ∧
      match result with
      | .ok (valid, coordinates) =>
          phases = [0, 1, 2, 3] ∧
          ∃ stride last coordinate,
            coordinates = [coordinate] ∧
            .add state stride (.ok coordinate) ∈ events ∧
            .notEqual state last (.ok valid) ∈ events
      | .error error =>
          ∃ event, events.getLast? = some event ∧ singletonIncrementError event = some error

/-- Narrow internal invariant over every native state coordinate, arbitrary
range subtype, all selected callees, all independent intermediate result
types, errors and shared mutations. It imposes no iterator-state membership
or truth-valued-return premise.
Source: base/multidimensional.jl:469-474. -/
def SingletonIncrementObservations : Prop :=
  ∀ (E S R StepValue LastValue Coordinate Valid : Type)
    (ops : SingletonIncrementOps (DimensionObservationM E S)
      R StepValue LastValue Coordinate Valid)
    (state : I64) (range : R) (world : S),
    SingletonIncrementObservation state range world
      ((incrementSingleton (observeSingletonIncrementOps ops) state range).run (world, []))

/-- Installed native range observations and exact native +% primitive. -/
def nativeSingletonIncrementOps :
    SingletonIncrementOps RangeResult OrdinalRange64 I64 I64 I64 Bool where
  step := fun range => .ok (rangeStep range)
  wrappingAdd := fun state stride => .ok (JuliaLean.base.int.addWrap state stride)
  last := fun range => .ok (rangeLast range)
  notEqual := fun state last => .ok (state != last)

/-- The advanced coordinate is congruent to state+stride modulo 2^64.
Validity depends only on equality to the stored stop, so even invalid or
out-of-range continuation coordinates are advanced without an added bounds
test. Includes overflow, empty ranges and every native coordinate.
Source: base/multidimensional.jl:469-474; base/int.jl:93. -/
def NativeSingletonIncrementCorrect : Prop :=
  ∀ (state : I64) (range : OrdinalRange64),
    match incrementSingleton nativeSingletonIncrementOps state range with
    | .ok (valid, [coordinate]) =>
        (valid = true ↔ state.val ≠ (rangeLast range).val) ∧
        (coordinate.val - state.val - (rangeStep range).val) % ((2 : Int) ^ 64) = 0
    | _ => False

theorem nativeSingletonIncrementCorrect_proven :
    Models2Group3.NativeSingletonIncrementCorrect := by
  intro state range
  simp only [Models2Group3.incrementSingleton, Models2Group3.nativeSingletonIncrementOps,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  refine ⟨?_, ?_⟩
  · rw [bne_iff_ne]
    exact not_congr Subtype.ext_iff
  · rw [JuliaLean.base.int.addWrap, JuliaLean.Proofs.base.int.add_int_val]
    have h := wrapInt_sub_self_mod (state.val + (Models1Group5.RangeDependencies.rangeStep range).val)
    have heq : (wrapInt .i64 (state.val + (Models1Group5.RangeDependencies.rangeStep range).val) -
        state.val - (Models1Group5.RangeDependencies.rangeStep range).val) =
        (wrapInt .i64 (state.val + (Models1Group5.RangeDependencies.rangeStep range).val) -
        (state.val + (Models1Group5.RangeDependencies.rangeStep range).val)) := by omega
    rw [heq]
    exact h

/-- Embed size observations into the independent tuple-map trace language.
All tuple fields remain arbitrary V values; only the observation tag is added.
-/
def sizeMappingTag {V Other : Type} :
    Sum (List V) Other → Sum (List (Sum V Other)) Other
  | .inl fields => .inl (fields.map (Sum.inl : V → Sum V Other))
  | .inr other => .inr other

def observeRegionSizeOps {Extra S R V Other : Type}
    (ops : TupleMapOps (ConstructorObservationM Extra S) R V Other) :
    TupleMapOps
      (ConstructorObservationM Extra (S × List (RegionRecord Extra S R V Other))) R V Other where
  element := fun range =>
    observeConstructorAction (ops.element range) fun result =>
      .convert range (result.map (Sum.inl : V → Sum V Other))
  selected := fun _ ranges => (ops.selected ops.element ranges).map fun action =>
    observeConstructorAction action fun result => .selectedMap ranges (result.map sizeMappingTag)
  applyIterateOther := fun head tail =>
    observeConstructorAction (ops.applyIterateOther head tail) fun result =>
      .splat (.inl head) tail (result.map (fun fields =>
        fields.map (Sum.inl : V → Sum V Other)))

/-- No result validation follows size's map. The selected map's raw return
is preserved, and default traversal preserves all positional length results.
The tuple-map trace describes a conversion prefix and substituted suffix,
without repeating the tuple recursion or supplying a length law. -/
def RegionSizeObservation {Extra S R V Other : Type} (ranges : List R) (initial : S)
    (outcome : Option (Except (Sum Error Extra) (Sum (List V) Other) ×
      (S × List (RegionRecord Extra S R V Other)))) : Prop :=
  match outcome with
  | none => True
  | some (result, (final, records)) =>
      let events := records.map (fun record => record.2.2)
      ConstructorStateThread initial final records ∧ RegionEventOrder ranges events ∧
      regionConstructorEvents events = [] ∧
      (∀ (k : Nat) (event : RegionEvent Extra R V Other), events[k]? = some event →
        ∀ error, regionEventError event = some error →
          k + 1 = events.length ∧ result = .error error) ∧
      match result with
      | .ok value => RegionCompletedMapping ranges events (sizeMappingTag value)
      | .error error =>
          ∃ event, events.getLast? = some event ∧ regionEventError event = some error

/-- Full stored-range domain, including custom lengths of arbitrary types,
genuinely selected whole/tail maps, selected calls to the received length
function, non-tuple splats, arbitrary exceptions, and shared mutations.
Only actual Julia tuple arity is assumed.
Source: base/multidimensional.jl:488; base/tuple.jl:358-401. -/
def RegionSizeObservations : Prop :=
  ∀ (Extra S R V Other : Type)
    (ops : TupleMapOps (ConstructorObservationM Extra S) R V Other)
    (ranges : List R) (state : S), TupleArity ranges →
    RegionSizeObservation ranges state
      ((regionSizeOpen (observeRegionSizeOps ops) ranges).run (state, []))

def nativeRegionSizeOps : TupleMapOps RangeResult OrdinalRange64 I64 Empty where
  element := rangeLength
  selected := fun _ _ => none
  applyIterateOther := fun _ impossible => nomatch impossible

/-- Independent native machine-count contract. Unchecked OneTo reports its
stored signed stop; other valid ranges report their mathematical number of
points modulo 2^64, including full-width lazy ranges. -/
def SizeMachineAxisCount (range : OrdinalRange64) (count : I64) : Prop :=
  match range with
  | .oneTo value => count = value.stop
  | .unit _ | .stepped _ =>
      (count.val - (rangeCardinality range : Int)) % ((2 : Int) ^ 64) = 0

/-- Per-dimension shape follows the stored range order, with exact signed
machine counts. Actual range representation and tuple-arity invariants are
the only premises; no range-cardinality or no-overflow premise is added.
Source: base/multidimensional.jl:488; base/range.jl:794-830. -/
def NativeRegionSizeCorrect : Prop :=
  ∀ ranges : List OrdinalRange64, TupleArity ranges →
    (∀ range ∈ ranges, RangeConstructible range) →
    match regionSizeOpen nativeRegionSizeOps ranges with
    | .ok (.inl dimensions) =>
        dimensions.length = ranges.length ∧
        ∀ (k : Nat) (range : OrdinalRange64), ranges[k]? = some range →
          ∃ count : I64, dimensions[k]? = some count ∧ SizeMachineAxisCount range count
    | _ => False

theorem nativeRegionSizeCorrect_proven :
    Models2Group3.NativeRegionSizeCorrect := by
  intro ranges _ hconst
  unfold Models2Group3.regionSizeOpen
  rw [tupleMapDispatch_ok Models2Group3.nativeRegionSizeOps
    Models1Group5.Topic9.ctor7_machineCount (fun _ _ => rfl) ranges
    (fun r hr => (Models1Group5.Topic9.ctor7_count_correct
      Models1Group5.Topic9.scalar7_range_count r (hconst r hr)).1)]
  refine ⟨List.length_map .., ?_⟩
  intro k range hk
  refine ⟨Models1Group5.Topic9.ctor7_machineCount range, ?_, ?_⟩
  · simp only [List.getElem?_map, hk, Option.map_some]
  · exact (Models1Group5.Topic9.ctor7_count_correct
      Models1Group5.Topic9.scalar7_range_count range
      (hconst range (List.mem_of_getElem? hk))).2

open JuliaLean.Registry

def NavigationEntries : List Entry := [
  { id := "multidimensional-singleton-increment-observations",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["__inc(state::Tuple{Int}, indices::Tuple{OrdinalRangeInt})"],
    statement := "Singleton increment performs step and wrapping addition before last and inequality, retaining the original range and state arguments, actual intermediate results, shared mutations and exact errors. Success returns the inequality result and the one advanced coordinate without imposing Bool or Int result assertions.",
    source := "base/multidimensional.jl:469-474",
    status := .proven, prop := ``SingletonIncrementObservations, thm := some `JuliaLean.Proofs.base.multidimensional.Models2Group3.singletonIncrementObservations_proven },
  { id := "multidimensional-native-singleton-increment",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["__inc(state::Tuple{Int}, indices::Tuple{OrdinalRangeInt})"],
    statement := "For native Base ranges, singleton increment always advances the coordinate by the stride modulo 2^64, while validity is exactly inequality of the original coordinate and stored stop; no bounds check is invented.",
    source := "base/multidimensional.jl:469-474; base/int.jl:93",
    status := .proven, prop := ``NativeSingletonIncrementCorrect, thm := some ``nativeSingletonIncrementCorrect_proven,
    notes := "Uses installed native range observations and addWrap. Includes every native state, empty ranges, overflow, and invalid continuation coordinates." },
  { id := "multidimensional-region-size-observations",
    juliaFile := "base/multidimensional.jl", juliaFns := ["size(iter::CartesianIndices)"],
    statement := "CartesianIndices size preserves the source-order tuple-map prefix and any genuinely selected whole/tail map on the actual length function, returning its raw tuple or non-tuple result without added validation. Exact errors and all shared-state effects are retained.",
    source := "base/multidimensional.jl:488; base/tuple.jl:358-401",
    status := .todo, prop := ``RegionSizeObservations, thm := none,
    notes := "Quantifies over all length and selected-map callees without correctness laws. Covers the shared tupleMapDispatch helper and arbitrary result types, recursive-tail map overrides, non-tuple tail splats, aliasing and throws." },
  { id := "multidimensional-native-region-size",
    juliaFile := "base/multidimensional.jl", juliaFns := ["size(iter::CartesianIndices)"],
    statement := "Native CartesianIndices dimensions retain positional range order and signed machine counts: unchecked OneTo returns its stored stop, while UnitRange and StepRange counts are congruent to mathematical cardinality modulo 2^64.",
    source := "base/multidimensional.jl:488; base/range.jl:794-830",
    status := .proven, prop := ``NativeRegionSizeCorrect, thm := some ``nativeRegionSizeCorrect_proven,
    notes := "Concrete instance calls installed rangeLength. Only actual tuple and range representation invariants are assumed; huge lazy ranges, wrapped lengths, and negative unchecked OneTo stops remain in the domain." }
]

end JuliaLean.Proofs.base.multidimensional.Models2Group3

/- Append after Constructor, RegionConstruct, and Navigation statements. -/
namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.base.multidimensional.Models2Group3

inductive MapConstructionEvent (Extra R Field Other Out : Type) where
  | mapping (event : RegionEvent Extra R Field Other)
  | tupleConstructor (fields : List Field) (result : Except (Sum Error Extra) Out)
  | otherConstructor (value : Other) (result : Except (Sum Error Extra) Out)

def mapConstructionError {Extra R Field Other Out : Type} :
    MapConstructionEvent Extra R Field Other Out → Option (Sum Error Extra)
  | .mapping event => regionEventError event
  | .tupleConstructor _ (.error error) => some error
  | .otherConstructor _ (.error error) => some error
  | _ => none

def observeMappedConstructorOps {Extra S R Field Other Out : Type}
    (ops : MappedConstructorOps (ConstructorObservationM Extra S) R Field Other Out) :
    MappedConstructorOps
      (ConstructorObservationM Extra
        (S × List (S × S × MapConstructionEvent Extra R Field Other Out)))
      R Field Other Out where
  mapping := {
    element := fun range =>
      observeConstructorAction (ops.mapping.element range) fun result =>
        .mapping (.convert range (result.map (Sum.inl : Field → Sum Field Other)))
    selected := fun _ ranges =>
      (ops.mapping.selected ops.mapping.element ranges).map fun action =>
        observeConstructorAction action fun result =>
          .mapping (.selectedMap ranges (result.map sizeMappingTag))
    applyIterateOther := fun head tail =>
      observeConstructorAction (ops.mapping.applyIterateOther head tail) fun result =>
        .mapping (.splat (.inl head) tail
          (result.map (fun fields => fields.map (Sum.inl : Field → Sum Field Other)))) }
  tupleConstructor := fun fields =>
    observeConstructorAction (ops.tupleConstructor fields) (.tupleConstructor fields)
  otherConstructor := fun value =>
    observeConstructorAction (ops.otherConstructor value) (.otherConstructor value)

/-- Flat tuple-map conservation plus a final argument/result observation.
The constructor sees the exact completed map output; its own dispatch body
is not repeated or constrained. The only closed output case is the actual
empty tuple, which uses the installed concrete empty constructor. -/
def MapConstructionObservation {Extra S R Field Other Out : Type}
    (ranges : List R) (empty : Out) (initial : S)
    (outcome : Option (Except (Sum Error Extra) Out ×
      (S × List (S × S × MapConstructionEvent Extra R Field Other Out)))) : Prop :=
  match outcome with
  | none => True
  | some (result, (final, records)) =>
      let events := records.map (fun record => record.2.2)
      let mappedEvents := events.filterMap fun event => match event with
        | .mapping mapped => some mapped
        | _ => none
      let constructorEvents := events.filterMap fun event => match event with
        | .mapping _ => none
        | other => some other
      ConstructorStateThread initial final records ∧
      RegionEventOrder ranges mappedEvents ∧ regionConstructorEvents mappedEvents = [] ∧
      events = mappedEvents.map MapConstructionEvent.mapping ++ constructorEvents ∧
      (∀ (k : Nat) (event : MapConstructionEvent Extra R Field Other Out),
        events[k]? = some event → ∀ error, mapConstructionError event = some error →
          k + 1 = events.length ∧ result = .error error) ∧
      ((∀ event ∈ mappedEvents, regionEventError event = none) →
        ∃ mapped : Sum (List Field) Other,
          RegionCompletedMapping ranges mappedEvents (sizeMappingTag mapped) ∧
          match mapped with
          | .inl [] => constructorEvents = [] ∧ result = .ok empty
          | .inl fields => constructorEvents = [.tupleConstructor fields result]
          | .inr value => constructorEvents = [.otherConstructor value result])

/-- Complete mixed-dimension and mapped step/first/last domains. The argument
types of downstream constructors remain genuinely unfixed. All mapping and
constructor callees are quantified without correctness laws; tuple arity is
the only premise. Includes custom non-tuple map returns, exceptions, mutation
and delayed constructor effects.
Source: base/multidimensional.jl:305-306,491-494. -/
def MappedConstructorObservations : Prop :=
  (∀ (Extra S R Field Other Value : Type)
    (ops : MappedConstructorOps (ConstructorObservationM Extra S)
      R Field Other (Sum CIs Value)) (ranges : List R) (state : S), TupleArity ranges →
    MapConstructionObservation ranges (.inl cartesianIndicesEmpty) state
      ((regionFromMixedGeneric (observeMappedConstructorOps ops) ranges).run (state, []))) ∧
  (∀ (Extra S R Field Other Value : Type)
    (ops : MappedConstructorOps (ConstructorObservationM Extra S)
      R Field Other (Sum CI Value)) (ranges : List R) (state : S), TupleArity ranges →
    let observed := observeMappedConstructorOps ops
    MapConstructionObservation ranges (.inl []) state
      ((regionStepGeneric observed ranges).run (state, [])) ∧
    MapConstructionObservation ranges (.inl []) state
      ((regionFirstGeneric observed ranges).run (state, [])) ∧
    MapConstructionObservation ranges (.inl []) state
      ((regionLastGeneric observed ranges).run (state, [])))

inductive ArrayRegionEvent (E A Axes Out : Type) where
  | axes (array : A) (result : Except E Axes)
  | construct (axes : Axes) (result : Except E Out)

def observeArrayRegionOps {E S A Axes Out : Type}
    (ops : ArrayRegionOps (DimensionObservationM E S) A Axes Out) :
    ArrayRegionOps
      (DimensionObservationM E (S × List (S × S × ArrayRegionEvent E A Axes Out)))
      A Axes Out where
  axes := fun array => observeDimensionAction (ops.axes array) (.axes array)
  construct := fun axes => observeDimensionAction (ops.construct axes) (.construct axes)

/-- Exactly one axes observation precedes constructor dispatch; its exact
returned identity is retained. The state at a constructor call includes all
axes mutations, and either error is propagated without later calls. -/
def ArrayRegionObservation {E S A Axes Out : Type} (array : A) (initial : S)
    (outcome : Option (Except E Out ×
      (S × List (S × S × ArrayRegionEvent E A Axes Out)))) : Prop :=
  match outcome with
  | none => True
  | some (result, (final, records)) =>
      match result with
      | .ok value =>
          ∃ axes middle,
            records = [(initial, middle, .axes array (.ok axes)),
              (middle, final, .construct axes (.ok value))]
      | .error error =>
          records = [(initial, final, .axes array (.error error))] ∨
          ∃ axes middle,
            records = [(initial, middle, .axes array (.ok axes)),
              (middle, final, .construct axes (.error error))]

/-- Both abstract-array methods retain arbitrary axes types, constructor
results, effects and thrown values. Neither demands a tuple-valued axes
method nor a CartesianIndices-valued custom constructor.
Source: base/multidimensional.jl:308,435. -/
def ArrayRegionObservations : Prop :=
  ∀ (E S A Axes Out : Type) (ops : ArrayRegionOps (DimensionObservationM E S) A Axes Out)
    (array : A) (state : S),
    let observed := observeArrayRegionOps ops
    ArrayRegionObservation array state ((regionFromArrayGeneric observed array).run (state, [])) ∧
    ArrayRegionObservation array state ((eachindexArrayGeneric observed array).run (state, []))

private theorem arrayRegionBody (E S A Axes Out : Type)
    (ops : ArrayRegionOps (DimensionObservationM E S) A Axes Out) (array : A) (state : S) :
    ArrayRegionObservation array state
      ((regionFromArrayGeneric (observeArrayRegionOps ops) array).run (state, [])) := by
  unfold regionFromArrayGeneric observeArrayRegionOps
  simp only [observeDimensionAction_bind_run]
  cases h : (ops.axes array).run state with
  | none => simp [h, ArrayRegionObservation]
  | some pair =>
    rcases pair with ⟨reply, middle⟩
    cases reply with
    | error error => simp [h, ArrayRegionObservation]
    | ok axes =>
      simp only [h, List.nil_append]
      unfold observeDimensionAction
      simp only [ExceptT.run_mk]
      cases h2 : (ops.construct axes).run middle with
      | none => trivial
      | some pair =>
        rcases pair with ⟨reply, final⟩
        cases reply with
        | error error => exact Or.inr ⟨axes, middle, rfl⟩
        | ok value => exact ⟨axes, middle, rfl⟩

theorem arrayRegionObservations_proven : ArrayRegionObservations := by
  intro E S A Axes Out ops array state
  exact ⟨arrayRegionBody E S A Axes Out ops array state,
    arrayRegionBody E S A Axes Out ops array state⟩

/-- Concrete native dimension normalization and installed native-range
construction. No supplied callee law is used by the mathematical property. -/
def nativeMixedRegionOps :
    MappedConstructorOps RangeResult I64 OrdinalRange64 Empty (Sum CIs Region64) where
  mapping := {
    element := normalizeIntegerDimension nativeIntegerDimensionOps
    selected := fun _ _ => none
    applyIterateOther := fun _ impossible => nomatch impossible }
  tupleConstructor := fun fields => Sum.inr <$> regionFromRanges fields
  otherConstructor := fun impossible => nomatch impossible

/-- The known empty constructor keeps rank zero. Every other native size
becomes a OneTo whose point count is max(0,size), in its original position.
All Int64 sizes, including negative and extreme values, are admitted.
Source: base/multidimensional.jl:305-306,311; base/range.jl:487-491. -/
def NativeMixedRegionCorrect : Prop :=
  ∀ sizes : CI, TupleArity sizes →
    match regionFromMixedGeneric nativeMixedRegionOps sizes with
    | .ok (.inl empty) => sizes = [] ∧ empty = []
    | .ok (.inr ranges) =>
        sizes ≠ [] ∧ ranges.length = sizes.length ∧
        ∀ (k : Nat) (size : I64), sizes[k]? = some size →
          ∃ value : JuliaLean.base.range.OneTo I64,
            ranges[k]? = some (.oneTo value) ∧ value.stop.val = max 0 size.val
    | .error _ => False

theorem nativeMixedRegionCorrect_proven :
    Models2Group3.NativeMixedRegionCorrect := by
  intro sizes _
  let clamp (s : I64) : I64 := if JuliaLean.base.int.ltSame (int 0) s then s else int 0
  have honeto (s : I64) :
      Models2Group3.normalizeIntegerDimension Models2Group3.nativeIntegerDimensionOps s =
        .ok (.oneTo ⟨clamp s⟩) := rfl
  have hclamp_val (s : I64) : (clamp s).val = max 0 s.val := by
    have h0 : (int 0).val = 0 := by decide
    change (if JuliaLean.base.int.ltSame (int 0) s then s else int 0).val = max 0 s.val
    rw [Models1Group5.Topic9.scalar7_ltSame, h0]
    by_cases hp : 0 < s.val
    · simp only [hp, decide_true, ↓reduceIte]; omega
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, h0]; omega
  unfold Models2Group3.regionFromMixedGeneric Models2Group3.mapThenConstruct
  rw [tupleMapDispatch_ok Models2Group3.nativeMixedRegionOps.mapping
    (fun s => .oneTo ⟨clamp s⟩) (fun _ _ => rfl) sizes (fun s _ => honeto s)]
  cases sizes with
  | nil => exact ⟨rfl, rfl⟩
  | cons s ss =>
      simp only [List.map_cons, Bind.bind, Except.bind,
        Models2Group3.nativeMixedRegionOps, Models1Group5.regionFromRanges,
        Functor.map, Except.map, List.map_id_fun, id_eq]
      refine ⟨List.cons_ne_nil s ss, by simp [List.length_map], ?_⟩
      intro k size hk
      refine ⟨⟨clamp size⟩, ?_, hclamp_val size⟩
      cases k with
      | zero => injection hk with hk; subst hk; rfl
      | succ k => simp only [List.getElem?_cons_succ] at hk ⊢; simp [List.getElem?_map, hk]

def nativeArrayRegionOps : ArrayRegionOps RegionResult Region64 Region64 Region64 where
  axes := regionAxes
  construct := regionFromRanges

def NativeArrayRegionShape (original result : Region64) : Prop :=
  result.length = original.length ∧
  ∀ (k : Nat) (range : OrdinalRange64), original[k]? = some range →
    ∃ value : JuliaLean.base.range.OneTo I64,
      result[k]? = some (.oneTo value) ∧ SizeMachineAxisCount range value.stop

/-- On installed native CartesianIndices arrays, both wrappers return the
actual unchecked OneTo axes. Signed overflow and negative unchecked OneTo
stops are preserved instead of being clamped by a new constructor.
Source: base/multidimensional.jl:308,387,435; base/range.jl:503,794-830. -/
def NativeArrayRegionCorrect : Prop :=
  ∀ original : Region64, TupleArity original →
    (∀ range ∈ original, RangeConstructible range) →
    (match regionFromArrayGeneric nativeArrayRegionOps original with
     | .ok result => NativeArrayRegionShape original result
     | .error _ => False) ∧
    (match eachindexArrayGeneric nativeArrayRegionOps original with
     | .ok result => NativeArrayRegionShape original result
     | .error _ => False)

theorem nativeArrayRegionCorrect_proven :
    Models2Group3.NativeArrayRegionCorrect := by
  intro original harity hconst
  have ha : Models1Group5.RegionDomain original := ⟨harity, hconst⟩
  have h := Models1Group5.Topic9.ctor7_array_indices_from_counts
    Models1Group5.Topic9.scalar7_range_count original ha
  refine ⟨?_, ?_⟩
  · have h1 := h.1
    change match Models1Group5.regionFromArray original with
      | .ok result => Models2Group3.NativeArrayRegionShape original result
      | .error _ => False
    cases hr : Models1Group5.regionFromArray original with
    | error _ => rw [hr] at h1; exact h1
    | ok res =>
        rw [hr] at h1
        refine ⟨h1.2.1, fun k range hk => ?_⟩
        obtain ⟨count, hax, hc⟩ := h1.2.2 k range hk
        exact ⟨⟨count⟩, hax, hc⟩
  · have h2 := h.2
    change match Models1Group5.eachindexRegion original with
      | .ok result => Models2Group3.NativeArrayRegionShape original result
      | .error _ => False
    cases hr : Models1Group5.eachindexRegion original with
    | error _ => rw [hr] at h2; exact h2
    | ok res =>
        rw [hr] at h2
        refine ⟨h2.2.1, fun k range hk => ?_⟩
        obtain ⟨count, hax, hc⟩ := h2.2.2 k range hk
        exact ⟨⟨count⟩, hax, hc⟩

def nativeMappedCoordinateOps (observe : OrdinalRange64 → I64) :
    MappedConstructorOps RegionResult OrdinalRange64 I64 Empty (Sum CI Empty) where
  mapping := {
    element := fun range => .ok (observe range)
    selected := fun _ _ => none
    applyIterateOther := fun _ impossible => nomatch impossible }
  tupleConstructor := fun fields =>
    Sum.inl <$> cartesianTuple (cartesianInner (fun value : I64 => pure value)) fields
  otherConstructor := fun impossible => nomatch impossible

inductive NativeRangeObservation where
  | first | step | last

/-- Mathematical stored-field observations, including the exact stored stop
of empty ranges. No reconstructed cardinality is substituted for last. -/
def NativeRangeObservedValue (kind : NativeRangeObservation) (range : OrdinalRange64) : Int :=
  match kind, range with
  | .first, .oneTo _ => 1
  | .first, .unit value => value.start.val
  | .first, .stepped value => value.start.val
  | .step, .oneTo _ | .step, .unit _ => 1
  | .step, .stepped value => value.step.val
  | .last, .oneTo value => value.stop.val
  | .last, .unit value => value.stop.val
  | .last, .stepped value => value.stop.val

def NativeMappedCoordinates (kind : NativeRangeObservation) (ranges : Region64)
    (outcome : RegionResult (Sum CI Empty)) : Prop :=
  match outcome with
  | .ok (.inl coordinates) =>
      coordinates.length = ranges.length ∧
      ∀ (k : Nat) (range : OrdinalRange64), ranges[k]? = some range →
        ∃ coordinate : I64, coordinates[k]? = some coordinate ∧
          coordinate.val = NativeRangeObservedValue kind range
  | _ => False

/-- Independent positional native contract for each mapped coordinate
method, including rank zero, all stored endpoint values, and empty ranges.
Source: base/multidimensional.jl:491-494; base/range.jl:735-736,867-868,877. -/
def NativeMappedCoordinatesCorrect : Prop :=
  ∀ ranges : Region64, TupleArity ranges →
    NativeMappedCoordinates .step ranges
      (regionStepGeneric (nativeMappedCoordinateOps rangeStep) ranges) ∧
    NativeMappedCoordinates .first ranges
      (regionFirstGeneric (nativeMappedCoordinateOps rangeFirst) ranges) ∧
    NativeMappedCoordinates .last ranges
      (regionLastGeneric (nativeMappedCoordinateOps rangeLast) ranges)

theorem mapThenConstruct_native (observe : Models1Group5.RangeDependencies.OrdinalRange64 → I64)
    (ranges : Models1Group5.Region64) :
    Models2Group3.mapThenConstruct (Models2Group3.nativeMappedCoordinateOps observe)
      (Sum.inl <$> cartesianTuple (cartesianInner (fun value : I64 => pure value)) []) ranges =
      .ok (.inl (ranges.map observe)) := by
  unfold Models2Group3.mapThenConstruct
  rw [tupleMapDispatch_ok (Models2Group3.nativeMappedCoordinateOps observe).mapping
    observe (fun _ _ => rfl) ranges (fun _ _ => rfl)]
  cases h : ranges.map observe with
  | nil => rfl
  | cons x xs =>
      change (Sum.inl <$> cartesianTuple (cartesianInner (fun value : I64 => pure value)) (x :: xs)) =
        Except.ok (.inl (x :: xs))
      unfold cartesianTuple cartesianInner
      rw [Models1Group5.Topic9.ctor7_mapM_ok (fun value : I64 => (pure value : Models1Group5.RangeDependencies.RangeResult I64)) id (x :: xs) (fun _ _ => rfl)]
      simp [List.map_id]
      rfl

theorem nativeMappedCoordinatesCorrect_proven :
    Models2Group3.NativeMappedCoordinatesCorrect := by
  intro ranges _
  have hstep (r : Models1Group5.RangeDependencies.OrdinalRange64) :
      (Models1Group5.RangeDependencies.rangeStep r).val =
        Models2Group3.NativeRangeObservedValue .step r := by
    cases r with
    | oneTo _ => change (JuliaLean.base.int.sub (int 1) (int 0)).val = 1; decide
    | unit _ => change (JuliaLean.base.int.sub (int 1) (int 0)).val = 1; decide
    | stepped _ => rfl
  have hfirst (r : Models1Group5.RangeDependencies.OrdinalRange64) :
      (Models1Group5.RangeDependencies.rangeFirst r).val =
        Models2Group3.NativeRangeObservedValue .first r := by
    cases r with
    | oneTo _ => change (int 1).val = 1; decide
    | unit _ => rfl
    | stepped _ => rfl
  have hlast (r : Models1Group5.RangeDependencies.OrdinalRange64) :
      (Models1Group5.RangeDependencies.rangeLast r).val =
        Models2Group3.NativeRangeObservedValue .last r := by
    cases r <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold Models2Group3.regionStepGeneric
    rw [mapThenConstruct_native]
    refine ⟨List.length_map .., ?_⟩
    intro k range hk
    exact ⟨_, by simp [List.getElem?_map, hk], hstep range⟩
  · unfold Models2Group3.regionFirstGeneric
    rw [mapThenConstruct_native]
    refine ⟨List.length_map .., ?_⟩
    intro k range hk
    exact ⟨_, by simp [List.getElem?_map, hk], hfirst range⟩
  · unfold Models2Group3.regionLastGeneric
    rw [mapThenConstruct_native]
    refine ⟨List.length_map .., ?_⟩
    intro k range hk
    exact ⟨_, by simp [List.getElem?_map, hk], hlast range⟩

open JuliaLean.Registry

def DispatchRecoveryEntries : List Entry := [
  { id := "multidimensional-mapped-constructor-observations",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["CartesianIndices(inds::NTuple{N,Union{<:Integer,OrdinalRange{<:Integer}}}) where {N}",
      "Base.step(iter::CartesianIndices)", "first(iter::CartesianIndices)", "last(iter::CartesianIndices)"],
    statement := "Mixed-dimension construction and region step/first/last complete the actual tuple map before passing its exact result to constructor dispatch on the unfixed returned type. Empty-tuple construction is concrete; arbitrary other constructor results, errors and shared-state mutations are preserved without added assertions.",
    source := "base/multidimensional.jl:305-306,491-494; base/tuple.jl:358-401",
    status := .todo, prop := ``MappedConstructorObservations, thm := none,
    notes := "All open mapping and downstream constructor callees are quantified without correctness laws. Covers mapThenConstruct and shared tupleMapDispatch, including recursive-tail dispatch and selected non-tuple map returns. Unknown-result dispatch is allowed by PROMPT; it is not replaced by exhaustive runtime constructor emulation." },
  { id := "multidimensional-array-region-observations",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["CartesianIndices(A::AbstractArray)", "eachindex(::IndexCartesian, A::AbstractArray)"],
    statement := "Array-to-region construction and single-array Cartesian eachindex call axes once, then constructor dispatch on exactly its actual returned object. Both calls retain arbitrary types, exceptions, returns and shared-state mutations; an axes failure prevents construction.",
    source := "base/multidimensional.jl:308,435",
    status := .proven, prop := ``ArrayRegionObservations, thm := some ``arrayRegionObservations_proven,
    notes := "The source fixes neither the concrete AbstractArray subtype nor its axes result type. Both selected calls are legal open dispatch leaves, with no correctness assumptions and no tuple-return premise." },
  { id := "multidimensional-native-mixed-region",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["CartesianIndices(inds::NTuple{N,Union{<:Integer,OrdinalRange{<:Integer}}}) where {N}"],
    statement := "Native integer dimensions retain their order and become OneTo ranges with stop max(0,size); empty dimensions produce the concrete rank-zero region.",
    source := "base/multidimensional.jl:305-306,311; base/range.jl:487-491",
    status := .proven, prop := ``NativeMixedRegionCorrect, thm := some ``nativeMixedRegionCorrect_proven,
    notes := "Concrete instance uses the completed Integer normalization model with installed oneto and the installed native range constructor. Every native size and constructible tuple arity is covered." },
  { id := "multidimensional-native-array-region",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["CartesianIndices(A::AbstractArray)", "eachindex(::IndexCartesian, A::AbstractArray)"],
    statement := "For native CartesianIndices arrays, construction and Cartesian eachindex preserve the exact unchecked OneTo machine axes, including wrapped counts and negative stored stops.",
    source := "base/multidimensional.jl:308,387,435; base/range.jl:503,794-830",
    status := .proven, prop := ``NativeArrayRegionCorrect, thm := some ``nativeArrayRegionCorrect_proven,
    notes := "Concrete instance reuses installed regionAxes and regionFromRanges. Only actual tuple and range representation invariants are assumed; no cardinality bound or clamping is introduced." },
  { id := "multidimensional-native-mapped-coordinates",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["Base.step(iter::CartesianIndices)", "first(iter::CartesianIndices)", "last(iter::CartesianIndices)"],
    statement := "Native region step, first and last return CartesianIndex coordinates in stored range order, preserving the exact native stride, start and stored stop of each range, including empty ranges and rank zero.",
    source := "base/multidimensional.jl:491-494; base/range.jl:735-736,867-868,877",
    status := .proven, prop := ``NativeMappedCoordinatesCorrect, thm := some ``nativeMappedCoordinatesCorrect_proven,
    notes := "Concrete range observations and native CartesianIndex construction use installed models. The independent expected values are mathematical stored-field values, not calls to the newly modelled map composition." }
]

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

abbrev RegionPredicateException (E : Type) := Sum (Sum Error JuliaLean.base.range.Exc) E
abbrev RegionPredicateM (E S : Type) := ExceptT (RegionPredicateException E) (StateT S Option)

local instance regionPredicateError {E S : Type} : MonadExceptOf Error (RegionPredicateM E S) where
  throw error := ExceptT.mk fun state => some (.error (.inl (.inl error)), state)
  tryCatch action handler := ExceptT.mk fun state =>
    match action.run state with
    | none => none
    | some (.ok value, state') => some (.ok value, state')
    | some (.error (.inl (.inl error)), state') => (handler error).run state'
    | some (.error error, state') => some (.error error, state')

local instance regionPredicateRangeError {E S : Type} :
    MonadExceptOf JuliaLean.base.range.Exc (RegionPredicateM E S) where
  throw error := ExceptT.mk fun state => some (.error (.inl (.inr error)), state)
  tryCatch action handler := ExceptT.mk fun state =>
    match action.run state with
    | none => none
    | some (.ok value, state') => some (.ok value, state')
    | some (.error (.inl (.inr error)), state') => (handler error).run state'
    | some (.error error, state') => some (.error error, state')

def observeRegionPredicateAction {E S Event A : Type}
    (action : RegionPredicateM E S A) (event : Except (RegionPredicateException E) A → Event) :
    RegionPredicateM E (S × List (S × S × Event)) A :=
  ExceptT.mk fun (state, events) =>
    match action.run state with
    | none => none
    | some (result, state') =>
        some (result, (state', events ++ [(state, state', event result)]))

inductive RegionAllEvent (E O T : Type) where
  | identity (value : O) (result : Except (RegionPredicateException E) (RegionTruth O))
  | ismissing (value : O) (result : Except (RegionPredicateException E) (RegionTruth O))
  | one (fields : List (RegionTruth O)) (result : Except (RegionPredicateException E) (RegionTruth O))
  | two (fields : List (RegionTruth O)) (result : Except (RegionPredicateException E) (RegionTruth O))
  | loop (fields : List (RegionTruth O)) (result : Except (RegionPredicateException E) (RegionTruth O))
  | recursive (missing : Bool) (fields : List (RegionTruth O))
      (result : Except (RegionPredicateException E) (RegionTruth O))
  | other (value : T) (result : Except (RegionPredicateException E) (RegionTruth O))

/-- Selected overloads are observed atomically, including any calls they
make through the original identity function received as an argument. -/
def observeRegionAllOps {E S Event Tag O T : Type}
    (inject : RegionAllEvent E O T → Event) (ops : RegionAllOps (RegionPredicateM E S) Tag O T) :
    RegionAllOps (RegionPredicateM E (S × List (S × S × Event))) Tag O T where
  otherType := ops.otherType
  identity := fun value => observeRegionPredicateAction (ops.identity value) (fun r => inject (.identity value r))
  ismissing := fun value => observeRegionPredicateAction (ops.ismissing value) (fun r => inject (.ismissing value r))
  selectedOne := fun fields => (ops.selectedOne fields).map fun action =>
    observeRegionPredicateAction action (fun r => inject (.one fields r))
  selectedTwo := fun _ fields => (ops.selectedTwo (regionTruthIdentity ops) fields).map fun action =>
    observeRegionPredicateAction action (fun r => inject (.two fields r))
  selectedLoop := fun _ fields => (ops.selectedLoop (regionTruthIdentity ops) fields).map fun action =>
    observeRegionPredicateAction action (fun r => inject (.loop fields r))
  selectedRecursive := fun _ missing fields =>
    (ops.selectedRecursive (regionTruthIdentity ops) missing fields).map fun action =>
      observeRegionPredicateAction action (fun r => inject (.recursive missing fields r))
  otherAll := fun value => observeRegionPredicateAction (ops.otherAll value) (fun r => inject (.other value r))

def regionAllEventResult {E O T : Type} : RegionAllEvent E O T →
    Except (RegionPredicateException E) (RegionTruth O)
  | .identity _ result | .ismissing _ result | .one _ result | .two _ result
  | .loop _ result | .recursive _ _ result | .other _ result => result

def regionAllDirectResult {E O T : Type} : RegionAllEvent E O T →
    Option (Except (RegionPredicateException E) (RegionTruth O))
  | .one _ result | .two _ result | .loop _ result | .recursive _ _ result | .other _ result => some result
  | _ => none

def regionTruthOthers {O : Type} (fields : List (RegionTruth O)) : List O :=
  fields.filterMap fun field => match field with | .other other => some other | _ => none

def regionAllIdentityCalls {E O T : Type} (events : List (RegionAllEvent E O T)) : List O :=
  events.filterMap fun event => match event with | .identity other _ => some other | _ => none

/-- Input identity references form a prefix; custom ismissing sees exactly
the value just returned by identity. Selected root all methods get the whole
tuple; selected recursion gets an actual suffix. Any selected result is the
final result, including arbitrary non-Bool values. -/
def RegionAllCallOrder {E O T : Type} (fields : List (RegionTruth O))
    (events : List (RegionAllEvent E O T))
    (result : Except (RegionPredicateException E) (RegionTruth O)) : Prop :=
  (∃ rest, regionTruthOthers fields = regionAllIdentityCalls events ++ rest) ∧
  (∀ i event, events[i]? = some event →
    (∀ error, regionAllEventResult event = .error error →
      i + 1 = events.length ∧ result = .error error) ∧
    (∀ reply, regionAllDirectResult event = some reply →
      i + 1 = events.length ∧ result = reply) ∧
    match event with
    | .identity _ (.ok (.bool false)) => i + 1 = events.length ∧ result = .ok (.bool false)
    | .identity _ _ => True
    | .ismissing value reply =>
        (∃ original, events[i - 1]? = some (.identity original (.ok (.other value)))) ∧
        (∀ answer, reply = .ok answer →
          (match answer with | .bool true => False | _ => True) →
          i + 1 = events.length ∧ result = .error (.inl (.inl .typeError)))
    | .one actual _ | .two actual _ | .loop actual _ =>
        actual = fields ∧ regionTruthHasOther actual = true ∧ i = 0
    | .recursive _ actual _ =>
        regionTruthHasOther actual = true ∧ ∃ initialPart, fields = initialPart ++ actual
    | .other _ _ => False)

def regionTruthNativeAnswer {O : Type} (fields : List (RegionTruth O)) : RegionTruth O :=
  if fields.any (fun field => match field with | .bool false => true | _ => false) then .bool false
  else if fields.any (fun field => match field with | .missing => true | _ => false) then .missing
  else .bool true

/-- Full effects/dispatch invariant of the required all helper. It includes
arbitrary selected all/identity/ismissing calls, errors and state, raw non-Bool
results, both tuple traversal branches, and non-Tuple input. Native Bool and
Missing tuples have an independent three-valued truth specification and do
not invoke any open operation. Source: base/anyall.jl:80,203-257. -/
def RegionAllObservations : Prop :=
  ∀ (E S Tag O T : Type) (inst : DecidableEq Tag),
    letI := inst
    ∀ (ops : RegionAllOps (RegionPredicateM E S) Tag O T)
      (argument : Sum (List (RegionTruth O)) T) (initial : S),
      (match argument with | .inl fields => (fields.length : Int) ≤ IntTy.max .i64 | .inr _ => True) →
      let observed := (regionAllResult (observeRegionAllOps id ops) argument).run (initial, [])
      (observed.map fun (result, (state, _)) => (result, state)) =
        (regionAllResult ops argument).run initial ∧
      (match argument with
        | .inl fields => regionTruthHasOther fields = false →
            observed = some (.ok (regionTruthNativeAnswer fields), (initial, []))
        | .inr _ => True) ∧
      match observed with
      | none => True
      | some (result, (final, records)) =>
          RegionConversionStateThread initial final records ∧
          let events := records.map fun record => record.2.2
          match argument with
          | .inl fields => RegionAllCallOrder fields events result
          | .inr other => events = [.other other result]

/-- A concrete default dispatch environment for arbitrary non-Bool values:
identity preserves them and generic ismissing is false. It is not a law
assumed of any public custom operation. -/
def defaultRegionAllOps {E S Tag O : Type} (tag : O → Tag) :
    RegionAllOps (RegionPredicateM E S) Tag O Empty where
  otherType := tag
  identity := fun other => pure (.other other)
  ismissing := fun _ => pure (.bool false)
  otherAll := fun impossible => nomatch impossible

/-- Declarative first-decisive-position semantics: true and Missing may
precede the decisive false/non-Bool; a false wins only when reached first.
There is no recursion or model call in this independent result relation. -/
def RegionDefaultAllResult {E O : Type} (fields : List (RegionTruth O))
    (result : Except (RegionPredicateException E) (RegionTruth O)) : Prop :=
  let harmless := fun value : RegionTruth O => value = .bool true ∨ value = .missing
  (result = .ok (.bool false) ∧
    ∃ initialPart rest, fields = initialPart ++ (.bool false :: rest) ∧ ∀ value ∈ initialPart, harmless value) ∨
  (result = .error (.inl (.inl .typeError)) ∧
    ∃ initialPart other rest, fields = initialPart ++ (.other other :: rest) ∧ ∀ value ∈ initialPart, harmless value) ∨
  (result = .ok .missing ∧ (∀ value ∈ fields, harmless value) ∧ .missing ∈ fields) ∨
  (result = .ok (.bool true) ∧ ∀ value ∈ fields, value = .bool true)

/-- Arbitrary tuple length, Bool/Missing positions, and other payloads are
covered, including TypeError at the first reached non-Bool and no mutation.
Source: base/anyall.jl:203-257; base/essentials.jl:1542. -/
def RegionAllDefaultTruthCorrect : Prop :=
  ∀ (E S Tag O : Type) (inst : DecidableEq Tag),
    letI := inst
    ∀ (tag : O → Tag) (fields : List (RegionTruth O)) (state : S),
      (fields.length : Int) ≤ IntTy.max .i64 →
      match (regionAllResult (defaultRegionAllOps (E := E) tag) (.inl fields)).run state with
      | some (result, final) => final = state ∧ RegionDefaultAllResult fields result
      | none => False

inductive RegionBinaryEvent (E A B O T : Type) where
  | element (left : A) (right : B)
      (result : Except (RegionPredicateException E) (RegionTruth O))
  | map (left : List A) (right : List B)
      (result : Except (RegionPredicateException E) (Sum (List (RegionTruth O)) T))
  | splat (head : RegionTruth O) (tail : T)
      (result : Except (RegionPredicateException E) (List (RegionTruth O)))
  | all (event : RegionAllEvent E O T)

def observeRegionEqualityOps {E S C Tag O T : Type}
    (ops : RegionEqualityOps (RegionPredicateM E S) C Tag O T) :
    RegionEqualityOps
      (RegionPredicateM E (S × List (S × S ×
        RegionBinaryEvent E (RegionConversionField C) (RegionConversionField C) O T)))
      C Tag O T where
  customEqual := fun left right =>
    observeRegionPredicateAction (ops.customEqual left right) (.element left right)
  selectedMap := fun _ left right =>
    (ops.selectedMap (regionEqualField ops) left right).map fun action =>
      observeRegionPredicateAction action (.map left right)
  applyIterateOther := fun head tail =>
    observeRegionPredicateAction (ops.applyIterateOther head tail) (.splat head tail)
  allOps := observeRegionAllOps RegionBinaryEvent.all ops.allOps

def observeRegionMembershipOps {E S C Tag O T : Type}
    (ops : RegionMembershipOps (RegionPredicateM E S) C Tag O T) :
    RegionMembershipOps
      (RegionPredicateM E (S × List (S × S ×
        RegionBinaryEvent E I64 (RegionConversionField C) O T))) C Tag O T where
  customContains := fun index field =>
    observeRegionPredicateAction (ops.customContains index field) (.element index (.inr field))
  selectedMap := fun _ index fields =>
    (ops.selectedMap (regionContainsField ops) index fields).map fun action =>
      observeRegionPredicateAction action (.map index fields)
  applyIterateOther := fun head tail =>
    observeRegionPredicateAction (ops.applyIterateOther head tail) (.splat head tail)
  allOps := observeRegionAllOps RegionBinaryEvent.all ops.allOps

def regionBinaryError {E A B O T : Type} : RegionBinaryEvent E A B O T → Option (RegionPredicateException E)
  | .element _ _ (.error error) | .map _ _ (.error error) | .splat _ _ (.error error) => some error
  | .all event => match regionAllEventResult event with | .error error => some error | _ => none
  | _ => none

def regionBinaryElements {E A B O T : Type} (events : List (RegionBinaryEvent E A B O T)) : List (A × B) :=
  events.filterMap fun event => match event with | .element a b _ => some (a, b) | _ => none

def regionBinaryMaps {E A B O T : Type} (events : List (RegionBinaryEvent E A B O T)) :=
  events.filterMap fun event => match event with | .map a b result => some (a, b, result) | _ => none

def regionBinaryAll {E A B O T : Type} (events : List (RegionBinaryEvent E A B O T)) : List (RegionAllEvent E O T) :=
  events.filterMap fun event => match event with | .all event => some event | _ => none

/-- The observable custom element pairs form an ordered prefix of original
arguments; once all begins, every required map call has already completed.
False and Missing element replies do not short-circuit mapping. Selected maps
can replace only the actual whole tuple or matching recursive suffixes, and
an arbitrary root non-Tuple result is passed unchanged to all. -/
def RegionBinaryObservationContract {E A B O T : Type}
    (left : List A) (right : List B) (openPairs : List (A × B))
    (events : List (RegionBinaryEvent E A B O T))
    (result : Except (RegionPredicateException E) (RegionTruth O)) : Prop :=
  (∃ rest, openPairs = regionBinaryElements events ++ rest) ∧
  (regionBinaryMaps events).length ≤ 1 ∧
  ((regionBinaryMaps events = [] ∧
      ((∃ value, result = .ok value) ∨ regionBinaryAll events ≠ [])) →
    regionBinaryElements events = openPairs) ∧
  (∀ i event, events[i]? = some event →
    (∀ error, regionBinaryError event = some error →
      i + 1 = events.length ∧ result = .error error) ∧
    match event with
    | .element _ _ _ => ∀ j earlier, j < i → events[j]? = some earlier →
        ∃ a b reply, earlier = .element a b reply
    | .map a b reply =>
        a ≠ [] ∧ b ≠ [] ∧
        (∃ prefixA prefixB, left = prefixA ++ a ∧ right = prefixB ++ b ∧ prefixA.length = prefixB.length) ∧
        ((a = left ∧ b = right) ∨ (left.length < 32 ∧ 2 ≤ a.length)) ∧
        (∀ j earlier, j < i → events[j]? = some earlier → ∃ x y r, earlier = .element x y r) ∧
        (∀ other, a = left → b = right → reply = .ok (.inr other) →
          events.getLast? = some (.all (.other other result))) ∧
        (∀ values, a = left → b = right → reply = .ok (.inl values) →
          RegionAllCallOrder values (regionBinaryAll events) result)
    | .splat _ tail _ => ∃ a b, events[i - 1]? = some (.map a b (.ok (.inr tail)))
    | .all event =>
        (∀ j later, i < j → events[j]? = some later → ∃ all, later = .all all) ∧
        (∀ reply, regionAllDirectResult event = some reply →
          i + 1 = events.length ∧ result = reply))

/-- Complete generic equality observation domain: matching machine-sized
ranks; all native or custom range fields; every user-selected map, comparison,
all, identity and ismissing; arbitrary exceptions, mutation, and divergence.
No callee law or Bool-return premise is assumed. Source: base/multidimensional.jl:382-383. -/
def RegionEqualityObservations : Prop :=
  ∀ (E S C Tag O T : Type) (inst : DecidableEq Tag),
    letI := inst
    ∀ (ops : RegionEqualityOps (RegionPredicateM E S) C Tag O T)
      (left right : List (RegionConversionField C)) (initial : S),
      left.length = right.length → (left.length : Int) ≤ IntTy.max .i64 →
      let observed :=
        (JuliaLean.base.multidimensional.Models2Group3.regionEqual
          (observeRegionEqualityOps ops) left right).run (initial, [])
      (observed.map fun (result, (state, _)) => (result, state)) =
        (JuliaLean.base.multidimensional.Models2Group3.regionEqual ops left right).run initial ∧
      match observed with
      | none => True
      | some (result, (final, records)) =>
          RegionConversionStateThread initial final records ∧
          RegionBinaryObservationContract left right
            ((left.zip right).filter fun pair => match pair with
              | (.inl _, .inl _) => false | _ => true)
            (records.map fun record => record.2.2) result

/-- Complete generic same-rank membership observation domain, preserving
original machine coordinates and custom range handles. The eager map phase
cannot stop at an earlier false result. Source: base/multidimensional.jl:506. -/
def RegionMembershipObservations : Prop :=
  ∀ (E S C Tag O T : Type) (inst : DecidableEq Tag),
    letI := inst
    ∀ (ops : RegionMembershipOps (RegionPredicateM E S) C Tag O T)
      (index : CI) (fields : List (RegionConversionField C)) (initial : S),
      index.length = fields.length → (index.length : Int) ≤ IntTy.max .i64 →
      let observed :=
        (JuliaLean.base.multidimensional.Models2Group3.regionContains
          (observeRegionMembershipOps ops) index fields).run (initial, [])
      (observed.map fun (result, (state, _)) => (result, state)) =
        (JuliaLean.base.multidimensional.Models2Group3.regionContains ops index fields).run initial ∧
      match observed with
      | none => True
      | some (result, (final, records)) =>
          RegionConversionStateThread initial final records ∧
          RegionBinaryObservationContract index fields
            ((index.zip fields).filter fun pair => match pair.2 with | .inl _ => false | .inr _ => true)
            (records.map fun record => record.2.2) result

private theorem regionBinaryAllProjection {E A B O T : Type}
    (events : List (RegionAllEvent E O T)) :
    regionBinaryAll (events.map (RegionBinaryEvent.all (A := A) (B := B))) = events := by
  induction events with
  | nil => rfl
  | cons head tail ih =>
      simpa only [regionBinaryAll, List.map_cons, List.filterMap_cons] using congrArg (head :: ·) ih

theorem regionBinaryRootMapFailure {E A B O T : Type}
    (left : List A) (right : List B) (openPairs : List (A × B))
    (nonemptyLeft : left ≠ []) (nonemptyRight : right ≠ []) (error : RegionPredicateException E) :
    RegionBinaryObservationContract (O := O) (T := T) left right openPairs
      [.map left right (.error error)] (.error error) := by
  refine ⟨⟨openPairs, rfl⟩, Nat.le_refl _, ?_, ?_⟩
  · rintro ⟨impossible, _⟩
    cases impossible
  · intro i event found
    cases i with
    | zero =>
        cases found
        refine ⟨by simp [regionBinaryError], nonemptyLeft, nonemptyRight, ⟨[], [], rfl, rfl, rfl⟩,
          Or.inl ⟨rfl, rfl⟩, by simp, ?_, ?_⟩
        · intro _ _ _ impossible
          cases impossible
        · intro _ _ _ impossible
          cases impossible
    | succ i => simp at found

theorem regionBinaryRootMapOther {E A B O T : Type}
    (left : List A) (right : List B) (openPairs : List (A × B))
    (nonemptyLeft : left ≠ []) (nonemptyRight : right ≠ []) (other : T)
    (reply : Except (RegionPredicateException E) (RegionTruth O)) :
    RegionBinaryObservationContract left right openPairs
      [.map left right (.ok (.inr other)), .all (.other other reply)] reply := by
  refine ⟨⟨openPairs, rfl⟩, Nat.le_refl _, ?_, ?_⟩
  · rintro ⟨impossible, _⟩
    cases impossible
  · intro i event found
    cases i with
    | zero =>
        cases found
        refine ⟨by simp [regionBinaryError], nonemptyLeft, nonemptyRight, ⟨[], [], rfl, rfl, rfl⟩,
          Or.inl ⟨rfl, rfl⟩, by simp, ?_, ?_⟩
        · intro value _ _ received
          injection received with same
          injection same with sameValue
          subst value
          rfl
        · intro _ _ _ impossible
          cases impossible
    | succ i =>
        cases i with
        | zero =>
            cases found
            refine ⟨?_, ?_, by simp [regionAllDirectResult]⟩
            · cases reply <;> simp [regionBinaryError, regionAllEventResult]
            · intro j later after reached
              have inside := (List.getElem?_eq_some_iff.mp reached).1
              simp only [List.length_cons, List.length_nil] at inside
              omega
        | succ i => simp at found

theorem regionBinaryRootMapTuple {E A B O T : Type}
    (left : List A) (right : List B) (openPairs : List (A × B))
    (nonemptyLeft : left ≠ []) (nonemptyRight : right ≠ [])
    (fields : List (RegionTruth O)) (allEvents : List (RegionAllEvent E O T))
    (reply : Except (RegionPredicateException E) (RegionTruth O))
    (all : RegionAllCallOrder fields allEvents reply) :
    RegionBinaryObservationContract left right openPairs
      (.map left right (.ok (.inl fields)) :: allEvents.map RegionBinaryEvent.all) reply := by
  have metadata (events : List (RegionAllEvent E O T)) :
      regionBinaryElements (events.map (RegionBinaryEvent.all (A := A) (B := B))) = [] ∧
      regionBinaryMaps (events.map (RegionBinaryEvent.all (A := A) (B := B))) = [] := by
    induction events with
    | nil => exact ⟨rfl, rfl⟩
    | cons head tail ih => exact ih
  obtain ⟨elements, maps⟩ := metadata allEvents
  refine ⟨⟨openPairs, ?_⟩, ?_, ?_, ?_⟩
  · exact (congrArg (· ++ openPairs) elements).symm
  · change ((left, right, (.ok (.inl fields) :
        Except (RegionPredicateException E) (Sum (List (RegionTruth O)) T))) ::
      regionBinaryMaps (allEvents.map (RegionBinaryEvent.all (A := A) (B := B)))).length ≤ 1
    rw [maps]
    exact Nat.le_refl _
  · rintro ⟨impossible, _⟩
    cases impossible
  · intro i event found
    cases i with
    | zero =>
        cases found
        refine ⟨by simp [regionBinaryError], nonemptyLeft, nonemptyRight, ⟨[], [], rfl, rfl, rfl⟩,
          Or.inl ⟨rfl, rfl⟩, by simp, ?_, ?_⟩
        · intro _ _ _ impossible
          cases impossible
        · intro actual _ _ received
          injection received with same
          injection same with sameFields
          subst actual
          change RegionAllCallOrder fields (regionBinaryAll (allEvents.map RegionBinaryEvent.all)) reply
          rw [regionBinaryAllProjection]
          exact all
    | succ i =>
        change (allEvents.map RegionBinaryEvent.all)[i]? = some event at found
        rw [List.getElem?_map] at found
        cases source : allEvents[i]? with
        | none => simp [source] at found
        | some allEvent =>
            rw [source, Option.map_some, Option.some.injEq] at found
            subst event
            refine ⟨?_, ?_, ?_⟩
            · intro error raised
              unfold regionBinaryError at raised
              cases returned : regionAllEventResult allEvent with
              | ok _ => simp [returned] at raised
              | error err =>
                  simp only [returned, Option.some.injEq] at raised
                  subst err
                  obtain ⟨last, same⟩ := (all.2 i allEvent source).1 error returned
                  exact ⟨by simp only [List.length_cons, List.length_map]; omega, same⟩
            · intro j later subsequent reached
              cases j with
              | zero => omega
              | succ j =>
                  change (allEvents.map RegionBinaryEvent.all)[j]? = some later at reached
                  rw [List.getElem?_map] at reached
                  cases lookup : allEvents[j]? with
                  | none => simp [lookup] at reached
                  | some value => exact ⟨value, (Option.some.inj (by simpa only [lookup, Option.map_some] using reached)).symm⟩
            · intro received returned
              obtain ⟨last, same⟩ := (all.2 i allEvent source).2.1 received returned
              exact ⟨by simp only [List.length_cons, List.length_map]; omega, same⟩

private def RegionBinaryErases {E S R A : Type}
    (observed : RegionPredicateM E (S × List R) A) (actual : RegionPredicateM E S A) : Prop :=
  ∀ initial past, ((observed.run (initial, past)).map fun (reply, (final, _)) => (reply, final)) =
    actual.run initial

private theorem regionBinaryBindRun {E S A B : Type}
    (action : RegionPredicateM E S A) (next : A → RegionPredicateM E S B) (state : S) :
    (action >>= next).run state =
      match action.run state with
      | none => none
      | some (.error error, final) => some (.error error, final)
      | some (.ok value, final) => (next value).run final := by
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind]
  cases action state with
  | none => rfl
  | some pair => obtain ⟨reply, _⟩ := pair; cases reply <;> rfl

private theorem regionBinaryErasesBind {E S R A B : Type}
    {observed : RegionPredicateM E (S × List R) A} {actual : RegionPredicateM E S A}
    {observedNext : A → RegionPredicateM E (S × List R) B} {actualNext : A → RegionPredicateM E S B}
    (first : RegionBinaryErases observed actual)
    (rest : ∀ value, RegionBinaryErases (observedNext value) (actualNext value)) :
    RegionBinaryErases (observed >>= observedNext) (actual >>= actualNext) := by
  intro initial past
  rw [regionBinaryBindRun, regionBinaryBindRun, ← first initial past]
  cases run : observed.run (initial, past) with
  | none => rfl
  | some pair =>
      obtain ⟨reply, middle, recorded⟩ := pair
      cases reply with
      | error _ => rfl
      | ok value => exact rest value middle recorded

private theorem regionBinaryErasesPure {E S R A : Type} (value : A) :
    RegionBinaryErases (E := E) (S := S) (R := R) (pure value) (pure value) :=
  fun _ _ => rfl

private theorem regionBinaryErasesObserve {E S Event A : Type}
    (action : RegionPredicateM E S A) (event : Except (RegionPredicateException E) A → Event) :
    RegionBinaryErases (observeRegionPredicateAction action event) action := by
  intro initial past
  simp only [observeRegionPredicateAction, ExceptT.run_mk]
  cases action.run initial with
  | none => rfl
  | some pair => obtain ⟨reply, final⟩ := pair; rfl

private theorem regionBinaryErasesMapM {E S R A B : Type}
    (observed : A → RegionPredicateM E (S × List R) B) (actual : A → RegionPredicateM E S B)
    (element : ∀ value, RegionBinaryErases (observed value) (actual value))
    (input : List A) :
    RegionBinaryErases (input.mapM observed) (input.mapM actual) := by
  induction input with
  | nil => exact regionBinaryErasesPure []
  | cons head tail ih =>
      simp only [List.mapM_cons]
      exact regionBinaryErasesBind (element head) (fun value =>
        regionBinaryErasesBind ih (fun values => regionBinaryErasesPure (value :: values)))

private theorem regionBinaryErasesMap {E S R A B V T : Type}
    (observed : BinaryTupleMapOps (RegionPredicateM E (S × List R)) A B V T)
    (actual : BinaryTupleMapOps (RegionPredicateM E S) A B V T)
    (element : ∀ a b, RegionBinaryErases (observed.element a b) (actual.element a b))
    (selection : ∀ a b, match observed.selected observed.element a b, actual.selected actual.element a b with
      | some observedCall, some actualCall => RegionBinaryErases observedCall actualCall
      | none, none => True
      | _, _ => False)
    (splat : ∀ v t, RegionBinaryErases (observed.applyIterateOther v t) (actual.applyIterateOther v t))
    (left : List A) (right : List B) (rank : left.length = right.length) :
    RegionBinaryErases (binaryTupleMapDispatch observed left right)
      (binaryTupleMapDispatch actual left right) := by
  induction left generalizing right with
  | nil =>
      have empty : right = [] := List.length_eq_zero_iff.mp rank.symm
      subst right
      rw [binaryTupleMapDispatch.eq_def, binaryTupleMapDispatch.eq_def]
      exact regionBinaryErasesPure (Sum.inl [] : Sum (List V) T)
  | cons head tail ih =>
      cases right with
      | nil => cases rank
      | cons first rest =>
          rw [binaryTupleMapDispatch.eq_def, binaryTupleMapDispatch.eq_def]
          simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, if_false]
          have selected := selection (head :: tail) (first :: rest)
          cases selectedObserved : observed.selected observed.element (head :: tail) (first :: rest) <;>
            cases selectedActual : actual.selected actual.element (head :: tail) (first :: rest) <;>
            rw [selectedObserved, selectedActual] at selected
          case some.some =>
            exact selected
          case some.none | none.some =>
            exact False.elim selected
          case none.none =>
            by_cases large : (32 ≤ (head :: tail).length && 32 ≤ (first :: rest).length) = true
            · simp only [large, if_true]
              exact regionBinaryErasesBind (regionBinaryErasesMapM _ _ (fun (a, b) => element a b) _)
                (fun values => regionBinaryErasesPure (Sum.inl values : Sum (List V) T))
            · simp only [large, if_false]
              have restRank : tail.length = rest.length := Nat.succ.inj rank
              cases tail with
              | nil =>
                  have empty : rest = [] := List.length_eq_zero_iff.mp restRank.symm
                  subst rest
                  exact regionBinaryErasesBind (element head first)
                    (fun value => regionBinaryErasesPure (Sum.inl [value] : Sum (List V) T))
              | cons next remaining =>
                  cases rest with
                  | nil => cases restRank
                  | cons second remainingRight =>
                      cases remaining with
                      | nil =>
                          have empty : remainingRight = [] := List.length_eq_zero_iff.mp (Nat.succ.inj restRank.symm)
                          subst remainingRight
                          exact regionBinaryErasesBind (element head first) (fun a =>
                            regionBinaryErasesBind (element next second)
                              (fun b => regionBinaryErasesPure (Sum.inl [a, b] : Sum (List V) T)))
                      | cons third remaining =>
                          cases remainingRight with
                          | nil => cases restRank
                          | cons fourth remainingRight =>
                              apply regionBinaryErasesBind (element head first)
                              intro value
                              apply regionBinaryErasesBind (ih _ restRank)
                              intro result
                              cases result with
                              | inl values =>
                                  exact regionBinaryErasesPure (Sum.inl (value :: values) : Sum (List V) T)
                              | inr other =>
                                  exact regionBinaryErasesBind (splat value other)
                                    (fun values => regionBinaryErasesPure (Sum.inl values : Sum (List V) T))

private theorem regionBinaryErasesThrow {E S R A : Type} (error : Error) :
    RegionBinaryErases (E := E) (S := S) (R := R) (A := A)
      (throwThe Error error) (throwThe Error error) :=
  fun _ _ => rfl

private theorem regionBinaryErasesAllStep {E S Event Tag O T : Type}
    (emit : RegionAllEvent E O T → Event)
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T) (field : RegionTruth O)
    (missing : Bool)
    (observed : Bool → RegionPredicateM E (S × List (S × S × Event)) (RegionTruth O))
    (actual : Bool → RegionPredicateM E S (RegionTruth O))
    (rest : ∀ flag, RegionBinaryErases (observed flag) (actual flag)) :
    let traced := observeRegionAllOps emit ops
    RegionBinaryErases
      (do let value ← regionTruthIdentity traced field
          if ← Models1Group6.maskRequireBool (← regionTruthIsMissing traced value) then
            observed true
          else if ← Models1Group6.maskRequireBool value then observed missing
          else pure (.bool false))
      (do let value ← regionTruthIdentity ops field
          if ← Models1Group6.maskRequireBool (← regionTruthIsMissing ops value) then
            actual true
          else if ← Models1Group6.maskRequireBool value then actual missing
          else pure (.bool false)) := by
  dsimp only
  apply regionBinaryErasesBind
  · cases field
    · exact regionBinaryErasesPure _
    · exact regionBinaryErasesPure _
    · exact regionBinaryErasesObserve _ _
  · intro value
    apply regionBinaryErasesBind
    · cases value
      · exact regionBinaryErasesPure _
      · exact regionBinaryErasesPure _
      · exact regionBinaryErasesObserve _ _
    · intro flag
      cases flag with
      | missing | other _ => exact regionBinaryErasesThrow _
      | bool flag =>
          cases flag with
          | true => simpa only [Models1Group6.maskRequireBool, pure_bind, ↓reduceIte] using rest true
          | false =>
              cases value with
              | missing | other _ => exact regionBinaryErasesThrow _
              | bool value =>
                  cases value with
                  | false => exact regionBinaryErasesPure _
                  | true => simpa only [Models1Group6.maskRequireBool, pure_bind,
                      Bool.false_eq_true, ↓reduceIte] using rest missing

private theorem regionBinaryErasesAllRecursive {E S Event Tag O T : Type}
    (emit : RegionAllEvent E O T → Event)
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T) (fields : List (RegionTruth O))
    (missing : Bool) :
    RegionBinaryErases
      (regionAllTupleRecursive (observeRegionAllOps emit ops) missing fields)
      (regionAllTupleRecursive ops missing fields) := by
  induction fields generalizing missing with
  | nil =>
      simp only [regionAllTupleRecursive.eq_def]
      exact regionBinaryErasesPure _
  | cons field fields ih =>
      rw [regionAllTupleRecursive.eq_def (ops := observeRegionAllOps emit ops),
        regionAllTupleRecursive.eq_def (ops := ops)]
      have fallback := regionBinaryErasesAllStep emit ops field missing _ _ ih
      cases custom : regionTruthHasOther (field :: fields)
      · simpa only [custom, Bool.false_eq_true, ↓reduceIte] using fallback
      · simp only [custom, ↓reduceIte, observeRegionAllOps]
        cases selected : ops.selectedRecursive (regionTruthIdentity ops) missing (field :: fields)
        · simpa only [selected, Option.map_none, observeRegionAllOps] using fallback
        · simp only [selected, Option.map_some]
          exact regionBinaryErasesObserve _ _

private theorem regionBinaryErasesAllLoop {E S Event Tag O T : Type}
    (emit : RegionAllEvent E O T → Event)
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T)
    (fields remaining : List (RegionTruth O)) (missing : Bool) (index : I64) :
    RegionBinaryErases
      (regionAllTupleLoop.loop (observeRegionAllOps emit ops) fields missing index remaining)
      (regionAllTupleLoop.loop ops fields missing index remaining) := by
  induction remaining generalizing missing index with
  | nil =>
      rw [regionAllTupleLoop.loop, regionAllTupleLoop.loop]
      split
      · exact regionBinaryErasesPure _
      · exact regionBinaryErasesThrow _
  | cons field rest ih =>
      rw [regionAllTupleLoop.loop, regionAllTupleLoop.loop]
      split
      · exact regionBinaryErasesPure _
      · exact regionBinaryErasesAllStep emit ops field missing
          (fun flag => regionAllTupleLoop.loop (observeRegionAllOps emit ops) fields flag
            (JuliaLean.base.int.add index (int 1)) rest)
          (fun flag => regionAllTupleLoop.loop ops fields flag
            (JuliaLean.base.int.add index (int 1)) rest) (fun flag => ih flag _)

private theorem regionBinaryErasesAll {E S Event Tag O T : Type} [DecidableEq Tag]
    (emit : RegionAllEvent E O T → Event)
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T)
    (argument : Sum (List (RegionTruth O)) T) :
    RegionBinaryErases (regionAllResult (observeRegionAllOps emit ops) argument)
      (regionAllResult ops argument) := by
  cases argument with
  | inr other => exact regionBinaryErasesObserve _ _
  | inl fields =>
      have loop : RegionBinaryErases (regionAllTupleLoop (observeRegionAllOps emit ops) fields)
          (regionAllTupleLoop ops fields) := by
        unfold regionAllTupleLoop
        have fallback : RegionBinaryErases
            (match fields.mapM (fun value => match value with | .bool b => some b | _ => none) with
             | some values => pure (.bool (regionAllBoolTuple values))
             | none => regionAllTupleLoop.loop (observeRegionAllOps emit ops) fields false (int 1) fields)
            (match fields.mapM (fun value => match value with | .bool b => some b | _ => none) with
             | some values => pure (.bool (regionAllBoolTuple values))
             | none => regionAllTupleLoop.loop ops fields false (int 1) fields) := by
          split
          · exact regionBinaryErasesPure _
          · exact regionBinaryErasesAllLoop emit ops fields fields false (int 1)
        cases custom : regionTruthHasOther fields
        · simp only [custom, Bool.false_eq_true, ↓reduceIte]
          exact fallback
        · simp only [custom, ↓reduceIte, observeRegionAllOps]
          cases selected : ops.selectedLoop (regionTruthIdentity ops) fields
          · simp only [selected, Option.map_none]
            exact fallback
          · simp only [selected, Option.map_some]
            exact regionBinaryErasesObserve _ _
      have same : regionAllIsNTuple (observeRegionAllOps emit ops) fields = regionAllIsNTuple ops fields := rfl
      have terminal : RegionBinaryErases
          (if regionAllIsNTuple ops fields || JuliaLean.base.int.lt (int 32) (int (fields.length : Int))
           then regionAllTupleLoop (observeRegionAllOps emit ops) fields
           else regionAllTupleRecursive (observeRegionAllOps emit ops) false fields)
          (if regionAllIsNTuple ops fields || JuliaLean.base.int.lt (int 32) (int (fields.length : Int))
           then regionAllTupleLoop ops fields else regionAllTupleRecursive ops false fields) := by
        split
        · exact loop
        · exact regionBinaryErasesAllRecursive emit ops fields false
      unfold regionAllResult
      cases custom : regionTruthHasOther fields
      · simpa only [regionAllTupleTwo, custom, Bool.false_eq_true, ↓reduceIte, same] using terminal
      · simp only [custom, ↓reduceIte, observeRegionAllOps]
        cases one : ops.selectedOne fields
        · simp only [one, Option.map_none, regionAllTupleTwo, observeRegionAllOps, custom, ↓reduceIte]
          cases two : ops.selectedTwo (regionTruthIdentity ops) fields
          · simp only [two, Option.map_none]
            exact terminal
          · simp only [two, Option.map_some]
            exact regionBinaryErasesObserve _ _
        · simp only [one, Option.map_some]
          exact regionBinaryErasesObserve _ _

private def regionRetagState {S A B : Type} (emit : A → B) (prior : List (S × S × B))
    (source : S × List (S × S × A)) : S × List (S × S × B) :=
  (source.1, prior ++ source.2.map fun (start, finish, event) => (start, finish, emit event))

private def RegionRetags {E S A B V : Type} (emit : A → B)
    (source : RegionPredicateM E (S × List (S × S × A)) V)
    (target : RegionPredicateM E (S × List (S × S × B)) V) : Prop :=
  ∀ state before, target.run (regionRetagState emit before state) =
    (source.run state).map fun (reply, final) => (reply, regionRetagState emit before final)

private theorem regionRetagsBind {E S A B V W : Type} {emit : A → B}
    {source : RegionPredicateM E (S × List (S × S × A)) V}
    {target : RegionPredicateM E (S × List (S × S × B)) V}
    {sourceNext : V → RegionPredicateM E (S × List (S × S × A)) W}
    {targetNext : V → RegionPredicateM E (S × List (S × S × B)) W}
    (first : RegionRetags emit source target)
    (next : ∀ value, RegionRetags emit (sourceNext value) (targetNext value)) :
    RegionRetags emit (source >>= sourceNext) (target >>= targetNext) := by
  intro state before
  rw [regionBinaryBindRun, regionBinaryBindRun, first state before]
  cases ran : source.run state with
  | none => rfl
  | some pair =>
      obtain ⟨reply, middle⟩ := pair
      cases reply with
      | error _ => rfl
      | ok value => exact next value middle before

private theorem regionRetagsPure {E S A B V : Type} (emit : A → B) (value : V) :
    RegionRetags (E := E) (S := S) emit (pure value) (pure value) := fun _ _ => rfl

private theorem regionRetagsThrow {E S A B V : Type} (emit : A → B) (error : Error) :
    RegionRetags (E := E) (S := S) (V := V) emit (throwThe Error error) (throwThe Error error) :=
  fun _ _ => rfl

private theorem regionRetagsObserve {E S A B V : Type} (emit : A → B)
    (action : RegionPredicateM E S V) (event : Except (RegionPredicateException E) V → A) :
    RegionRetags emit (observeRegionPredicateAction action event)
      (observeRegionPredicateAction action (fun reply => emit (event reply))) := by
  intro state before
  obtain ⟨initial, records⟩ := state
  simp only [regionRetagState, observeRegionPredicateAction, ExceptT.run_mk]
  cases action.run initial with
  | none => rfl
  | some pair =>
      obtain ⟨reply, final⟩ := pair
      simp only [Option.map_some, List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private theorem regionRetagsAllStep {E S Event Tag O T : Type}
    (emit : RegionAllEvent E O T → Event)
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T) (field : RegionTruth O) (missing : Bool)
    (source : Bool → RegionPredicateM E (S × List (S × S × RegionAllEvent E O T)) (RegionTruth O))
    (target : Bool → RegionPredicateM E (S × List (S × S × Event)) (RegionTruth O))
    (rest : ∀ flag, RegionRetags emit (source flag) (target flag)) :
    let canonical := observeRegionAllOps id ops
    let tagged := observeRegionAllOps emit ops
    RegionRetags emit
      (do let value ← regionTruthIdentity canonical field
          if ← Models1Group6.maskRequireBool (← regionTruthIsMissing canonical value) then
            source true
          else if ← Models1Group6.maskRequireBool value then source missing
          else pure (.bool false))
      (do let value ← regionTruthIdentity tagged field
          if ← Models1Group6.maskRequireBool (← regionTruthIsMissing tagged value) then
            target true
          else if ← Models1Group6.maskRequireBool value then target missing
          else pure (.bool false)) := by
  dsimp only
  apply regionRetagsBind
  · cases field
    · exact regionRetagsPure _ _
    · exact regionRetagsPure _ _
    · exact regionRetagsObserve _ _ _
  · intro value
    apply regionRetagsBind
    · cases value
      · exact regionRetagsPure _ _
      · exact regionRetagsPure _ _
      · exact regionRetagsObserve _ _ _
    · intro flag
      cases flag with
      | missing | other _ => exact regionRetagsThrow _ _
      | bool flag =>
          cases flag with
          | true => simpa only [Models1Group6.maskRequireBool, pure_bind, ↓reduceIte] using rest true
          | false =>
              cases value with
              | missing | other _ => exact regionRetagsThrow _ _
              | bool value =>
                  cases value with
                  | false => exact regionRetagsPure _ _
                  | true => simpa only [Models1Group6.maskRequireBool, pure_bind,
                      Bool.false_eq_true, ↓reduceIte] using rest missing

private theorem regionRetagsAllRecursive {E S Event Tag O T : Type}
    (emit : RegionAllEvent E O T → Event)
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T) (fields : List (RegionTruth O)) (missing : Bool) :
    RegionRetags emit (regionAllTupleRecursive (observeRegionAllOps id ops) missing fields)
      (regionAllTupleRecursive (observeRegionAllOps emit ops) missing fields) := by
  induction fields generalizing missing with
  | nil =>
      simp only [regionAllTupleRecursive.eq_def]
      exact regionRetagsPure _ _
  | cons field fields ih =>
      rw [regionAllTupleRecursive.eq_def (ops := observeRegionAllOps id ops),
        regionAllTupleRecursive.eq_def (ops := observeRegionAllOps emit ops)]
      have fallback := regionRetagsAllStep emit ops field missing _ _ ih
      cases custom : regionTruthHasOther (field :: fields)
      · simpa only [custom, Bool.false_eq_true, ↓reduceIte] using fallback
      · simp only [custom, ↓reduceIte, observeRegionAllOps, id_eq]
        cases selected : ops.selectedRecursive (regionTruthIdentity ops) missing (field :: fields)
        · simpa only [selected, Option.map_none, observeRegionAllOps, id_eq] using fallback
        · simp only [selected, Option.map_some]
          exact regionRetagsObserve _ _ _

private theorem regionRetagsAllLoop {E S Event Tag O T : Type}
    (emit : RegionAllEvent E O T → Event)
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T)
    (fields remaining : List (RegionTruth O)) (missing : Bool) (index : I64) :
    RegionRetags emit (regionAllTupleLoop.loop (observeRegionAllOps id ops) fields missing index remaining)
      (regionAllTupleLoop.loop (observeRegionAllOps emit ops) fields missing index remaining) := by
  induction remaining generalizing missing index with
  | nil =>
      rw [regionAllTupleLoop.loop, regionAllTupleLoop.loop]
      split
      · exact regionRetagsPure _ _
      · exact regionRetagsThrow _ _
  | cons field rest ih =>
      rw [regionAllTupleLoop.loop, regionAllTupleLoop.loop]
      split
      · exact regionRetagsPure _ _
      · exact regionRetagsAllStep emit ops field missing
          (fun flag => regionAllTupleLoop.loop (observeRegionAllOps id ops) fields flag
            (JuliaLean.base.int.add index (int 1)) rest)
          (fun flag => regionAllTupleLoop.loop (observeRegionAllOps emit ops) fields flag
            (JuliaLean.base.int.add index (int 1)) rest) (fun flag => ih flag _)

private theorem regionRetagsAll {E S Event Tag O T : Type} [DecidableEq Tag]
    (emit : RegionAllEvent E O T → Event)
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T)
    (argument : Sum (List (RegionTruth O)) T) :
    RegionRetags emit (regionAllResult (observeRegionAllOps id ops) argument)
      (regionAllResult (observeRegionAllOps emit ops) argument) := by
  cases argument with
  | inr other => exact regionRetagsObserve _ _ _
  | inl fields =>
      let source := observeRegionAllOps id ops
      let target := observeRegionAllOps emit ops
      have loop : RegionRetags emit (regionAllTupleLoop source fields) (regionAllTupleLoop target fields) := by
        unfold regionAllTupleLoop
        have fallback : RegionRetags emit
            (match fields.mapM (fun value => match value with | .bool b => some b | _ => none) with
             | some values => pure (.bool (regionAllBoolTuple values))
             | none => regionAllTupleLoop.loop source fields false (int 1) fields)
            (match fields.mapM (fun value => match value with | .bool b => some b | _ => none) with
             | some values => pure (.bool (regionAllBoolTuple values))
             | none => regionAllTupleLoop.loop target fields false (int 1) fields) := by
          split
          · exact regionRetagsPure _ _
          · exact regionRetagsAllLoop emit ops fields fields false (int 1)
        cases custom : regionTruthHasOther fields
        · simp only [custom, Bool.false_eq_true, ↓reduceIte]
          exact fallback
        · simp only [custom, ↓reduceIte, source, target, observeRegionAllOps, id_eq]
          cases selected : ops.selectedLoop (regionTruthIdentity ops) fields
          · simp only [selected, Option.map_none]
            exact fallback
          · simp only [selected, Option.map_some]
            exact regionRetagsObserve _ _ _
      have terminal : RegionRetags emit
          (if regionAllIsNTuple ops fields || JuliaLean.base.int.lt (int 32) (int (fields.length : Int))
           then regionAllTupleLoop source fields else regionAllTupleRecursive source false fields)
          (if regionAllIsNTuple ops fields || JuliaLean.base.int.lt (int 32) (int (fields.length : Int))
           then regionAllTupleLoop target fields else regionAllTupleRecursive target false fields) := by
        split
        · exact loop
        · exact regionRetagsAllRecursive emit ops fields false
      unfold regionAllResult
      cases custom : regionTruthHasOther fields
      · simp only [regionAllTupleTwo, custom, Bool.false_eq_true, ↓reduceIte]
        exact terminal
      · simp only [custom, ↓reduceIte, observeRegionAllOps, id_eq]
        cases one : ops.selectedOne fields
        · simp only [one, Option.map_none, regionAllTupleTwo, observeRegionAllOps, custom, ↓reduceIte, id_eq]
          cases two : ops.selectedTwo (regionTruthIdentity ops) fields
          · simp only [two, Option.map_none]
            exact terminal
          · simp only [two, Option.map_some]
            exact regionRetagsObserve _ _ _
        · simp only [one, Option.map_some]
          exact regionRetagsObserve _ _ _

theorem regionEqualityObservationErases {E S C Tag O T : Type} [DecidableEq Tag]
    (ops : RegionEqualityOps (RegionPredicateM E S) C Tag O T)
    (left right : List (RegionConversionField C)) (rank : left.length = right.length)
    (initial : S) :
    (((regionEqual (observeRegionEqualityOps ops) left right).run (initial, [])).map
      fun (result, (final, _)) => (result, final)) = (regionEqual ops left right).run initial := by
  have preserve : RegionBinaryErases (regionEqual (observeRegionEqualityOps ops) left right)
      (regionEqual ops left right) := by
    unfold regionEqual
    apply regionBinaryErasesBind
    · apply regionBinaryErasesMap _ _ ?_ ?_ ?_ left right rank
      · intro a b
        cases a <;> cases b
        · simp only [regionEqualField, regionConversionLift]
          split
          · exact regionBinaryErasesPure _
          · intro _ _; rfl
        all_goals exact regionBinaryErasesObserve _ _
      · intro a b
        dsimp only
        by_cases custom : (regionConversionHasCustom a || regionConversionHasCustom b) = true
        · simp only [if_pos custom, observeRegionEqualityOps]
          cases ops.selectedMap (regionEqualField ops) a b with
          | none => trivial
          | some action => exact regionBinaryErasesObserve _ _
        · simp only [if_neg custom]
      · intro value other
        exact regionBinaryErasesObserve _ _
    · exact regionBinaryErasesAll RegionBinaryEvent.all ops.allOps
  exact preserve initial []

theorem regionMembershipObservationErases {E S C Tag O T : Type} [DecidableEq Tag]
    (ops : RegionMembershipOps (RegionPredicateM E S) C Tag O T)
    (index : CI) (fields : List (RegionConversionField C)) (rank : index.length = fields.length)
    (initial : S) :
    (((regionContains (observeRegionMembershipOps ops) index fields).run (initial, [])).map
      fun (result, (final, _)) => (result, final)) = (regionContains ops index fields).run initial := by
  have preserve : RegionBinaryErases (regionContains (observeRegionMembershipOps ops) index fields)
      (regionContains ops index fields) := by
    unfold regionContains
    apply regionBinaryErasesBind
    · apply regionBinaryErasesMap _ _ ?_ ?_ ?_ index fields rank
      · intro coordinate field
        cases field
        · simp only [regionContainsField, regionConversionLift]
          split
          · exact regionBinaryErasesPure _
          · intro _ _; rfl
        · exact regionBinaryErasesObserve _ _
      · intro coordinates ranges
        dsimp only
        by_cases custom : regionConversionHasCustom ranges = true
        · simp only [if_pos custom, observeRegionMembershipOps]
          cases ops.selectedMap (regionContainsField ops) coordinates ranges with
          | none => trivial
          | some action => exact regionBinaryErasesObserve _ _
        · simp only [if_neg custom]
      · intro value other
        exact regionBinaryErasesObserve _ _
    · exact regionBinaryErasesAll RegionBinaryEvent.all ops.allOps
  exact preserve initial []

private def RegionBinaryRecords {E S Event A : Type}
    (action : RegionPredicateM E (S × List (S × S × Event)) A)
    (valid : List Event → Except (RegionPredicateException E) A → Prop) : Prop :=
  ∀ initial past, match action.run (initial, past) with
  | none => True
  | some (reply, (final, records)) =>
      ∃ fresh, records = past ++ fresh ∧ IntegerConstructorChain initial final fresh ∧
        valid (fresh.map fun r => r.2.2) reply

private theorem regionBinaryRecordsObserve {E S Event A : Type}
    (action : RegionPredicateM E S A) (event : Except (RegionPredicateException E) A → Event) :
    RegionBinaryRecords (observeRegionPredicateAction action event)
      (fun events reply => events = [event reply]) := by
  intro initial past
  simp only [observeRegionPredicateAction, ExceptT.run_mk]
  cases action.run initial with
  | none => trivial
  | some pair =>
      obtain ⟨reply, final⟩ := pair
      exact ⟨[(initial, final, event reply)], rfl, .cons _ _ _ _ _ (.nil _), rfl⟩

private theorem regionBinaryRecordsPure {E S Event A : Type} (value : A) :
    RegionBinaryRecords (E := E) (S := S) (Event := Event) (pure value)
      (fun events reply => events = [] ∧ reply = .ok value) :=
  fun initial _ => ⟨[], by simp, .nil initial, rfl, rfl⟩

private theorem regionBinaryRecordsBind {E S Event A B : Type}
    {first : RegionPredicateM E (S × List (S × S × Event)) A}
    {next : A → RegionPredicateM E (S × List (S × S × Event)) B}
    {firstValid : List Event → Except (RegionPredicateException E) A → Prop}
    {nextValid : A → List Event → Except (RegionPredicateException E) B → Prop}
    {valid : List Event → Except (RegionPredicateException E) B → Prop}
    (firstProof : RegionBinaryRecords first firstValid)
    (nextProof : ∀ value, RegionBinaryRecords (next value) (nextValid value))
    (errorCase : ∀ events error, firstValid events (.error error) → valid events (.error error))
    (successCase : ∀ before after value reply, firstValid before (.ok value) →
      nextValid value after reply → valid (before ++ after) reply) :
    RegionBinaryRecords (first >>= next) valid := by
  intro initial past
  rw [regionBinaryBindRun]
  have firstOutcome := firstProof initial past
  cases ran : first.run (initial, past) with
  | none => trivial
  | some pair =>
      obtain ⟨reply, middle, records⟩ := pair
      rw [ran] at firstOutcome
      obtain ⟨prefixRecords, prefixEq, threaded, prefixValid⟩ := firstOutcome
      cases reply with
      | error error => exact ⟨prefixRecords, prefixEq, threaded, errorCase _ error prefixValid⟩
      | ok value =>
          dsimp only
          have nextOutcome := nextProof value middle records
          cases ran : (next value).run (middle, records) with
          | none => trivial
          | some nextPair =>
              obtain ⟨reply, final, allRecords⟩ := nextPair
              rw [ran] at nextOutcome
              obtain ⟨suffixRecords, suffixEq, nextThread, suffixValid⟩ := nextOutcome
              refine ⟨prefixRecords ++ suffixRecords, ?_,
                integerConstructorChainAppend threaded nextThread, ?_⟩
              · rw [suffixEq, prefixEq, List.append_assoc]
              · rw [List.map_append]
                exact successCase _ _ _ _ prefixValid suffixValid

private abbrev RegionMapped {E O T : Type} :=
  Except (RegionPredicateException E) (Sum (List (RegionTruth O)) T)

private def RegionBinaryElementTrace {E A B O T : Type} (isOpen : A → B → Bool)
    (a : A) (b : B) (events : List (RegionBinaryEvent E A B O T))
    (reply : Except (RegionPredicateException E) (RegionTruth O)) : Prop :=
  events = if isOpen a b then [.element a b reply] else []

private inductive RegionBinaryScanTrace {E A B O T : Type} (isOpen : A → B → Bool) :
    List (A × B) → List (RegionBinaryEvent E A B O T) →
      Except (RegionPredicateException E) (List (RegionTruth O)) → Prop
  | empty : RegionBinaryScanTrace isOpen [] [] (.ok [])
  | failed {a b pairs events error}
      (head : RegionBinaryElementTrace isOpen a b events (.error error)) :
      RegionBinaryScanTrace isOpen ((a, b) :: pairs) events (.error error)
  | next {a b pairs before after value reply}
      (head : RegionBinaryElementTrace isOpen a b before (.ok value))
      (tail : RegionBinaryScanTrace isOpen pairs after reply) :
      RegionBinaryScanTrace isOpen ((a, b) :: pairs) (before ++ after) (reply.map (value :: ·))

private theorem regionBinaryRecordsMapResult {E S Event A B : Type}
    {first : RegionPredicateM E (S × List (S × S × Event)) A}
    {original : List Event → Except (RegionPredicateException E) A → Prop}
    {mapped : List Event → Except (RegionPredicateException E) B → Prop}
    (proof : RegionBinaryRecords first original) (f : A → B)
    (valid : ∀ events reply, original events reply → mapped events (reply.map f)) :
    RegionBinaryRecords (first >>= fun value => pure (f value)) mapped := by
  apply regionBinaryRecordsBind proof (fun value => regionBinaryRecordsPure (f value))
  · intro events error traced
    exact valid events (.error error) traced
  · intro before after value reply traced eq
    obtain ⟨rfl, rfl⟩ := eq
    simpa only [List.append_nil, Except.map] using valid before (.ok value) traced

private theorem regionBinaryRecordsScan {E S A B O T : Type} {isOpen : A → B → Bool}
    (element : A → B → RegionPredicateM E (S × List (S × S × RegionBinaryEvent E A B O T)) (RegionTruth O))
    (records : ∀ a b, RegionBinaryRecords (element a b) (RegionBinaryElementTrace isOpen a b))
    (pairs : List (A × B)) :
    RegionBinaryRecords (pairs.mapM fun (a, b) => element a b) (RegionBinaryScanTrace isOpen pairs) := by
  induction pairs with
  | nil =>
      intro initial past
      exact ⟨[], by simp, .nil initial, .empty⟩
  | cons pair pairs ih =>
      obtain ⟨a, b⟩ := pair
      rw [List.mapM_cons]
      apply regionBinaryRecordsBind (nextValid := fun value events reply =>
        ∃ returned, reply = returned.map (value :: ·) ∧ RegionBinaryScanTrace isOpen pairs events returned)
        (records a b)
      · intro value
        exact regionBinaryRecordsMapResult ih (value :: ·) (fun events reply trace => ⟨reply, rfl, trace⟩)
      · exact fun _ _ => .failed
      · intro before after value reply head mapped
        obtain ⟨returned, rfl, tail⟩ := mapped
        exact .next head tail

private theorem regionBinaryScanPairs {E A B O T : Type} {isOpen : A → B → Bool}
    {pairs : List (A × B)} {events : List (RegionBinaryEvent E A B O T)}
    {reply : Except (RegionPredicateException E) (List (RegionTruth O))}
    (trace : RegionBinaryScanTrace isOpen pairs events reply) :
    (∃ rest, pairs.filter (fun (a, b) => isOpen a b) = regionBinaryElements events ++ rest) ∧
    (∀ values, reply = .ok values →
      pairs.filter (fun (a, b) => isOpen a b) = regionBinaryElements events) := by
  induction trace with
  | empty => exact ⟨⟨[], rfl⟩, fun _ _ => rfl⟩
  | @failed a b pairs events error head =>
      refine ⟨⟨pairs.filter (fun (a, b) => isOpen a b), ?_⟩, ?_⟩
      · cases opened : isOpen a b <;>
          simp [RegionBinaryElementTrace, opened] at head <;> subst events <;>
          simp [opened, regionBinaryElements]
      · intro values impossible
        cases impossible
  | @next a b pairs before after value reply head tail ih =>
      obtain ⟨⟨rest, incomplete⟩, complete⟩ := ih
      have combine (expected : List (A × B))
          (fits : pairs.filter (fun (a, b) => isOpen a b) = regionBinaryElements after ++ expected) :
          (((a, b) :: pairs).filter (fun (a, b) => isOpen a b)) =
            regionBinaryElements (before ++ after) ++ expected := by
        cases opened : isOpen a b
        · simp [RegionBinaryElementTrace, opened] at head
          subst before
          simpa [opened] using fits
        · simp [RegionBinaryElementTrace, opened] at head
          subst before
          simpa [opened, regionBinaryElements] using congrArg ((a, b) :: ·) fits
      refine ⟨⟨rest, combine rest incomplete⟩, ?_⟩
      intro values returned
      cases reply with
      | error _ => cases returned
      | ok tailValues =>
          simpa only [List.append_nil] using combine [] (by
            simpa only [List.append_nil] using complete tailValues rfl)

private theorem regionBinaryScanEvents {E A B O T : Type} {isOpen : A → B → Bool}
    {pairs : List (A × B)} {events : List (RegionBinaryEvent E A B O T)}
    {reply : Except (RegionPredicateException E) (List (RegionTruth O))}
    (trace : RegionBinaryScanTrace isOpen pairs events reply) :
    ∀ i event, events[i]? = some event →
      (∃ a b result, event = RegionBinaryEvent.element a b result) ∧
      ∀ error, regionBinaryError event = some error → i + 1 = events.length ∧ reply = .error error := by
  induction trace with
  | empty => simp
  | @failed a b pairs events error head =>
      cases opened : isOpen a b <;> simp [RegionBinaryElementTrace, opened] at head <;> subst events
      · simp
      · intro i event found
        cases i with
        | zero =>
            cases found
            refine ⟨⟨_, _, _, rfl⟩, ?_⟩
            intro detected same
            cases Option.some.inj same
            exact ⟨rfl, rfl⟩
        | succ i => simp at found
  | @next a b pairs before after value reply head tail ih =>
      cases opened : isOpen a b <;> simp [RegionBinaryElementTrace, opened] at head <;> subst before
      · intro i event found
        obtain ⟨element, terminal⟩ := ih i event found
        refine ⟨element, ?_⟩
        intro error failed
        obtain ⟨last, same⟩ := terminal error failed
        exact ⟨last, by rw [same]; rfl⟩
      · intro i event found
        cases i with
        | zero =>
            cases found
            exact ⟨⟨_, _, _, rfl⟩, by simp [regionBinaryError]⟩
        | succ i =>
            obtain ⟨element, terminal⟩ := ih i event found
            refine ⟨element, ?_⟩
            intro error failed
            obtain ⟨last, same⟩ := terminal error failed
            exact ⟨by simp only [List.cons_append, List.nil_append, List.length_cons]; omega, by rw [same]; rfl⟩

private inductive RegionBinaryMapTrace {E A B O T : Type} (isOpen : A → B → Bool) :
    List A → List B → List (RegionBinaryEvent E A B O T) → RegionMapped (E := E) (O := O) (T := T) → Prop
  | scan (left : List A) (right : List B) {events reply}
      (trace : RegionBinaryScanTrace isOpen (left.zip right) events reply) :
      RegionBinaryMapTrace isOpen left right events (reply.map Sum.inl)
  | selected {a : A} {b : B} (left : List A) (right : List B) (reply : RegionMapped) :
      RegionBinaryMapTrace isOpen (a :: left) (b :: right) [.map (a :: left) (b :: right) reply] reply
  | elementError {a b left right before error}
      (head : RegionBinaryElementTrace isOpen a b before (.error error)) :
      RegionBinaryMapTrace isOpen (a :: left) (b :: right) before (.error error)
  | tailError {a b left right before after value error} (short : (a :: left).length < 32)
      (tailRank : 2 ≤ left.length)
      (head : RegionBinaryElementTrace isOpen a b before (.ok value))
      (tail : RegionBinaryMapTrace isOpen left right after (.error error)) :
      RegionBinaryMapTrace isOpen (a :: left) (b :: right) (before ++ after) (.error error)
  | prepend {a b left right before after value values} (short : (a :: left).length < 32)
      (tailRank : 2 ≤ left.length)
      (head : RegionBinaryElementTrace isOpen a b before (.ok value))
      (tail : RegionBinaryMapTrace isOpen left right after (.ok (.inl values))) :
      RegionBinaryMapTrace isOpen (a :: left) (b :: right) (before ++ after) (.ok (.inl (value :: values)))
  | splat {a b left right before value other} (short : (a :: left).length < 32)
      (leftRank : 2 ≤ left.length) (rightRank : 2 ≤ right.length)
      (reply : Except (RegionPredicateException E) (List (RegionTruth O)))
      (head : RegionBinaryElementTrace isOpen a b before (.ok value)) :
      RegionBinaryMapTrace isOpen (a :: left) (b :: right)
        (before ++ [.map left right (.ok (.inr other)), .splat value other reply]) (reply.map Sum.inl)

private theorem regionBinaryHeadPairs {E A B O T : Type} {isOpen : A → B → Bool}
    {a : A} {b : B} {before : List (RegionBinaryEvent E A B O T)}
    {reply : Except (RegionPredicateException E) (RegionTruth O)}
    (head : RegionBinaryElementTrace isOpen a b before reply)
    (pairs : List (A × B)) (after : List (RegionBinaryEvent E A B O T))
    (remaining : List (A × B))
    (fits : pairs.filter (fun (a, b) => isOpen a b) = regionBinaryElements after ++ remaining) :
    (((a, b) :: pairs).filter (fun (a, b) => isOpen a b)) =
      regionBinaryElements (before ++ after) ++ remaining := by
  cases opened : isOpen a b
  · simp [RegionBinaryElementTrace, opened] at head
    subst before
    simpa [opened] using fits
  · simp [RegionBinaryElementTrace, opened] at head
    subst before
    simpa [opened, regionBinaryElements] using congrArg ((a, b) :: ·) fits

private theorem regionBinaryMapPrefix {E A B O T : Type} {isOpen : A → B → Bool}
    {left : List A} {right : List B} {events : List (RegionBinaryEvent E A B O T)}
    {reply : RegionMapped (E := E) (O := O) (T := T)}
    (trace : RegionBinaryMapTrace isOpen left right events reply) :
    ∃ rest, (left.zip right).filter (fun (a, b) => isOpen a b) = regionBinaryElements events ++ rest := by
  induction trace with
  | scan left right trace => exact (regionBinaryScanPairs trace).1
  | @selected a b left right reply =>
      exact ⟨((a :: left).zip (b :: right)).filter (fun (a, b) => isOpen a b), rfl⟩
  | @elementError a b left right before error head =>
      refine ⟨(left.zip right).filter (fun (a, b) => isOpen a b), ?_⟩
      simpa only [List.zip_cons_cons, List.append_nil] using
        regionBinaryHeadPairs head (left.zip right) [] _ rfl
  | tailError short rank head tail ih | prepend short rank head tail ih =>
      obtain ⟨rest, fits⟩ := ih
      exact ⟨rest, regionBinaryHeadPairs head _ _ rest fits⟩
  | splat short leftRank rightRank reply head =>
      exact ⟨_, regionBinaryHeadPairs head _ _ _ rfl⟩

private theorem regionBinaryHeadDispatches {E A B O T : Type} {isOpen : A → B → Bool}
    {a : A} {b : B} {before : List (RegionBinaryEvent E A B O T)}
    {reply : Except (RegionPredicateException E) (RegionTruth O)}
    (head : RegionBinaryElementTrace isOpen a b before reply)
    (after : List (RegionBinaryEvent E A B O T)) :
    regionBinaryMaps (before ++ after) = regionBinaryMaps after ∧
    regionBinaryAll (before ++ after) = regionBinaryAll after := by
  cases opened : isOpen a b <;> simp [RegionBinaryElementTrace, opened] at head <;> subst before <;>
    simp [regionBinaryMaps, regionBinaryAll]

private theorem regionBinaryScanDispatches {E A B O T : Type} {isOpen : A → B → Bool}
    {pairs : List (A × B)} {events : List (RegionBinaryEvent E A B O T)}
    {reply : Except (RegionPredicateException E) (List (RegionTruth O))}
    (trace : RegionBinaryScanTrace isOpen pairs events reply) :
    regionBinaryMaps events = [] ∧ regionBinaryAll events = [] := by
  induction trace with
  | empty => exact ⟨rfl, rfl⟩
  | failed head => simpa [regionBinaryMaps, regionBinaryAll] using regionBinaryHeadDispatches head []
  | next head tail ih =>
      obtain ⟨maps, all⟩ := regionBinaryHeadDispatches head _
      exact ⟨maps.trans ih.1, all.trans ih.2⟩

private theorem regionBinaryMapDispatches {E A B O T : Type} {isOpen : A → B → Bool}
    {left : List A} {right : List B} {events : List (RegionBinaryEvent E A B O T)}
    {reply : RegionMapped (E := E) (O := O) (T := T)}
    (trace : RegionBinaryMapTrace isOpen left right events reply) :
    (regionBinaryMaps events).length ≤ 1 ∧ regionBinaryAll events = [] ∧
      (∀ value, reply = .ok value → regionBinaryMaps events = [] →
        regionBinaryElements events = (left.zip right).filter (fun (a, b) => isOpen a b)) := by
  induction trace with
  | @scan left right events actual trace =>
      obtain ⟨maps, all⟩ := regionBinaryScanDispatches trace
      refine ⟨by simp [maps], all, ?_⟩
      intro value returned _
      cases actual with
      | error error => cases returned
      | ok values => exact ((regionBinaryScanPairs trace).2 values rfl).symm
  | selected left right reply =>
      exact ⟨Nat.le_refl _, rfl, by simp [regionBinaryMaps]⟩
  | elementError head =>
      obtain ⟨maps, all⟩ := regionBinaryHeadDispatches head []
      simp only [List.append_nil] at maps all
      exact ⟨by rw [maps]; exact Nat.zero_le 1, all, by simp⟩
  | tailError short rank head tail ih =>
      obtain ⟨maps, all⟩ := regionBinaryHeadDispatches head _
      exact ⟨by simpa only [maps] using ih.1, all.trans ih.2.1, by simp⟩
  | prepend short rank head tail ih =>
      obtain ⟨maps, all⟩ := regionBinaryHeadDispatches head _
      refine ⟨by simpa only [maps] using ih.1, all.trans ih.2.1, ?_⟩
      intro value returned none
      have exactTail := ih.2.2 _ rfl (maps.symm.trans none)
      simpa only [List.append_nil, List.zip_cons_cons] using
        (regionBinaryHeadPairs head _ _ [] (by simp only [List.append_nil, exactTail])).symm
  | splat short leftRank rightRank reply head =>
      obtain ⟨maps, all⟩ := regionBinaryHeadDispatches head _
      exact ⟨by rw [maps]; exact Nat.le_refl _, all, by simp [maps, regionBinaryMaps]⟩

private def RegionBinaryMapErrors {E A B O T : Type}
    (events : List (RegionBinaryEvent E A B O T))
    (reply : RegionMapped (E := E) (O := O) (T := T)) : Prop :=
  ∀ i event, events[i]? = some event →
    ∀ error, regionBinaryError event = some error → i + 1 = events.length ∧ reply = .error error

private theorem regionBinaryHeadErrors {E A B O T : Type} {isOpen : A → B → Bool}
    {a : A} {b : B} {before after : List (RegionBinaryEvent E A B O T)}
    {value : RegionTruth O} {reply returned : RegionMapped (E := E) (O := O) (T := T)}
    (head : RegionBinaryElementTrace isOpen a b before (.ok value))
    (tail : RegionBinaryMapErrors after reply)
    (preserves : ∀ error, reply = .error error → returned = .error error) :
    RegionBinaryMapErrors (before ++ after) returned := by
  cases opened : isOpen a b <;> simp [RegionBinaryElementTrace, opened] at head <;> subst before
  · simp only [List.nil_append]
    intro i event found error failed
    obtain ⟨last, same⟩ := tail i event found error failed
    exact ⟨last, preserves error same⟩
  · intro i event found error failed
    cases i with
    | zero =>
        cases found
        cases failed
    | succ i =>
        obtain ⟨last, same⟩ := tail i event found error failed
        exact ⟨by simp only [List.cons_append, List.nil_append, List.length_cons]; omega, preserves error same⟩

private theorem regionBinaryMapErrors {E A B O T : Type} {isOpen : A → B → Bool}
    {left : List A} {right : List B} {events : List (RegionBinaryEvent E A B O T)}
    {reply : RegionMapped (E := E) (O := O) (T := T)}
    (trace : RegionBinaryMapTrace isOpen left right events reply) : RegionBinaryMapErrors events reply := by
  induction trace with
  | scan left right trace =>
      intro i event found error failed
      obtain ⟨last, same⟩ := (regionBinaryScanEvents trace i event found).2 error failed
      exact ⟨last, by rw [same]; rfl⟩
  | selected left right reply =>
      intro i event found error failed
      cases i with
      | zero =>
          cases found
          cases reply <;> simp_all [regionBinaryError]
      | succ i => simp at found
  | @elementError a b left right before error head =>
      have trace := RegionBinaryScanTrace.failed (pairs := []) head
      intro i event found detected failed
      obtain ⟨last, same⟩ := (regionBinaryScanEvents trace i event found).2 detected failed
      cases Except.error.inj same
      exact ⟨last, rfl⟩
  | tailError short rank head tail ih =>
      exact regionBinaryHeadErrors head ih (fun _ same => same)
  | prepend short rank head tail ih =>
      exact regionBinaryHeadErrors head ih (fun _ impossible => by cases impossible)
  | splat short leftRank rightRank reply head =>
      apply regionBinaryHeadErrors head (reply := reply.map Sum.inl) ?_ (fun _ same => same)
      intro i event found error failed
      cases i with
      | zero => cases found; cases failed
      | succ i =>
          cases i with
          | zero =>
              cases found
              cases reply <;> simp_all [regionBinaryError, Except.map]
          | succ i => simp at found

private def RegionBinaryEarlierElements {E A B O T : Type}
    (events : List (RegionBinaryEvent E A B O T)) (i : Nat) : Prop :=
  ∀ j event, j < i → events[j]? = some event → ∃ a b reply, event = .element a b reply

private def RegionBinaryMapOrder {E A B O T : Type}
    (left : List A) (right : List B) (events : List (RegionBinaryEvent E A B O T)) : Prop :=
  ∀ (i : Nat) (event : RegionBinaryEvent E A B O T), events[i]? = some event →
    match event with
    | .element _ _ _ => RegionBinaryEarlierElements events i
    | .map a b _ =>
        a ≠ [] ∧ b ≠ [] ∧
        (∃ frontA frontB, left = frontA ++ a ∧ right = frontB ++ b ∧ frontA.length = frontB.length) ∧
        ((a = left ∧ b = right) ∨ (left.length < 32 ∧ 2 ≤ a.length)) ∧
        RegionBinaryEarlierElements events i
    | .splat _ tail _ =>
        ∃ j a b, j + 1 = i ∧ events[j]? = some (.map a b (.ok (.inr tail)))
    | .all _ => False

private theorem regionBinaryHeadOrder {E A B O T : Type} {isOpen : A → B → Bool}
    {a : A} {b : B} {left : List A} {right : List B}
    {before after : List (RegionBinaryEvent E A B O T)} {value : RegionTruth O}
    (head : RegionBinaryElementTrace isOpen a b before (.ok value))
    (short : (a :: left).length < 32) (rank : 2 ≤ left.length)
    (tail : RegionBinaryMapOrder left right after) :
    RegionBinaryMapOrder (a :: left) (b :: right) (before ++ after) := by
  have front (k : Nat) (event : RegionBinaryEvent E A B O T) (present : before[k]? = some event) :
      ∃ a b reply, event = RegionBinaryEvent.element a b reply := by
    cases opened : isOpen a b <;> simp [RegionBinaryElementTrace, opened] at head <;> subst before
    · simp at present
    · cases k with
      | zero => cases present; exact ⟨_, _, _, rfl⟩
      | succ k => simp at present
  have earlier (i : Nat) (afterStart : before.length ≤ i)
      (valid : RegionBinaryEarlierElements after (i - before.length)) :
      RegionBinaryEarlierElements (before ++ after) i := by
    intro j event less present
    by_cases inside : j < before.length
    · rw [List.getElem?_append_left inside] at present
      exact front j event present
    · rw [List.getElem?_append_right (by omega)] at present
      exact valid _ event (by omega) present
  intro i event found
  by_cases inside : i < before.length
  · rw [List.getElem?_append_left inside] at found
    obtain ⟨left, right, reply, rfl⟩ := front i event found
    intro j earlier less present
    rw [List.getElem?_append_left (by omega)] at present
    exact front j earlier present
  · rw [List.getElem?_append_right (by omega)] at found
    have valid := tail (i - before.length) event found
    cases event with
    | element _ _ _ => exact earlier i (by omega) valid
    | map selectedA selectedB reply =>
        obtain ⟨nonemptyA, nonemptyB, ⟨frontA, frontB, matchesA, matchesB, same⟩, origin, order⟩ := valid
        refine ⟨nonemptyA, nonemptyB, ⟨a :: frontA, b :: frontB, ?_, ?_, ?_⟩,
          .inr ⟨short, ?_⟩, earlier i (by omega) order⟩
        · simpa only [List.cons_append] using congrArg (a :: ·) matchesA
        · simpa only [List.cons_append] using congrArg (b :: ·) matchesB
        · simp only [List.length_cons, same]
        · rcases origin with ⟨rfl, _⟩ | ⟨_, enough⟩
          · exact rank
          · exact enough
    | splat _ _ _ =>
        obtain ⟨j, x, y, previous, selected⟩ := valid
        refine ⟨before.length + j, x, y, by omega, ?_⟩
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        exact selected
    | all _ => exact valid

private theorem regionBinaryMapOrder {E A B O T : Type} {isOpen : A → B → Bool}
    {left : List A} {right : List B} {events : List (RegionBinaryEvent E A B O T)}
    {reply : RegionMapped (E := E) (O := O) (T := T)}
    (trace : RegionBinaryMapTrace isOpen left right events reply) : RegionBinaryMapOrder left right events := by
  induction trace with
  | scan left right trace =>
      intro i event found
      obtain ⟨a, b, reply, rfl⟩ := (regionBinaryScanEvents trace i event found).1
      intro j earlier less present
      exact (regionBinaryScanEvents trace j earlier present).1
  | selected left right reply =>
      intro i event found
      cases i with
      | zero =>
          cases found
          exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ⟨[], [], rfl, rfl, rfl⟩,
            .inl ⟨rfl, rfl⟩, by simp [RegionBinaryEarlierElements]⟩
      | succ i => simp at found
  | @elementError a b left right before error head =>
      have scan := RegionBinaryScanTrace.failed (pairs := []) head
      intro i event found
      obtain ⟨a, b, reply, rfl⟩ := (regionBinaryScanEvents scan i event found).1
      intro j earlier less present
      exact (regionBinaryScanEvents scan j earlier present).1
  | tailError short rank head tail ih | prepend short rank head tail ih =>
      exact regionBinaryHeadOrder head short rank ih
  | @splat a b left right before value other short leftRank rightRank reply head =>
      apply regionBinaryHeadOrder head short leftRank
      intro i event found
      cases i with
      | zero =>
          cases found
          have nonemptyLeft : left ≠ [] := by intro empty; simp [empty] at leftRank
          have nonemptyRight : right ≠ [] := by intro empty; simp [empty] at rightRank
          exact ⟨nonemptyLeft, nonemptyRight, ⟨[], [], rfl, rfl, rfl⟩,
            .inl ⟨rfl, rfl⟩, by simp [RegionBinaryEarlierElements]⟩
      | succ i =>
          cases i with
          | zero =>
              cases found
              exact ⟨0, left, right, rfl, rfl⟩
          | succ i => simp at found

private theorem regionBinaryProperSuffix {E A B O T : Type} {isOpen : A → B → Bool}
    {a : A} {b : B} {left : List A} {right : List B} {events : List (RegionBinaryEvent E A B O T)}
    {reply returned : RegionMapped (E := E) (O := O) (T := T)}
    (trace : RegionBinaryMapTrace isOpen left right events reply) :
    RegionBinaryEvent.map (a :: left) (b :: right) returned ∉ events := by
  intro member
  obtain ⟨i, found⟩ := List.getElem?_of_mem member
  obtain ⟨frontA, frontB, matchesA, _, _⟩ := (regionBinaryMapOrder trace i _ found).2.2.1
  have lengths := congrArg List.length matchesA
  simp only [List.length_append, List.length_cons] at lengths
  omega

private theorem regionBinaryHeadNotMap {E A B O T : Type} {isOpen : A → B → Bool}
    {a : A} {b : B} {before : List (RegionBinaryEvent E A B O T)}
    {reply : Except (RegionPredicateException E) (RegionTruth O)}
    (head : RegionBinaryElementTrace isOpen a b before reply)
    (left : List A) (right : List B) (returned : RegionMapped (E := E) (O := O) (T := T)) :
    RegionBinaryEvent.map left right returned ∉ before := by
  cases opened : isOpen a b <;> simp [RegionBinaryElementTrace, opened] at head <;> subst before <;> simp

private theorem regionBinaryRootMapOrigin {E A B O T : Type} {isOpen : A → B → Bool}
    {left : List A} {right : List B} {events : List (RegionBinaryEvent E A B O T)}
    {reply : RegionMapped (E := E) (O := O) (T := T)}
    (trace : RegionBinaryMapTrace isOpen left right events reply) (returned : RegionMapped)
    (member : RegionBinaryEvent.map left right returned ∈ events) :
    events = [.map left right returned] ∧ reply = returned := by
  cases trace with
  | scan left right trace =>
      obtain ⟨i, found⟩ := List.getElem?_of_mem member
      obtain ⟨a, b, answer, impossible⟩ := (regionBinaryScanEvents trace i _ found).1
      cases impossible
  | selected left right reply =>
      have same := List.mem_singleton.mp member
      cases same
      exact ⟨rfl, rfl⟩
  | elementError head => exact False.elim (regionBinaryHeadNotMap head _ _ _ member)
  | tailError short rank head tail | prepend short rank head tail =>
      exact False.elim ((List.mem_append.mp member).elim
        (regionBinaryHeadNotMap head _ _ _) (regionBinaryProperSuffix tail))
  | @splat a b left right before value other short leftRank rightRank reply head =>
      rcases List.mem_append.mp member with first | last
      · exact False.elim (regionBinaryHeadNotMap head _ _ _ first)
      · rcases List.mem_cons.mp last with same | last
        · have impossible := congrArg (fun event : RegionBinaryEvent E A B O T =>
            match event with | .map left _ _ => left.length | _ => 0) same
          simp only [List.length_cons] at impossible
          omega
        · have impossible := List.mem_singleton.mp last
          cases impossible

private def RegionBinaryContinuation {E O T : Type}
    (mapped : RegionMapped (E := E) (O := O) (T := T))
    (events : List (RegionAllEvent E O T))
    (reply : Except (RegionPredicateException E) (RegionTruth O)) : Prop :=
  match mapped with
  | .error error => events = [] ∧ reply = .error error
  | .ok (.inl fields) => RegionAllCallOrder fields events reply
  | .ok (.inr other) => events = [.other other reply]

private theorem regionBinaryContinuationTerminal {E O T : Type}
    {mapped : RegionMapped (E := E) (O := O) (T := T)}
    {events : List (RegionAllEvent E O T)}
    {reply : Except (RegionPredicateException E) (RegionTruth O)}
    (trace : RegionBinaryContinuation mapped events reply)
    (i : Nat) (event : RegionAllEvent E O T) (found : events[i]? = some event) :
    (∀ error, regionAllEventResult event = .error error → i + 1 = events.length ∧ reply = .error error) ∧
    (∀ returned, regionAllDirectResult event = some returned → i + 1 = events.length ∧ reply = returned) := by
  cases mapped with
  | error error =>
      obtain ⟨empty, _⟩ := trace
      simp [empty] at found
  | ok value =>
      cases value with
      | inl fields =>
          have ordered : RegionAllCallOrder fields events reply := trace
          have terminal := ordered.2 i event found
          exact ⟨terminal.1, terminal.2.1⟩
      | inr other =>
          change events = [.other other reply] at trace
          subst events
          cases i with
          | zero =>
              cases found
              exact ⟨fun error same => ⟨rfl, same⟩,
                fun returned same => ⟨rfl, Option.some.inj same⟩⟩
          | succ i => simp at found

private theorem regionBinaryComposeContract {E A B O T : Type} {isOpen : A → B → Bool}
    {left : List A} {right : List B} {mapEvents : List (RegionBinaryEvent E A B O T)}
    {mapped : RegionMapped (E := E) (O := O) (T := T)}
    {allEvents : List (RegionAllEvent E O T)}
    {reply : Except (RegionPredicateException E) (RegionTruth O)}
    (map : RegionBinaryMapTrace isOpen left right mapEvents mapped)
    (all : RegionBinaryContinuation mapped allEvents reply) :
    RegionBinaryObservationContract left right ((left.zip right).filter fun (a, b) => isOpen a b)
      (mapEvents ++ allEvents.map RegionBinaryEvent.all) reply := by
  let suffix := allEvents.map (RegionBinaryEvent.all (A := A) (B := B))
  have projections (events : List (RegionAllEvent E O T)) :
      regionBinaryElements (events.map (RegionBinaryEvent.all (A := A) (B := B))) = [] ∧
      regionBinaryMaps (events.map (RegionBinaryEvent.all (A := A) (B := B))) = [] := by
    induction events with
    | nil => exact ⟨rfl, rfl⟩
    | cons head tail ih => exact ih
  have elements : regionBinaryElements (mapEvents ++ suffix) = regionBinaryElements mapEvents := by
    rw [show regionBinaryElements (mapEvents ++ suffix) =
      regionBinaryElements mapEvents ++ regionBinaryElements suffix from List.filterMap_append,
      (projections allEvents).1, List.append_nil]
  have maps : regionBinaryMaps (mapEvents ++ suffix) = regionBinaryMaps mapEvents := by
    rw [show regionBinaryMaps (mapEvents ++ suffix) =
      regionBinaryMaps mapEvents ++ regionBinaryMaps suffix from List.filterMap_append,
      (projections allEvents).2, List.append_nil]
  obtain ⟨limit, noAll, complete⟩ := regionBinaryMapDispatches map
  have projectAll : regionBinaryAll (mapEvents ++ suffix) = allEvents := by
    rw [show regionBinaryAll (mapEvents ++ suffix) = regionBinaryAll mapEvents ++ regionBinaryAll suffix
      from List.filterMap_append, noAll, List.nil_append]
    exact regionBinaryAllProjection allEvents
  have earlier (i : Nat) (inside : i < mapEvents.length) (trace : RegionBinaryEarlierElements mapEvents i) :
      RegionBinaryEarlierElements (mapEvents ++ suffix) i := by
    intro j event less found
    rw [List.getElem?_append_left (by omega)] at found
    exact trace j event less found
  change RegionBinaryObservationContract left right _ (mapEvents ++ suffix) reply
  refine ⟨by rw [elements]; exact regionBinaryMapPrefix map,
    by rw [maps]; exact limit, ?_, ?_⟩
  · rintro ⟨noMap, finishes⟩
    rw [maps] at noMap
    rw [elements]
    cases mapped with
    | error error =>
        obtain ⟨empty, failed⟩ := all
        rw [projectAll, empty, failed] at finishes
        rcases finishes with ⟨value, impossible⟩ | impossible
        · cases impossible
        · exact False.elim (impossible rfl)
    | ok value => exact complete value rfl noMap
  · intro i event found
    by_cases inside : i < mapEvents.length
    · rw [List.getElem?_append_left inside] at found
      have origin := regionBinaryMapOrder map i event found
      refine ⟨?_, ?_⟩
      · intro error failed
        obtain ⟨last, same⟩ := regionBinaryMapErrors map i event found error failed
        rw [same] at all
        obtain ⟨empty, final⟩ := all
        exact ⟨by simp [suffix, empty, last], final⟩
      · cases event with
        | element _ _ _ => exact earlier i inside origin
        | map a b returned =>
            obtain ⟨ha, hb, suffixes, place, prefixElements⟩ := origin
            refine ⟨ha, hb, suffixes, place, earlier i inside prefixElements, ?_, ?_⟩
            · intro other matchesA matchesB returnedOther
              subst a b returned
              obtain ⟨shape, same⟩ := regionBinaryRootMapOrigin map _
                (List.mem_of_getElem? found)
              rw [same] at all
              change allEvents = [.other other reply] at all
              simp [suffix, all]
            · intro fields matchesA matchesB returnedFields
              subst a b returned
              obtain ⟨_, same⟩ := regionBinaryRootMapOrigin map _
                (List.mem_of_getElem? found)
              rw [same] at all
              rw [projectAll]
              exact all
        | splat _ _ _ =>
            obtain ⟨j, a, b, previous, selected⟩ := origin
            refine ⟨a, b, ?_⟩
            rw [show i - 1 = j by omega, List.getElem?_append_left (by omega)]
            exact selected
        | all _ => exact False.elim origin
    · rw [List.getElem?_append_right (by omega)] at found
      have allAt (k : Nat) (event : RegionBinaryEvent E A B O T) (atEvent : suffix[k]? = some event) :
          ∃ actual, allEvents[k]? = some actual ∧ event = .all actual := by
        change (allEvents.map RegionBinaryEvent.all)[k]? = some event at atEvent
        rw [List.getElem?_map] at atEvent
        cases lookup : allEvents[k]? with
        | none => simp [lookup] at atEvent
        | some actual =>
            exact ⟨actual, rfl, (Option.some.inj (by simpa only [lookup, Option.map_some] using atEvent)).symm⟩
      obtain ⟨actual, atActual, rfl⟩ := allAt _ event found
      obtain ⟨errors, returns⟩ := regionBinaryContinuationTerminal all _ actual atActual
      have terminal (last : i - mapEvents.length + 1 = allEvents.length) :
          i + 1 = (mapEvents ++ suffix).length := by
        simp only [suffix, List.length_append, List.length_map]
        omega
      refine ⟨?_, ?_, ?_⟩
      · intro error failed
        cases checked : regionAllEventResult actual with
        | ok value => simp [regionBinaryError, checked] at failed
        | error actualError =>
            obtain ⟨last, same⟩ := errors error (by simpa [regionBinaryError, checked] using failed)
            exact ⟨terminal last, same⟩
      · intro j later after reached
        rw [List.getElem?_append_right (by omega)] at reached
        obtain ⟨actual, _, same⟩ := allAt _ later reached
        exact ⟨actual, same⟩
      · intro returned detected
        obtain ⟨last, same⟩ := returns returned detected
        exact ⟨terminal last, same⟩

private theorem regionBinaryRecordsWeaken {E S Event A : Type}
    {action : RegionPredicateM E (S × List (S × S × Event)) A}
    {original valid : List Event → Except (RegionPredicateException E) A → Prop}
    (proof : RegionBinaryRecords action original) (weakens : ∀ events reply, original events reply → valid events reply) :
    RegionBinaryRecords action valid := by
  intro initial past
  have traced := proof initial past
  cases ran : action.run (initial, past) with
  | none => trivial
  | some pair =>
      obtain ⟨reply, final, records⟩ := pair
      rw [ran] at traced
      obtain ⟨fresh, assembled, state, observed⟩ := traced
      exact ⟨fresh, assembled, state, weakens _ _ observed⟩

private theorem regionBinaryOtherMapTrace {E A B O T : Type} {isOpen : A → B → Bool}
    {a : A} {b : B} {left : List A} {right : List B} {events : List (RegionBinaryEvent E A B O T)}
    {reply : RegionMapped (E := E) (O := O) (T := T)}
    (trace : RegionBinaryMapTrace isOpen (a :: left) (b :: right) events reply)
    (other : T) (returned : reply = .ok (.inr other)) :
    events = [.map (a :: left) (b :: right) (.ok (.inr other))] := by
  cases trace with
  | scan _ _ trace =>
      rename_i reply
      cases reply <;> cases returned
  | selected _ _ _ => cases returned; rfl
  | elementError _ | tailError _ _ _ _ | prepend _ _ _ _ => cases returned
  | splat _ _ _ reply _ => cases reply <;> cases returned

private theorem regionBinaryRecordsRecursive {E S A B O T : Type} {isOpen : A → B → Bool}
    (ops : BinaryTupleMapOps (RegionPredicateM E (S × List (S × S × RegionBinaryEvent E A B O T)))
      A B (RegionTruth O) T) (a : A) (b : B) (left : List A) (right : List B)
    (short : (a :: left).length < 32) (leftRank : 2 ≤ left.length) (rightRank : 2 ≤ right.length)
    (head : RegionBinaryRecords (ops.element a b) (RegionBinaryElementTrace isOpen a b))
    (tail : RegionBinaryRecords (binaryTupleMapDispatch ops left right) (RegionBinaryMapTrace isOpen left right))
    (splat : ∀ value other, RegionBinaryRecords (ops.applyIterateOther value other)
      (fun events reply => events = [.splat value other reply])) :
    RegionBinaryRecords (do let value ← ops.element a b
                            match ← binaryTupleMapDispatch ops left right with
                            | .inl values => pure (.inl (value :: values))
                            | .inr other => return .inl (← ops.applyIterateOther value other))
      (RegionBinaryMapTrace isOpen (a :: left) (b :: right)) := by
  apply regionBinaryRecordsBind (nextValid := fun value events reply =>
    ∀ before, RegionBinaryElementTrace isOpen a b before (.ok value) →
      RegionBinaryMapTrace isOpen (a :: left) (b :: right) (before ++ events) reply) head
  · intro value
    apply regionBinaryRecordsBind (nextValid := fun returned events reply =>
      match returned with
      | .inl values => events = [] ∧ reply = .ok (.inl (value :: values))
      | .inr other => ∃ splatReply, reply = splatReply.map Sum.inl ∧ events = [.splat value other splatReply]) tail
    · intro returned
      cases returned with
      | inl values => exact regionBinaryRecordsPure (Sum.inl (value :: values) : Sum (List (RegionTruth O)) T)
      | inr other =>
          exact regionBinaryRecordsMapResult (splat value other) Sum.inl
            (fun events reply traced => ⟨reply, rfl, traced⟩)
    · intro events error traced
      exact fun before observed => RegionBinaryMapTrace.tailError short leftRank observed traced
    · intro prefixEvents suffixEvents returned reply traced next before observed
      cases returned with
      | inl values =>
          obtain ⟨rfl, rfl⟩ := next
          simpa only [List.append_nil] using RegionBinaryMapTrace.prepend short leftRank observed traced
      | inr other =>
          obtain ⟨splatReply, rfl, rfl⟩ := next
          cases left with
          | nil => simp at leftRank
          | cons a left =>
              cases right with
              | nil => simp at rightRank
              | cons b right =>
                  rw [regionBinaryOtherMapTrace traced other rfl]
                  exact RegionBinaryMapTrace.splat short leftRank rightRank splatReply observed
  · exact fun _ _ => .elementError
  · intro before after value reply observed next
    exact next before observed

private theorem regionBinaryRecordsDispatch {E S A B O T : Type} {isOpen : A → B → Bool}
    (ops : BinaryTupleMapOps (RegionPredicateM E (S × List (S × S × RegionBinaryEvent E A B O T)))
      A B (RegionTruth O) T)
    (element : ∀ a b, RegionBinaryRecords (ops.element a b) (RegionBinaryElementTrace isOpen a b))
    (select : ∀ left right action, ops.selected ops.element left right = some action →
      RegionBinaryRecords action (fun events reply => events = [.map left right reply]))
    (splat : ∀ value other, RegionBinaryRecords (ops.applyIterateOther value other)
      (fun events reply => events = [.splat value other reply]))
    (left : List A) (right : List B) (rank : left.length = right.length) :
    RegionBinaryRecords (binaryTupleMapDispatch ops left right) (RegionBinaryMapTrace isOpen left right) := by
  have scan (a : List A) (b : List B) := regionBinaryRecordsMapResult
    (regionBinaryRecordsScan ops.element element (a.zip b)) Sum.inl (fun _ _ => RegionBinaryMapTrace.scan a b)
  induction left generalizing right with
  | nil =>
      have empty : right = [] := List.length_eq_zero_iff.mp rank.symm
      subst right
      rw [binaryTupleMapDispatch.eq_def]
      exact scan [] []
  | cons a left ih =>
      cases right with
      | nil => cases rank
      | cons b right =>
          rw [binaryTupleMapDispatch.eq_def]
          simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, if_false]
          cases selected : ops.selected ops.element (a :: left) (b :: right) with
          | some action =>
              apply regionBinaryRecordsWeaken (select _ _ action selected)
              intro events reply recorded
              subst events
              exact .selected _ _ reply
          | none =>
              by_cases large : (32 ≤ (a :: left).length && 32 ≤ (b :: right).length) = true
              · simp only [large, if_true]
                exact scan _ _
              · simp only [large, Bool.false_eq_true, if_false]
                have short : (a :: left).length < 32 := by
                  apply Nat.lt_of_not_ge
                  intro long
                  have longRight : 32 ≤ (b :: right).length := rank ▸ long
                  exact large (by simp only [decide_eq_true long, decide_eq_true longRight, Bool.true_and])
                have restRank : left.length = right.length := Nat.succ.inj rank
                cases left with
                | nil =>
                    have empty : right = [] := List.length_eq_zero_iff.mp restRank.symm
                    subst right
                    simpa only [List.zip_cons_cons, List.zip_nil_left, List.mapM_cons, List.mapM_nil,
                      pure_bind, bind_assoc] using scan [a] [b]
                | cons next remaining =>
                    cases right with
                    | nil => cases restRank
                    | cons second remainingRight =>
                        cases remaining with
                        | nil =>
                            have empty : remainingRight = [] := List.length_eq_zero_iff.mp (Nat.succ.inj restRank.symm)
                            subst remainingRight
                            simpa only [List.zip_cons_cons, List.zip_nil_left, List.mapM_cons, List.mapM_nil,
                              pure_bind, bind_assoc] using scan [a, next] [b, second]
                        | cons third remaining =>
                            cases remainingRight with
                            | nil => cases restRank
                            | cons fourth remainingRight =>
                                dsimp only
                                have checked := regionBinaryRecordsRecursive ops a b _ _ short
                                  (by simp) (by simp) (element a b) (ih _ restRank) splat
                                refine Eq.mp ?_ checked
                                congr 1
                                congr 1
                                funext head
                                congr 1
                                funext returned
                                cases returned <;> rfl

private def regionEqualityOpen {C : Type} (a b : RegionConversionField C) : Bool :=
  match a, b with
  | .inl _, .inl _ => false
  | _, _ => true

private def regionMembershipOpen {C : Type} (_ : I64) (field : RegionConversionField C) : Bool :=
  match field with
  | .inl _ => false
  | .inr _ => true

private theorem regionEqualityMapRecords {E S C Tag O T : Type}
    (ops : RegionEqualityOps (RegionPredicateM E S) C Tag O T)
    (left right : List (RegionConversionField C)) (rank : left.length = right.length) :
    let observed := observeRegionEqualityOps ops
    RegionBinaryRecords (binaryTupleMapDispatch {
      element := regionEqualField observed
      selected := fun f a b =>
        if regionConversionHasCustom a || regionConversionHasCustom b then observed.selectedMap f a b else none
      applyIterateOther := observed.applyIterateOther
    } left right) (RegionBinaryMapTrace regionEqualityOpen left right) := by
  dsimp only
  apply regionBinaryRecordsDispatch _ ?_ ?_ ?_ _ _ rank
  · intro a b
    cases a <;> cases b
    · intro initial past
      simp only [regionEqualField, regionConversionLift]
      rename_i first second
      cases Models1Group5.rangeEqual64 first second <;>
        exact ⟨[], by simp, .nil initial, rfl⟩
    all_goals exact regionBinaryRecordsObserve _ _
  · intro a b action chosen
    dsimp only at chosen
    split at chosen
    · simp only [observeRegionEqualityOps] at chosen
      cases selection : ops.selectedMap (regionEqualField ops) a b with
      | none => simp [selection] at chosen
      | some selected =>
          simp only [selection, Option.map_some, Option.some.injEq] at chosen
          subst action
          exact regionBinaryRecordsObserve _ _
    · cases chosen
  · intro head other
    exact regionBinaryRecordsObserve _ _

private theorem regionMembershipMapRecords {E S C Tag O T : Type}
    (ops : RegionMembershipOps (RegionPredicateM E S) C Tag O T)
    (index : CI) (fields : List (RegionConversionField C)) (rank : index.length = fields.length) :
    let observed := observeRegionMembershipOps ops
    RegionBinaryRecords (binaryTupleMapDispatch {
      element := regionContainsField observed
      selected := fun f coordinates ranges =>
        if regionConversionHasCustom ranges then observed.selectedMap f coordinates ranges else none
      applyIterateOther := observed.applyIterateOther
    } index fields) (RegionBinaryMapTrace regionMembershipOpen index fields) := by
  dsimp only
  apply regionBinaryRecordsDispatch _ ?_ ?_ ?_ _ _ rank
  · intro coordinate field
    cases field
    · intro initial past
      simp only [regionContainsField, regionConversionLift]
      rename_i native
      cases Models1Group5.RangeDependencies.rangeMembership coordinate native <;>
        exact ⟨[], by simp, .nil initial, rfl⟩
    · exact regionBinaryRecordsObserve _ _
  · intro coordinates ranges action chosen
    dsimp only at chosen
    split at chosen
    · simp only [observeRegionMembershipOps] at chosen
      cases selection : ops.selectedMap (regionContainsField ops) coordinates ranges with
      | none => simp [selection] at chosen
      | some selected =>
          simp only [selection, Option.map_some, Option.some.injEq] at chosen
          subst action
          exact regionBinaryRecordsObserve _ _
    · cases chosen
  · intro head other
    exact regionBinaryRecordsObserve _ _

private theorem regionBinaryThread {S Event : Type} {initial final : S}
    {records : List (S × S × Event)} (chain : IntegerConstructorChain initial final records) :
    RegionConversionStateThread initial final records := by
  have thread := integerConstructorChainThread chain
  refine ⟨?_, ?_, thread.2.2, ?_⟩
  · intro empty
    subst records
    exact thread.1
  · intro record atHead
    cases records with
    | nil => cases atHead
    | cons first rest =>
        have same : first = record := Option.some.inj atHead
        subst record
        exact thread.1
  · intro record last
    exact (thread.2.1 record last).symm

private theorem regionBinaryChain {S Event : Type} (initial final : S)
    (records : List (S × S × Event)) (thread : RegionConversionStateThread initial final records) :
    IntegerConstructorChain initial final records := by
  induction records generalizing initial with
  | nil =>
      have same := thread.1 rfl
      subst final
      exact .nil initial
  | cons head rest ih =>
      obtain ⟨start, middle, event⟩ := head
      have same : start = initial := thread.2.1 _ rfl
      subst start
      apply IntegerConstructorChain.cons
      apply ih
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro empty
        subst rest
        exact (thread.2.2.2 _ rfl).symm
      · intro record atHead
        exact (thread.2.2.1 0 _ record rfl atHead).symm
      · intro i first next atFirst atNext
        exact thread.2.2.1 (i + 1) first next atFirst atNext
      · intro record atLast
        have nonempty : rest ≠ [] := by intro empty; simp [empty] at atLast
        apply thread.2.2.2 record
        simpa only [List.getLast?_cons_of_ne_nil nonempty] using atLast

private theorem regionBinaryChainTag {S A B : Type} {initial final : S}
    {records : List (S × S × A)} (chain : IntegerConstructorChain initial final records) (emit : A → B) :
    IntegerConstructorChain initial final (records.map fun (start, finish, event) => (start, finish, emit event)) := by
  induction chain with
  | nil initial => exact .nil initial
  | cons first middle final event tail chain ih => exact .cons _ _ _ _ _ ih

/-- The state and call-order projection of tuple `all`, with no arity
premise on tuples returned by selected map overloads. -/
def RegionAllTupleTrace : Prop :=
  ∀ (E S Tag O T : Type) (inst : DecidableEq Tag),
    letI := inst
    ∀ (ops : RegionAllOps (RegionPredicateM E S) Tag O T) (fields : List (RegionTruth O)) (initial : S),
      match (regionAllResult (observeRegionAllOps id ops) (.inl fields)).run (initial, []) with
      | none => True
      | some (reply, (final, records)) =>
          RegionConversionStateThread initial final records ∧
          RegionAllCallOrder fields (records.map fun record => record.2.2) reply

private theorem regionBinaryAllRecords {E S A B Tag O T : Type} [inst : DecidableEq Tag]
    (allTuple : RegionAllTupleTrace) (ops : RegionAllOps (RegionPredicateM E S) Tag O T)
    (value : Sum (List (RegionTruth O)) T) :
    RegionBinaryRecords (regionAllResult (observeRegionAllOps (RegionBinaryEvent.all (A := A) (B := B)) ops) value)
      (fun events reply => ∃ allEvents, events = allEvents.map RegionBinaryEvent.all ∧
        RegionBinaryContinuation (.ok value) allEvents reply) := by
  cases value with
  | inr other =>
      apply regionBinaryRecordsWeaken (regionBinaryRecordsObserve (ops.otherAll other)
        (fun reply => RegionBinaryEvent.all (A := A) (B := B) (.other other reply)))
      intro events reply shape
      subst events
      exact ⟨[.other other reply], rfl, rfl⟩
  | inl fields =>
      intro initial past
      let emit := RegionBinaryEvent.all (E := E) (A := A) (B := B) (O := O) (T := T)
      have tagged := regionRetagsAll emit ops (.inl fields) (initial, []) past
      have traced := allTuple E S Tag O T inst ops fields initial
      simp only [regionRetagState, List.map_nil, List.append_nil] at tagged
      rw [tagged]
      cases ran : (regionAllResult (observeRegionAllOps id ops) (.inl fields)).run (initial, []) with
      | none => trivial
      | some pair =>
          obtain ⟨reply, final, records⟩ := pair
          rw [ran] at traced
          refine ⟨records.map (fun (start, finish, event) => (start, finish, emit event)), rfl,
            regionBinaryChainTag (regionBinaryChain initial final records traced.1) emit,
            records.map (fun record => record.2.2), ?_, ?_⟩
          · simp only [List.map_map]
            rfl
          · exact traced.2

private theorem regionBinaryRecordsFinish {E S A B Tag O T : Type} [DecidableEq Tag]
    {isOpen : A → B → Bool} {left : List A} {right : List B}
    (mapAction : RegionPredicateM E (S × List (S × S × RegionBinaryEvent E A B O T))
      (Sum (List (RegionTruth O)) T))
    (mapTrace : RegionBinaryRecords mapAction (RegionBinaryMapTrace isOpen left right))
    (allTuple : RegionAllTupleTrace) (ops : RegionAllOps (RegionPredicateM E S) Tag O T) :
    RegionBinaryRecords
      (mapAction >>= regionAllResult (observeRegionAllOps RegionBinaryEvent.all ops))
      (RegionBinaryObservationContract left right ((left.zip right).filter fun (a, b) => isOpen a b)) := by
  apply regionBinaryRecordsBind mapTrace (regionBinaryAllRecords allTuple ops)
  · intro events error trace
    simpa only [List.map_nil, List.append_nil] using
      regionBinaryComposeContract trace (allEvents := []) (reply := .error error) ⟨rfl, rfl⟩
  · intro first second value answer trace after
    obtain ⟨allEvents, rfl, after⟩ := after
    exact regionBinaryComposeContract trace after

private theorem regionBinaryRecordsOutcome {E S Event A : Type}
    {action : RegionPredicateM E (S × List (S × S × Event)) A}
    {valid : List Event → Except (RegionPredicateException E) A → Prop}
    (checked : RegionBinaryRecords action valid) (initial : S) :
    match action.run (initial, []) with
    | none => True
    | some (reply, (final, records)) =>
        RegionConversionStateThread initial final records ∧ valid (records.map fun r => r.2.2) reply := by
  have traced := checked initial []
  cases ran : action.run (initial, []) with
  | none => trivial
  | some pair =>
      obtain ⟨reply, final, records⟩ := pair
      rw [ran] at traced
      obtain ⟨fresh, same, state, contract⟩ := traced
      simp only [List.nil_append] at same
      subst records
      exact ⟨regionBinaryThread state, contract⟩

theorem regionEqualityObservations_ofAll (allTuple : RegionAllTupleTrace) :
    RegionEqualityObservations := by
  intro E S C Tag O T inst
  letI := inst
  intro ops left right initial rank _
  refine ⟨regionEqualityObservationErases ops left right rank initial, ?_⟩
  have same : (fun pair : RegionConversionField C × RegionConversionField C =>
      match pair with | (.inl _, .inl _) => false | _ => true) =
      (fun (a, b) => regionEqualityOpen a b) := by
    funext pair
    obtain ⟨a, b⟩ := pair
    cases a <;> cases b <;> rfl
  rw [same]
  have traced := regionBinaryRecordsFinish _ (regionEqualityMapRecords ops left right rank) allTuple ops.allOps
  change RegionBinaryRecords (regionEqual (observeRegionEqualityOps ops) left right) _ at traced
  have checked := regionBinaryRecordsOutcome traced initial
  cases ran : (regionEqual (observeRegionEqualityOps ops) left right).run (initial, []) with
  | none => trivial
  | some pair =>
      obtain ⟨reply, final, records⟩ := pair
      rw [ran] at checked
      exact checked

theorem regionMembershipObservations_ofAll (allTuple : RegionAllTupleTrace) :
    RegionMembershipObservations := by
  intro E S C Tag O T inst
  letI := inst
  intro ops index fields initial rank _
  refine ⟨regionMembershipObservationErases ops index fields rank initial, ?_⟩
  have same : (fun pair : I64 × RegionConversionField C =>
      match pair.2 with | .inl _ => false | .inr _ => true) =
      (fun (a, b) => regionMembershipOpen a b) := by
    funext pair
    cases pair
    rfl
  rw [same]
  have traced := regionBinaryRecordsFinish _ (regionMembershipMapRecords ops index fields rank) allTuple ops.allOps
  change RegionBinaryRecords (regionContains (observeRegionMembershipOps ops) index fields) _ at traced
  have checked := regionBinaryRecordsOutcome traced initial
  cases ran : (regionContains (observeRegionMembershipOps ops) index fields).run (initial, []) with
  | none => trivial
  | some pair =>
      obtain ⟨reply, final, records⟩ := pair
      rw [ran] at checked
      exact checked

abbrev RegionPredicateNative := Models1Group5.RangeDependencies.OrdinalRange64

def nativeRegionAllOps : RegionAllOps (RegionPredicateM Empty Unit) Unit Empty Empty where
  otherType := fun impossible => nomatch impossible
  identity := fun impossible => nomatch impossible
  ismissing := fun impossible => nomatch impossible
  otherAll := fun impossible => nomatch impossible

def nativeRegionEqualityOps : RegionEqualityOps (RegionPredicateM Empty Unit) Empty Unit Empty Empty where
  customEqual := fun left right => match left, right with
    | .inl a, .inl b => do return .bool (← regionConversionLift (Models1Group5.rangeEqual64 a b))
    | .inr impossible, _ => nomatch impossible
    | _, .inr impossible => nomatch impossible
  applyIterateOther := fun _ impossible => nomatch impossible
  allOps := nativeRegionAllOps

def nativeRegionMembershipOps : RegionMembershipOps (RegionPredicateM Empty Unit) Empty Unit Empty Empty where
  customContains := fun _ impossible => nomatch impossible
  applyIterateOther := fun _ impossible => nomatch impossible
  allOps := nativeRegionAllOps

/-- Independent sequence equality on unbounded mathematical coordinates.
The spec-only cardinality counts full-width lazy ranges without computing a
machine Int length; ordering is preserved, including negative steps. -/
def RegionNativeSequenceEqual (left right : RegionPredicateNative) : Prop :=
  Models1Group5.RangeDependencies.rangeCardinality left =
    Models1Group5.RangeDependencies.rangeCardinality right ∧
  ∀ k : Nat, k < Models1Group5.RangeDependencies.rangeCardinality left →
    (Models1Group5.RangeDependencies.rangeFirst left).val +
        (k : Int) * (Models1Group5.RangeDependencies.rangeStep left).val =
      (Models1Group5.RangeDependencies.rangeFirst right).val +
        (k : Int) * (Models1Group5.RangeDependencies.rangeStep right).val

/-- OneTo's documented installed equality specialization observes its stop
exactly, including unchecked negative stops. Every other built-in pair has
ordinary ordered sequence equality. -/
def RegionNativeEqualPromise (left right : RegionPredicateNative) : Prop :=
  match left, right with
  | .oneTo a, .oneTo b => a.stop.val = b.stop.val
  | _, _ => RegionNativeSequenceEqual left right

/-- Native equal-rank equality returns a Bool and agrees pointwise with
ordered range sequences and the OneTo stop specialization. The sole range
premise is the installed constructor invariant; cardinalities may be 2^64,
empty ranges and all signed extrema are included. Source: base/multidimensional.jl:382-383;
base/range.jl:289-303,1151-1167. -/
def RegionEqualityNativeCorrect : Prop :=
  ∀ (left right : List RegionPredicateNative),
    left.length = right.length → (left.length : Int) ≤ IntTy.max .i64 →
    (∀ range ∈ left, Models1Group5.RangeDependencies.RangeConstructible range) →
    (∀ range ∈ right, Models1Group5.RangeDependencies.RangeConstructible range) →
    match (JuliaLean.base.multidimensional.Models2Group3.regionEqual nativeRegionEqualityOps
        (left.map Sum.inl) (right.map Sum.inl)).run () with
    | some (.ok (.bool answer), ()) =>
        answer = true ↔ RegionForall2 RegionNativeEqualPromise left right
    | _ => False

/-- Independent mathematical coordinate membership, without native range
membership, remainder, or min/max models as an oracle. -/
def RegionNativePointMember (coordinate : I64) (range : RegionPredicateNative) : Prop :=
  ∃ k : Nat, k < Models1Group5.RangeDependencies.rangeCardinality range ∧
    coordinate.val = (Models1Group5.RangeDependencies.rangeFirst range).val +
      (k : Int) * (Models1Group5.RangeDependencies.rangeStep range).val

/-- Native membership is coordinatewise mathematical progression membership
on every constructible range, including full-width cardinalities and signed
extrema. No positivity, small-cardinality, or no-overflow premise is added.
This remains an unproved public contract candidate. Source: base/multidimensional.jl:506;
base/range.jl:289-303,1489-1494; doc/src/manual/arrays.md:943-961. -/
def RegionMembershipNativeCorrect : Prop :=
  ∀ (index : CI) (fields : List RegionPredicateNative),
    index.length = fields.length → (index.length : Int) ≤ IntTy.max .i64 →
    (∀ range ∈ fields, Models1Group5.RangeDependencies.RangeConstructible range) →
    match (JuliaLean.base.multidimensional.Models2Group3.regionContains nativeRegionMembershipOps
        index (fields.map Sum.inl)).run () with
    | some (.ok (.bool answer), ()) =>
        answer = true ↔ RegionForall2 RegionNativePointMember index fields
    | _ => False

/-- A selected one-argument all method on an Other singleton returns that
actual value. Native singleton Bool/Missing behavior remains closed. -/
def singletonRegionAllOps {E S O T : Type} : RegionAllOps (RegionPredicateM E S) Unit O T where
  otherType := fun _ => ()
  identity := fun value => pure (.other value)
  ismissing := fun _ => pure (.bool false)
  selectedOne := fun values => match values with
    | [value] => some (pure value)
    | _ => none
  otherAll := fun _ => pure (.bool true)

def probingRegionEqualityOps {E S C O T : Type} (probeLeft probeRight : C)
    (reply : RegionConversionField C → RegionConversionField C → S →
      Option (Except (RegionPredicateException E) (RegionTruth O) × S)) :
    RegionEqualityOps (RegionPredicateM E S) C Unit O T where
  customEqual := fun left right => ExceptT.mk (reply left right)
  selectedMap := fun f _ _ => some do
    let result ← f (.inr probeLeft) (.inr probeRight)
    return .inl [result]
  applyIterateOther := fun _ _ => pure []
  allOps := singletonRegionAllOps

def probingRegionMembershipOps {E S C O T : Type} (probeIndex : I64) (probeRange : C)
    (reply : I64 → C → S → Option (Except (RegionPredicateException E) (RegionTruth O) × S)) :
    RegionMembershipOps (RegionPredicateM E S) C Unit O T where
  customContains := fun index range => ExceptT.mk (reply index range)
  selectedMap := fun f _ _ => some do
    let result ← f probeIndex (.inr probeRange)
    return .inl [result]
  applyIterateOther := fun _ _ => pure []
  allOps := singletonRegionAllOps

/-- The selected map receives the actual == or in function, can invoke it
on arbitrary probe arguments absent from the input, and retains every raw
result/error/state/divergence. Singleton Bool, Missing, and Other results all
survive their correctly dispatched all call without a fabricated assertion.
Source: base/multidimensional.jl:382-383,506; base/tuple.jl:403-419. -/
def RegionBinarySelectedFunctionCorrect : Prop :=
  (∀ (E S C O T : Type) (probeLeft probeRight : C)
    (reply : RegionConversionField C → RegionConversionField C → S →
      Option (Except (RegionPredicateException E) (RegionTruth O) × S))
    (left right : List (RegionConversionField C)) (state : S),
    left.length = right.length → (left.length : Int) ≤ IntTy.max .i64 →
    (regionConversionHasCustom left || regionConversionHasCustom right) = true →
    (JuliaLean.base.multidimensional.Models2Group3.regionEqual
      (probingRegionEqualityOps (T := T) probeLeft probeRight reply) left right).run state =
      reply (.inr probeLeft) (.inr probeRight) state) ∧
  (∀ (E S C O T : Type) (probeIndex : I64) (probeRange : C)
    (reply : I64 → C → S → Option (Except (RegionPredicateException E) (RegionTruth O) × S))
    (index : CI) (fields : List (RegionConversionField C)) (state : S),
    index.length = fields.length → (index.length : Int) ≤ IntTy.max .i64 →
    regionConversionHasCustom fields = true →
    (JuliaLean.base.multidimensional.Models2Group3.regionContains
      (probingRegionMembershipOps (T := T) probeIndex probeRange reply) index fields).run state =
      reply probeIndex probeRange state)

def probingRegionAllOps {E S O : Type} (probe : O)
    (reply : O → S → Option (Except (RegionPredicateException E) (RegionTruth O) × S)) :
    RegionAllOps (RegionPredicateM E S) Unit O Empty where
  otherType := fun _ => ()
  identity := fun value => ExceptT.mk (reply value)
  ismissing := fun _ => pure (.bool false)
  selectedTwo := fun f _ => some (f (.other probe))
  otherAll := fun impossible => nomatch impossible

/-- Selected all receives the actual identity function, including its custom
argument dispatch; arbitrary values and effects propagate directly. Source:
base/anyall.jl:80,238-243; base/operators.jl:605. -/
def RegionAllSelectedFunctionCorrect : Prop :=
  ∀ (E S O : Type) (probe : O)
    (reply : O → S → Option (Except (RegionPredicateException E) (RegionTruth O) × S))
    (fields : List (RegionTruth O)) (state : S),
    (fields.length : Int) ≤ IntTy.max .i64 → regionTruthHasOther fields = true →
    (regionAllResult (probingRegionAllOps probe reply) (.inl fields)).run state = reply probe state

theorem RegionAllSelectedFunctionCorrect_proven : RegionAllSelectedFunctionCorrect := by
  intro E S O probe reply fields state _ hother
  simp only [regionAllResult, probingRegionAllOps, regionAllTupleTwo, regionTruthIdentity, hother, ↓reduceIte]
  rfl

private theorem le_int1_int1 : JuliaLean.base.int.le (int 1) (int 1) = true := by
  rw [JuliaLean.Proofs.base.int.le_eq, int_one]
  decide

private theorem add_int1_int1 : JuliaLean.base.int.add (int 1) (int 1) = int 2 := by
  apply Subtype.ext
  rw [JuliaLean.base.int.add, JuliaLean.Proofs.base.int.add_int_val, int_one]
  rfl

private theorem le_int2_int1 : JuliaLean.base.int.le (int 2) (int 1) = false := by
  rw [JuliaLean.Proofs.base.int.le_eq, int_two, int_one]
  decide

private theorem regionAllResult_singleton {E S O T : Type}
    (val : RegionTruth O) (s : S) :
    ((regionAllResult
      (singletonRegionAllOps (E := E) (S := S) (O := O) (T := T))
      (.inl [val])).run).run s = some (Except.ok val, s) := by
  cases val with
  | bool b => cases b <;> rfl
  | other o => rfl
  | missing =>
      unfold regionAllResult regionAllTupleTwo
      simp only [regionTruthHasOther, singletonRegionAllOps, List.any_cons, List.any_nil, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, regionAllIsNTuple, List.all_nil, Bool.true_or,
        regionAllTupleLoop, List.mapM_cons, Option.bind_eq_bind, Option.bind_none]
      rw [regionAllTupleLoop.loop]
      simp only [List.length_singleton, Int.natCast_one,
        le_int1_int1, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        add_int1_int1, regionTruthIdentity, JuliaLean.base.operators.identity,
        regionTruthIsMissing, JuliaLean.base.essentials.ismissing,
        JuliaLean.base.multidimensional.Models1Group6.maskRequireBool,
        Bind.bind, ExceptT.bind, ExceptT.mk, Pure.pure, ExceptT.pure]
      rw [regionAllTupleLoop.loop]
      simp only [List.length_singleton, Int.natCast_one,
        le_int2_int1, Bool.and_false, Bool.not_false, ↓reduceIte]
      rfl

theorem regionBinarySelectedFunctionCorrect_proven :
    RegionBinarySelectedFunctionCorrect := by
  refine ⟨?_, ?_⟩
  · intro E S C O T probeLeft probeRight reply left right state hlen _ hcustom
    have hne : (left.isEmpty && right.isEmpty) = false := by
      cases left with
      | nil =>
          cases right with
          | nil => cases hcustom
          | cons _ _ => cases hlen
      | cons _ _ => rfl
    unfold JuliaLean.base.multidimensional.Models2Group3.regionEqual
      probingRegionEqualityOps
    rw [JuliaLean.base.multidimensional.Models2Group3.binaryTupleMapDispatch.eq_def]
    simp only [hne, hcustom, Bool.false_eq_true, ↓reduceIte,
      JuliaLean.base.multidimensional.Models2Group3.regionEqualField,
      ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
      StateT.bind, Option.bind, Pure.pure, ExceptT.pure]
    cases reply (.inr probeLeft) (.inr probeRight) state with
    | none => rfl
    | some p =>
        rcases p with ⟨res, s'⟩
        cases res with
        | error _ => rfl
        | ok val => exact regionAllResult_singleton val s'
  · intro E S C O T probeIndex probeRange reply index fields state hlen _ hcustom
    have hne : (index.isEmpty && fields.isEmpty) = false := by
      cases fields with
      | nil => cases hcustom
      | cons _ _ =>
          cases index with
          | nil => cases hlen
          | cons _ _ => rfl
    unfold JuliaLean.base.multidimensional.Models2Group3.regionContains
      probingRegionMembershipOps
    rw [JuliaLean.base.multidimensional.Models2Group3.binaryTupleMapDispatch.eq_def]
    simp only [hne, hcustom, Bool.false_eq_true, ↓reduceIte,
      JuliaLean.base.multidimensional.Models2Group3.regionContainsField,
      ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
      StateT.bind, Option.bind, Pure.pure, ExceptT.pure]
    cases reply probeIndex probeRange state with
    | none => rfl
    | some p =>
        rcases p with ⟨res, s'⟩
        cases res with
        | error _ => rfl
        | ok val => exact regionAllResult_singleton val s'

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean.Registry

def entriesModels2Group3RegionPredicates : List Entry := [
  { id := "multidimensional-region-equality-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["Base.:(==)(a::CartesianIndices{N}, b::CartesianIndices{N}) where N"],
    statement := "Equal-rank region equality keeps original comparison operands, completes eager tuple mapping before all even after false/Missing replies, preserves selected suffix and non-Tuple map results, and retains arbitrary final values, exceptions, state changes and divergence.",
    source := "base/multidimensional.jl:382-383; base/tuple.jl:403-419; base/anyall.jl:80,203-257",
    status := .todo, prop := ``Models2Group3.RegionEqualityObservations, thm := none,
    notes := "No callee correctness laws. Native range equality uses installed subtype-sensitive rangeEqual64; shared binaryTupleMapDispatch and all helper branches are real algorithms." },
  { id := "multidimensional-region-membership-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["in(i::CartesianIndex{N}, r::CartesianIndices{N}) where {N}"],
    statement := "Same-rank membership preserves every original Int coordinate/custom range operand, evaluates all mapped membership calls before all, and preserves arbitrary selected results, errors, mutable state and divergence without forcing the final result to Bool.",
    source := "base/multidimensional.jl:506; base/tuple.jl:403-419; base/anyall.jl:80,203-257",
    status := .todo, prop := ``Models2Group3.RegionMembershipObservations, thm := none },
  { id := "multidimensional-region-equality-native", juliaFile := "base/multidimensional.jl",
    juliaFns := ["Base.:(==)(a::CartesianIndices{N}, b::CartesianIndices{N}) where N"],
    statement := "Native equal-rank region equality is pointwise ordered mathematical range-sequence equality, with OneTo's exact stored-stop specialization retained, across all constructible ranges, empty ranks and full-width cardinalities.",
    source := "base/multidimensional.jl:382-383; base/range.jl:289-303,1151-1167",
    status := .todo, prop := ``Models2Group3.RegionEqualityNativeCorrect, thm := none },
  { id := "multidimensional-region-membership-native", juliaFile := "base/multidimensional.jl",
    juliaFns := ["in(i::CartesianIndex{N}, r::CartesianIndices{N}) where {N}"],
    statement := "Native region membership returns a Bool exactly when every coordinate belongs to its mathematical ordinal progression, including empty and full-width ranges and all signed extrema, with no no-overflow premise.",
    source := "base/multidimensional.jl:506; base/range.jl:289-303,1489-1494; doc/src/manual/arrays.md:943-961",
    status := .todo, prop := ``Models2Group3.RegionMembershipNativeCorrect, thm := none,
    notes := "Public contract candidate. Uses installed rangeMembership; mathematical cardinality is specification-only and does not replace machine arithmetic in the model." },
  { id := "multidimensional-region-all-observations", juliaFile := "base/anyall.jl", juliaFns := ["all", "_all", "_all_tuple"],
    statement := "The needed all closure preserves identity/ismissing call arguments and order, actual recursive tuple suffixes, first errors and state, arbitrary selected all results, and the known Bool/Missing truth table without invoking custom operations on fixed native values.",
    source := "base/anyall.jl:80,203-257; base/essentials.jl:1542; base/tuple.jl:69-74",
    status := .todo, prop := ``Models2Group3.RegionAllObservations, thm := none,
    notes := "Necessary helper coverage for source382 and506: regionTruthIdentity/IsMissing/HasOther, regionAllDone/IsNTuple/BoolTuple/TupleLoop/TupleRecursive/TupleTwo/Result. Known Bool, Missing and Boolean-context validation use installed models." },
  { id := "multidimensional-region-all-default-truth", juliaFile := "base/anyall.jl", juliaFns := ["all", "_all", "_all_tuple"],
    statement := "With concrete default identity/ismissing dispatch, the first reached false returns false, the first reached non-Bool raises TypeError, Missing survives only without either decisive event, and state is unchanged for every machine-sized tuple.",
    source := "base/anyall.jl:203-257; base/essentials.jl:1542",
    status := .todo, prop := ``Models2Group3.RegionAllDefaultTruthCorrect, thm := none },
  { id := "multidimensional-region-binary-selected-function", juliaFile := "base/multidimensional.jl", juliaFns := ["Base.:(==)", "in"],
    statement := "Selected binary maps in region equality and membership receive the actual comparison/membership function and may invoke it on arbitrary probe arguments absent from the original tuple, preserving all raw results and effects through the correctly dispatched singleton all.",
    source := "base/multidimensional.jl:382-383,506; base/tuple.jl:403-419",
    status := .proven, prop := ``Models2Group3.RegionBinarySelectedFunctionCorrect, thm := some ``Models2Group3.regionBinarySelectedFunctionCorrect_proven },
  { id := "multidimensional-region-all-selected-function", juliaFile := "base/anyall.jl", juliaFns := ["all"],
    statement := "Selected all methods receive the actual identity function and its custom dispatch; every probe value, thrown exception, state change and divergence is preserved without a result Bool assertion.",
    source := "base/anyall.jl:80,238-243; base/operators.jl:605",
    status := .proven, prop := ``Models2Group3.RegionAllSelectedFunctionCorrect, thm := some ``Models2Group3.RegionAllSelectedFunctionCorrect_proven }
]

end JuliaLean.Proofs.base.multidimensional

/- Append after Constructor, RegionConstruct, and Navigation statements. -/
namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.base.multidimensional.Models2Group3

local instance utilityObservationError {Extra S : Type} :
    MonadExceptOf Error (ConstructorObservationM Extra S) := constructorObservationError

inductive ZeroRegionEvent (Extra A Axes Selector Value : Type) where
  | tail (array : A) (axes : Axes) (selectors : List Selector)
      (result : Except (Sum Error Extra) Value)
  | apply (iterate : Value) (arguments : List Value)
      (result : Except (Sum Error Extra) Value)

def observeZeroRegionOps {Extra S A Axes Selector Value : Type}
    (ops : ZeroRegionIndicesOps (ConstructorObservationM Extra S) A Axes Selector Value) :
    ZeroRegionIndicesOps
      (ConstructorObservationM Extra
        (S × List (S × S × ZeroRegionEvent Extra A Axes Selector Value)))
      A Axes Selector Value where
  toIndices := fun array axes selectors =>
    observeConstructorAction (ops.toIndices array axes selectors) (.tail array axes selectors)
  applyIterate := fun iterate arguments =>
    observeConstructorAction (ops.applyIterate iterate arguments) (.apply iterate arguments)
  baseIterate := ops.baseIterate
  coreTuple := ops.coreTuple
  singletonZeroRegion := ops.singletonZeroRegion

/-- The rank-zero selector consumes no axes and remains one selector. Its
singleton tuple precedes the actual tail return in the fixed Core tuple
application. Tail failure prevents the splat; both state transitions and the
final returned/thrown value remain exact.
Source: base/multidimensional.jl:502-503. -/
def ZeroRegionIndicesObservations : Prop :=
  ∀ (Extra S A Axes Selector Value : Type)
    (ops : ZeroRegionIndicesOps (ConstructorObservationM Extra S) A Axes Selector Value)
    (array : A) (axes : Axes) (tail : List Selector) (state : S),
    (tail.length + 1 : Nat) ≤ (IntTy.max .i64).toNat →
    match (toIndicesZeroRegionGeneric (observeZeroRegionOps ops) array axes tail).run (state, []) with
    | none => True
    | some (result, (final, records)) =>
        (∃ remaining middle,
          records = [(state, middle, .tail array axes tail (.ok remaining)),
            (middle, final, .apply ops.baseIterate
              [ops.coreTuple, ops.singletonZeroRegion, remaining] result)]) ∨
        (∃ error,
          result = .error error ∧
          records = [(state, final, .tail array axes tail (.error error))])

inductive OuterRegionEvent (Extra R Native Other : Type) where
  | ordinal (event : RegionEvent Extra R Native Other)
  | selected (ranges : List R)
      (result : Except (Sum Error Extra) (Sum (List Native) Other))

abbrev OuterRegionRecord (Extra S R Native Other : Type) :=
  S × S × OuterRegionEvent Extra R Native Other

/-- Embed actual ordinal-constructor records, without assuming its property.
The original returned value, thrown value, and state are preserved. -/
def liftOrdinalOuterObservation {Extra S R Native Other A : Type}
    (action : ConstructorObservationM Extra (S × List (RegionRecord Extra S R Native Other)) A) :
    ConstructorObservationM Extra (S × List (OuterRegionRecord Extra S R Native Other)) A :=
  ExceptT.mk fun (state, events) =>
    match action.run (state, []) with
    | none => none
    | some (result, (final, records)) =>
        some (result, (final, events ++ records.map fun record =>
          (record.1, record.2.1, OuterRegionEvent.ordinal record.2.2)))

def observeRegionOuterOps {Extra S R Native Other : Type}
    (ops : RegionOuterOps (ConstructorObservationM Extra S) R Native Other) :
    RegionOuterOps
      (ConstructorObservationM Extra (S × List (OuterRegionRecord Extra S R Native Other)))
      R Native Other where
  ordinal :=
    let observed := observeOrdinalRegionOps ops.ordinal
    { convertRange := fun range => liftOrdinalOuterObservation (observed.convertRange range)
      selectedMap := fun _ ranges =>
        (observed.selectedMap observed.convertRange ranges).map liftOrdinalOuterObservation
      applyIterateOther := fun head tail =>
        liftOrdinalOuterObservation (observed.applyIterateOther head tail)
      selectedConstructor := fun rank fields =>
        (observed.selectedConstructor rank fields).map liftOrdinalOuterObservation }
  selectedConstructor := fun ranges => (ops.selectedConstructor ranges).map fun action =>
    observeConstructorAction action (.selected ranges)

/-- Every constructor argument belongs to the original suffix. The default
branch satisfies the independent ordinal-construction trace and delayed-bound
invariant on that suffix; a selected constructor is one atomic suffix call.
No head operation is introduced. Source: base/multidimensional.jl:511-513. -/
def SimdOuterObservations : Prop :=
  ∀ (Extra S R Native Other : Type)
    (ops : RegionOuterOps (ConstructorObservationM Extra S) R Native Other)
    (head : R) (tail : List R) (state : S), TupleArity (head :: tail) →
    match (simdOuterGeneric (observeRegionOuterOps ops) head tail).run (state, []) with
    | none => True
    | some (result, (final, records)) =>
        (∃ ordinalRecords : List (RegionRecord Extra S R Native Other),
          records = ordinalRecords.map (fun record =>
            (record.1, record.2.1, OuterRegionEvent.ordinal record.2.2)) ∧
          RegionObservation tail state (some (result, (final, ordinalRecords)))) ∨
        (tail ≠ [] ∧ records = [(state, final, .selected tail result)])

structure InnerLengthEvent (Extra R Value : Type) where
  range : R
  result : Except (Sum Error Extra) Value

def observeRegionInnerOps {Extra S R Value : Type}
    (ops : RegionInnerLengthOps (ConstructorObservationM Extra S) R Value) :
    RegionInnerLengthOps
      (ConstructorObservationM Extra (S × List (S × S × InnerLengthEvent Extra R Value)))
      R Value where
  length := fun range =>
    observeConstructorAction (ops.length range) (fun result => ⟨range, result⟩)

/-- Only the original first stored range is observed, once. Remaining ranges
and the outer index cannot affect the chosen length argument; arbitrary
returns, errors and mutation survive. Source: base/multidimensional.jl:516. -/
def SimdInnerLengthObservations : Prop :=
  ∀ (Extra S R Value : Type)
    (ops : RegionInnerLengthOps (ConstructorObservationM Extra S) R Value)
    (head : R) (tail : List R) (outer : CI) (state : S),
    TupleArity (head :: tail) → TupleArity outer →
    match (simdInnerLengthGeneric (observeRegionInnerOps ops) head tail outer).run (state, []) with
    | none => True
    | some (result, (final, records)) => records = [(state, final, ⟨head, result⟩)]

theorem SimdInnerLengthObservations_proven : SimdInnerLengthObservations := by
  intro Extra S R Value ops head tail outer state _ _
  unfold simdInnerLengthGeneric observeRegionInnerOps
  rw [getindexInt_one]
  change match (observeConstructorAction (ops.length head)
      (fun result => InnerLengthEvent.mk head result)).run (state, []) with
    | none => True
    | some (result, (final, records)) =>
        records = [(state, final, InnerLengthEvent.mk head result)]
  unfold observeConstructorAction
  simp only [ExceptT.run_mk, List.nil_append]
  cases (ops.length head).run state with
  | none => trivial
  | some _ => rfl

inductive SimdIndexEvent (Extra R First Subscript Value Output : Type) where
  | firstindex (range : R) (result : Except (Sum Error Extra) First)
  | add (inner : I64) (first : First) (result : Except (Sum Error Extra) Subscript)
  | getindex (checkBounds : Bool) (range : R) (index : Subscript)
      (result : Except (Sum Error Extra) Value)
  | construct (coordinate : Value) (outer : CI) (result : Except (Sum Error Extra) Output)

def simdIndexPhase {Extra R First Subscript Value Output : Type} :
    SimdIndexEvent Extra R First Subscript Value Output → Nat
  | .firstindex _ _ => 0
  | .add _ _ _ => 1
  | .getindex _ _ _ _ => 2
  | .construct _ _ _ => 3

def simdIndexError {Extra R First Subscript Value Output : Type} :
    SimdIndexEvent Extra R First Subscript Value Output → Option (Sum Error Extra)
  | .firstindex _ (.error error) => some error
  | .add _ _ (.error error) => some error
  | .getindex _ _ _ (.error error) => some error
  | .construct _ _ (.error error) => some error
  | _ => none

def observeRegionSimdOps {Extra S R First Subscript Value Output : Type}
    (ops : RegionSimdIndexOps (ConstructorObservationM Extra S) R First Subscript Value Output) :
    RegionSimdIndexOps
      (ConstructorObservationM Extra
        (S × List (S × S × SimdIndexEvent Extra R First Subscript Value Output)))
      R First Subscript Value Output where
  firstindex := fun range => observeConstructorAction (ops.firstindex range) (.firstindex range)
  add := fun inner first => observeConstructorAction (ops.add inner first) (.add inner first)
  getindex := fun check range index =>
    observeConstructorAction (ops.getindex check range index) (.getindex check range index)
  construct := fun value outer =>
    observeConstructorAction (ops.construct value outer) (.construct value outer)

def SimdIndexArguments {Extra R First Subscript Value Output : Type}
    (checkBounds : Bool) (head : R) (outer : CI) (inner : I64)
    (events : List (SimdIndexEvent Extra R First Subscript Value Output)) : Prop :=
  ∀ event ∈ events, match event with
    | .firstindex actual _ => actual = head
    | .add actual first _ =>
        actual = inner ∧ .firstindex head (.ok first) ∈ events
    | .getindex actualCheck actualRange index _ =>
        actualCheck = checkBounds ∧ actualRange = head ∧
        ∃ first, .add inner first (.ok index) ∈ events
    | .construct value actualOuter _ =>
        actualOuter = outer ∧
        ∃ index, .getindex checkBounds head index (.ok value) ∈ events

/-- Complete source-order prefix, actual dataflow and state continuity.
Bounds context reaches indexing unchanged; success returns the constructor
result and errors stop later calls. Source: base/multidimensional.jl:519-520. -/
def SimdIndexObservation {Extra S R First Subscript Value Output : Type}
    (checkBounds : Bool) (head : R) (outer : CI) (inner : I64) (initial : S)
    (outcome : Option (Except (Sum Error Extra) Output ×
      (S × List (S × S × SimdIndexEvent Extra R First Subscript Value Output)))) : Prop :=
  match outcome with
  | none => True
  | some (result, (final, records)) =>
      let events := records.map (fun record => record.2.2)
      let phases := events.map simdIndexPhase
      ConstructorStateThread initial final records ∧
      SimdIndexArguments checkBounds head outer inner events ∧
      (∃ remaining, phases ++ remaining = [0, 1, 2, 3]) ∧
      (∀ (k : Nat) (event : SimdIndexEvent Extra R First Subscript Value Output),
        events[k]? = some event → ∀ error, simdIndexError event = some error →
          k + 1 = events.length ∧ result = .error error) ∧
      match result with
      | .ok value =>
          phases = [0, 1, 2, 3] ∧
          ∃ coordinate, events.getLast? = some (.construct coordinate outer (.ok value))
      | .error error =>
          ∃ event, events.getLast? = some event ∧ simdIndexError event = some error

def SimdIndexObservations : Prop :=
  ∀ (Extra S R First Subscript Value Output : Type)
    (ops : RegionSimdIndexOps (ConstructorObservationM Extra S) R First Subscript Value Output)
    (checkBounds : Bool) (head : R) (tail : List R) (outer : CI) (inner : I64) (state : S),
    TupleArity (head :: tail) → TupleArity outer →
    SimdIndexObservation checkBounds head outer inner state
      ((simdIndexGeneric (observeRegionSimdOps ops) checkBounds head tail outer inner).run (state, []))

inductive GenericSplitEvent (Extra T Front Rest : Type) where
  | first (value : T) (reference : List Bool) (result : Except (Sum Error Extra) Front)
  | rest (value : T) (reference : List Bool) (result : Except (Sum Error Extra) Rest)

def observeGenericSplitOps {Extra S T Front Rest : Type}
    (ops : GenericSplitOps (ConstructorObservationM Extra S) T Front Rest) :
    GenericSplitOps
      (ConstructorObservationM Extra (S × List (S × S × GenericSplitEvent Extra T Front Rest)))
      T Front Rest where
  splitFirst := fun value reference =>
    observeConstructorAction (ops.splitFirst value reference) (.first value reference)
  splitRest := fun value reference =>
    observeConstructorAction (ops.splitRest value reference) (.rest value reference)

def SplitReferenceShape (rank : I64) (reference : List Bool) : Prop :=
  (reference.length : Int) = rank.val ∧ ∀ value ∈ reference, value = true

/-- Val type/length errors precede both helper calls. Otherwise the same
all-true reference and original object reach first then rest, retaining
independent return types and mutation. Source: base/multidimensional.jl:523-526;
base/ntuple.jl:65-72. -/
def GenericSplitObservation {Extra S T Front Rest : Type}
    (value : T) (rank : SplitRank) (initial : S)
    (outcome : Option (Except (Sum Error Extra) (Front × Rest) ×
      (S × List (S × S × GenericSplitEvent Extra T Front Rest)))) : Prop :=
  match outcome with
  | none => True
  | some (result, (final, records)) =>
      match rank with
      | .other => result = .error (.inl .typeError) ∧ final = initial ∧ records = []
      | .machine count =>
          if count.val < 0 then
            (∃ message, result = .error (.inl (.argumentError message))) ∧
              final = initial ∧ records = []
          else
            ∃ reference : List Bool, SplitReferenceShape count reference ∧
            match result with
            | .ok (front, rest) =>
                ∃ middle,
                  records = [(initial, middle, .first value reference (.ok front)),
                    (middle, final, .rest value reference (.ok rest))]
            | .error error =>
                records = [(initial, final, .first value reference (.error error))] ∨
                ∃ front middle,
                  records = [(initial, middle, .first value reference (.ok front)),
                    (middle, final, .rest value reference (.error error))]

def GenericSplitObservations : Prop :=
  ∀ (Extra S T Front Rest : Type)
    (ops : GenericSplitOps (ConstructorObservationM Extra S) T Front Rest)
    (value : T) (rank : SplitRank) (state : S),
    GenericSplitObservation value rank state
      ((splitGeneric (observeGenericSplitOps ops) value rank).run (state, []))

theorem genericSplitObservations_proven :
    Models2Group3.GenericSplitObservations := by
  intro Extra S T Front Rest ops value rank state
  unfold Models2Group3.splitGeneric Models2Group3.observeGenericSplitOps
    Models2Group3.GenericSplitObservation
  cases rank with
  | other =>
      simp only [Models1Group5.referenceTuple, Models2Group3.liftResult]
      exact ⟨rfl, rfl, rfl⟩
  | machine count =>
      by_cases hneg : count.val < 0
      · simp only [Models1Group5.referenceTuple, hneg, ↓reduceIte, Models2Group3.liftResult]
        exact ⟨⟨_, rfl⟩, rfl, rfl⟩
      · simp only [Models1Group5.referenceTuple, hneg, ↓reduceIte, Models2Group3.liftResult]
        let ref := List.replicate count.val.toNat true
        have href : Models2Group3.SplitReferenceShape count ref := by
          refine ⟨?_, fun v hv => (List.mem_replicate.mp hv).2⟩
          simp only [ref, List.length_replicate]
          omega
        change match (Bind.bind (Models2Group3.observeConstructorAction (ops.splitFirst value ref)
            (Models2Group3.GenericSplitEvent.first value ref))
            (fun front => Bind.bind (Models2Group3.observeConstructorAction (ops.splitRest value ref)
              (Models2Group3.GenericSplitEvent.rest value ref))
              (fun rest => pure (front, rest)))).run (state, []) with
          | none => True
          | some (result, (final, records)) => _
        rw [observeConstructorAction_bind_run]
        cases (ops.splitFirst value ref).run state with
        | none => trivial
        | some p1 =>
            rcases p1 with ⟨r1, s1⟩
            cases r1 with
            | error e =>
                exact ⟨ref, href, Or.inl rfl⟩
            | ok front =>
                dsimp only
                rw [observeConstructorAction_bind_run]
                cases (ops.splitRest value ref).run s1 with
                | none => trivial
                | some p2 =>
                    rcases p2 with ⟨r2, s2⟩
                    cases r2 with
                    | error e =>
                        exact ⟨ref, href, Or.inr ⟨front, s1, rfl⟩⟩
                    | ok rest =>
                        exact ⟨ref, href, s1, rfl⟩

/-- Retain both the constructor/tuple error channel and the installed range
error channel in concrete instances, without collapsing either class. -/
abbrev UtilityNativeM := ExceptT Error RangeResult

def utilityLiftRange {A : Type} (action : RangeResult A) : UtilityNativeM A :=
  ExceptT.mk (action.map Except.ok)

/-- The actual OrdinalRangeInt constructor on these three native tags uses
the installed same-type AbstractUnitRange/StepRange identities. -/
def utilityNativeOrdinalConstructor : OrdinalRange64 → RangeResult OrdinalRange64
  | .oneTo value => .ok (.oneTo
      (JuliaLean.base.range.AbstractUnitRange_T_AbstractUnitRange_T value))
  | .unit value => .ok (.unit
      (JuliaLean.base.range.AbstractUnitRange_T_AbstractUnitRange_T value))
  | .stepped value => .ok (.stepped (JuliaLean.base.range.StepRange_TS_StepRange_TS value))

local instance : JuliaLean.base.range.JIsa OrdinalRange64 OrdinalRange64 := ⟨some⟩
local instance : JuliaLean.base.range.JCtor OrdinalRange64 OrdinalRange64 :=
  ⟨utilityNativeOrdinalConstructor⟩

/-- Installed AbstractRange conversion has an actual isa identity branch;
no caller-supplied conversion law or invented unreachable result is used. -/
def nativeUtilityOuterOps : RegionOuterOps UtilityNativeM OrdinalRange64 OrdinalRange64 Empty where
  ordinal := {
    convertRange := fun range => do
      return .inl (← utilityLiftRange
        (JuliaLean.base.range.convert_Type_AbstractRange OrdinalRange64 range))
    selectedMap := fun _ _ => none
    applyIterateOther := fun _ impossible => nomatch impossible
    selectedConstructor := fun _ _ => none }
  selectedConstructor := fun _ => none

/-- Removing the leading dimension preserves every remaining native range's
position, concrete type tag, stored endpoints and stride. Rank one yields the
empty region. All native tags and stored values are admitted.
Source: base/multidimensional.jl:511-513; base/range.jl:287-288. -/
def NativeSimdOuterCorrect : Prop :=
  ∀ (head : OrdinalRange64) (tail : Region64), TupleArity (head :: tail) →
    match (simdOuterGeneric nativeUtilityOuterOps head tail).run with
    | .ok (.ok (.inl output)) =>
        output.length = tail.length ∧
        ∀ (k : Nat) (range : OrdinalRange64), tail[k]? = some range → output[k]? = some range
    | _ => False

def nativeUtilityInnerOps : RegionInnerLengthOps UtilityNativeM OrdinalRange64 I64 where
  length := fun range => utilityLiftRange (rangeLength range)

/-- The inner count is precisely the first dimension's signed machine count,
independent of all outer coordinates and later range fields. Full-width lazy
ranges and negative unchecked OneTo stops are retained.
Source: base/multidimensional.jl:516; base/range.jl:794-830. -/
def NativeSimdInnerLengthCorrect : Prop :=
  ∀ (head : OrdinalRange64) (tail : Region64) (outer : CI),
    TupleArity (head :: tail) → TupleArity outer → RangeConstructible head →
    match (simdInnerLengthGeneric nativeUtilityInnerOps head tail outer).run with
    | .ok (.ok count) => SizeMachineAxisCount head count
    | _ => False

theorem nativeSimdInnerLengthCorrect_proven :
    Models2Group3.NativeSimdInnerLengthCorrect := by
  intro head tail outer _ _ hconst
  unfold Models2Group3.simdInnerLengthGeneric Models2Group3.nativeUtilityInnerOps
  rw [getindexInt_one]
  obtain ⟨count, hlen, hc⟩ := Models1Group5.Topic9.scalar7_range_count head hconst
  change match (Models2Group3.utilityLiftRange (Models1Group5.RangeDependencies.rangeLength head)).run with
    | .ok (.ok count) => Models2Group3.SizeMachineAxisCount head count
    | _ => False
  rw [hlen]
  exact hc

def nativeUtilityIndexOps :
    RegionSimdIndexOps UtilityNativeM OrdinalRange64 I64 I64 I64 CI where
  firstindex := fun range => utilityLiftRange (regionRangeFirstindex range)
  add := fun inner first => pure (JuliaLean.base.int.add inner first)
  getindex := fun check range index =>
    utilityLiftRange (if check then rangeGetindex range index else regionRangeInboundsGet range index)
  construct := fun coordinate outer =>
    liftResult (constructMixed [.scalar (.integer .i64 coordinate), .cartesian outer])

def utilitySignedResidue (value : Int) : Int :=
  (value + (2 : Int) ^ 63) % ((2 : Int) ^ 64) - (2 : Int) ^ 63

/-- Independent native indexing admission. UnitRange tests the wrapped
candidate against stored endpoints, whereas StepRange uses the widened
candidate. The I1+1 subscript itself remains a signed machine integer. -/
def UtilityNativeIndexAdmitted (range : OrdinalRange64) (inner : I64) : Prop :=
  let position := utilitySignedResidue (inner.val + 1)
  match range with
  | .oneTo value => 0 < position ∧ position ≤ value.stop.val
  | .unit value =>
      let candidate := utilitySignedResidue (value.start.val + inner.val)
      0 < position ∧ value.start.val ≤ candidate ∧ candidate ≤ value.stop.val
  | .stepped value =>
      let candidate := value.start.val + inner.val * value.step.val
      0 < position ∧
      (if 0 < value.step.val then candidate ≤ value.stop.val else value.stop.val ≤ candidate)

def NativeSimdIndexValue (range : OrdinalRange64) (outer : CI) (inner : I64)
    (result : RangeResult (Except Error CI)) : Prop :=
  ∃ coordinate : I64, result = .ok (.ok (coordinate :: outer)) ∧
    (coordinate.val - (rangeFirst range).val - inner.val * (rangeStep range).val) %
      ((2 : Int) ^ 64) = 0

/-- Native SIMD indexing preserves all outer coordinates and uses modular
first+I1*step for the new leading coordinate. Checked failures are exactly
the native range's actual admission failure; unchecked indexing preserves
the installed arithmetic without inventing a bounds test. The concrete
constructor reuses the installed native mixed CartesianIndex closure.
Source: base/multidimensional.jl:519-520; base/range.jl:952-985. -/
def NativeSimdIndexCorrect : Prop :=
  ∀ (checkBounds : Bool) (head : OrdinalRange64) (tail : Region64)
    (outer : CI) (inner : I64),
    TupleArity (head :: tail) → TupleArity outer → RangeConstructible head →
    let result := (simdIndexGeneric nativeUtilityIndexOps checkBounds head tail outer inner).run
    match checkBounds with
    | false => NativeSimdIndexValue head outer inner result
    | true =>
        (UtilityNativeIndexAdmitted head inner → NativeSimdIndexValue head outer inner result) ∧
        (¬UtilityNativeIndexAdmitted head inner → result = .error (.jl .boundsError))

open JuliaLean.Reasonable

private def simdReasonableCI (xs : CI) : Prop :=
  ReasonableInt (xs.length : Int) ∧ ∀ x ∈ xs, ReasonableJInt x

private def simdReasonableRange : OrdinalRange64 → Prop
  | .oneTo range => ReasonableJInt range.stop
  | .unit range => ReasonableJInt range.start ∧ ReasonableJInt range.stop
  | .stepped range =>
      ReasonableJInt range.start ∧ ReasonableJInt range.step ∧ ReasonableJInt range.stop

private def simdReasonableRegion (ranges : Region64) : Prop :=
  ReasonableInt (ranges.length : Int) ∧ ∀ range ∈ ranges, simdReasonableRange range

def NativeSimdIndexCorrectReasonable : Prop :=
  ∀ (checkBounds : Bool) (head : OrdinalRange64) (tail : Region64)
    (outer : CI) (inner : I64),
    simdReasonableRegion (head :: tail) → simdReasonableCI outer → ReasonableJInt inner →
    TupleArity (head :: tail) → TupleArity outer → RangeConstructible head →
    let result := (simdIndexGeneric nativeUtilityIndexOps checkBounds head tail outer inner).run
    match checkBounds with
    | false => NativeSimdIndexValue head outer inner result
    | true =>
        (UtilityNativeIndexAdmitted head inner → NativeSimdIndexValue head outer inner result) ∧
        (¬UtilityNativeIndexAdmitted head inner → result = .error (.jl .boundsError))

theorem NativeSimdIndexCorrectReasonable_weaken :
    NativeSimdIndexCorrect → NativeSimdIndexCorrectReasonable := by
  intro full check head tail outer inner _ _ _ arity outerArity valid
  apply full check head tail outer inner arity outerArity valid

private def simdWrappedOneTo : OrdinalRange64 :=
  .oneTo ⟨int (-9223372036854775808)⟩

private theorem simdWrappedOneTo_check :
    JuliaLean.base.abstractarray.checkindexOneTo
      (int (-9223372036854775808)) (int 1) = true := by
  rw [Models1Group5.Topic9.scalar7_checkindex]
  change decide ((1 - 1 : Int) % 18446744073709551616 <
    (-9223372036854775808 : Int) % 18446744073709551616) = true
  apply decide_eq_true
  omega

private theorem simdWrappedOneTo_get :
    rangeGetindex simdWrappedOneTo (int 1) = .ok (int 1) := by
  unfold rangeGetindex simdWrappedOneTo JuliaLean.base.range._getindex_AbstractRange
  change (do
    rangeCheckbounds (.oneTo ⟨int (-9223372036854775808)⟩) (int 1)
    rangeUnsafeGetindex (.oneTo ⟨int (-9223372036854775808)⟩) (int 1)) = .ok (int 1)
  simp only [rangeCheckbounds, rangeCheckboundsBool, simdWrappedOneTo_check,
    Bind.bind, Except.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Pure.pure, Except.pure] <;> rfl

private theorem simdWrappedOneTo_rejected :
    ¬ UtilityNativeIndexAdmitted simdWrappedOneTo (int 0) := by
  have residue : utilitySignedResidue 1 = 1 := by
    unfold utilitySignedResidue
    rw [Int.emod_eq_of_lt (by decide) (by decide)]
    omega
  simp only [UtilityNativeIndexAdmitted, simdWrappedOneTo, Int.zero_add, residue]
  change ¬ (0 < (1 : Int) ∧ (1 : Int) ≤ -9223372036854775808)
  omega

private theorem simdWrappedOneTo_result :
    (simdIndexGeneric nativeUtilityIndexOps true simdWrappedOneTo [] [] (int 0)).run =
      .ok (.ok [int 1]) := by
  have first : regionRangeFirstindex simdWrappedOneTo = .ok (int 1) :=
    Models1Group5.Topic9.scalar7_firstindex_eq simdWrappedOneTo
      (int (-9223372036854775808)) rfl
  unfold simdIndexGeneric nativeUtilityIndexOps
  have head :
      JuliaLean.base.tuple.getindexInt [simdWrappedOneTo] (int 1) =
        .ok simdWrappedOneTo := by
    rfl
  have addOne : JuliaLean.base.int.add (int 0) (int 1) = int 1 := by
    rfl
  have mixed :
      constructMixed
          [MixedArg.scalar (JuliaLean.base.tuple.Index.integer IntTy.i64 (int 1)),
            MixedArg.cartesian []] =
        .ok [int 1] := by
    simp [constructMixed, cartesianMixed, flattenMixed, flattenCons, flattenSingle,
      argumentTuple, cartesianToTuple, constructTuple, cartesianTuple, constructIntegers,
      cartesianInner, JuliaLean.base.tuple.convertIndex, Bind.bind, Except.bind,
      Except.mapError]
  simp only [head, liftResult, utilityLiftRange, first, addOne, if_true,
    simdWrappedOneTo_get, mixed, Bind.bind, Pure.pure, Except.bind, Except.pure,
    Except.map, Except.mapError, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, MonadExceptOf.throw]

theorem NativeSimdIndexCorrect_refuted : ¬ NativeSimdIndexCorrect := by
  intro claimed
  have consequence := claimed true simdWrappedOneTo [] [] (int 0)
    (by unfold TupleArity; decide) (by unfold TupleArity; decide) True.intro
  have rejected := consequence.2 simdWrappedOneTo_rejected
  rw [simdWrappedOneTo_result] at rejected
  cases rejected

/-- Installed pure Tuple helper bodies; this is a concrete Base instance of
the generic untyped split wrapper, not a correctness assumption for it. -/
def nativeTupleSplitOps {A : Type} : GenericSplitOps Result (List A) (List A) (List A) where
  splitFirst := fun values reference => .ok (split1Dispatch values reference)
  splitRest := fun values reference => .ok (splitrestDispatch values reference)

/-- Reassembly and prefix cardinality characterize the split independently
of either recursive helper. Includes non-Int Val, every negative native rank,
rank zero and all requests beyond the tuple length.
Source: base/multidimensional.jl:523-535; base/ntuple.jl:65-72. -/
def NativeTupleSplitCorrect : Prop :=
  ∀ (A : Type) (values : List A) (rank : SplitRank), TupleArity values →
    let result := splitGeneric nativeTupleSplitOps values rank
    match rank with
    | .other => result = .error .typeError
    | .machine count =>
        if count.val < 0 then ∃ message, result = .error (.argumentError message)
        else match result with
          | .ok (front, rest) =>
              front ++ rest = values ∧ front.length = min count.val.toNat values.length
          | .error _ => False

theorem nativeTupleSplitCorrect_proven :
    Models2Group3.NativeTupleSplitCorrect := by
  intro A values rank _
  cases rank with
  | other => rfl
  | machine count =>
      by_cases hneg : count.val < 0
      · simp only [hneg, ↓reduceIte, Models2Group3.splitGeneric, Models1Group5.referenceTuple]
        exact ⟨_, rfl⟩
      · simp only [hneg, ↓reduceIte, Models2Group3.splitGeneric, Models1Group5.referenceTuple,
          Models2Group3.nativeTupleSplitOps, Bind.bind, Except.bind, Pure.pure, Except.pure,
          Models2Group3.liftResult]
        have h := Models1Group5.Topic9.rev7_split_tuple values count hneg
        simp only [Models1Group5.splitTupleChecked, Models1Group5.referenceTuple, hneg, ↓reduceIte] at h
        injection h with h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp only at h1 h2
        rw [h1, h2]
        exact ⟨List.take_append_drop _ _, List.length_take⟩

open JuliaLean.Registry

theorem zeroRegionIndicesObservations_proven : ZeroRegionIndicesObservations := by
  intro Extra S A Axes Selector Value ops array axes tail state _
  unfold toIndicesZeroRegionGeneric observeZeroRegionOps
  simp only [observeConstructorAction_bind_run]
  cases h : (ops.toIndices array axes tail).run state with
  | none => simp [h]
  | some pair =>
      rcases pair with ⟨reply, middle⟩
      cases reply with
      | error error => simp [h]
      | ok remaining =>
          simp only [h, List.nil_append]
          unfold observeConstructorAction
          simp only [ExceptT.run_mk]
          cases h2 : (ops.applyIterate ops.baseIterate [ops.coreTuple, ops.singletonZeroRegion, remaining]).run middle with
          | none => trivial
          | some pair =>
              rcases pair with ⟨reply, final⟩
              exact Or.inl ⟨remaining, middle, rfl⟩


def RegionUtilityEntries : List Entry := [
  { id := "multidimensional-zero-region-indices-observations",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["to_indices(A, inds, I::Tuple{CartesianIndices{0}, Vararg})"],
    statement := "A zero-dimensional region remains one selector and consumes no axes: the original array, axes and selector tail reach to_indices before its exact result is splatted after the singleton zero-region tuple. Errors, returns and shared-state mutations are retained.",
    source := "base/multidimensional.jl:502-503; base/boot.jl:1257",
    status := .proven, prop := ``ZeroRegionIndicesObservations, thm := some ``zeroRegionIndicesObservations_proven,
    notes := "All tail dispatch and existing Core applyIterate primitive instances are quantified without correctness laws. Original selector-tuple arity is the only input representation premise." },
  { id := "multidimensional-simd-outer-observations",
    juliaFile := "base/multidimensional.jl", juliaFns := ["simd_outer_range(iter::CartesianIndices)"],
    statement := "Positive-rank SIMD outer construction passes precisely the original range suffix to a selected constructor or the real ordinal-range constructor body, preserving its conversion/map order, delayed type-bound checks, arbitrary returns, errors and shared-state changes.",
    source := "base/multidimensional.jl:298-302,510-513",
    status := .todo, prop := ``SimdOuterObservations, thm := none,
    notes := "Covers constructOrdinalRegion and simdOuterGeneric, including the closed empty suffix. The independent RegionObservation predicate is asserted on actual nested records; no constructor-correctness proposition is an assumption." },
  { id := "multidimensional-simd-inner-length-observations",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["simd_inner_length(iter::CartesianIndices, I::CartesianIndex)"],
    statement := "Positive-rank SIMD inner length observes only the original first stored range exactly once, ignores the outer CartesianIndex, and preserves the length method's arbitrary return, thrown value and mutations.",
    source := "base/multidimensional.jl:515-516; base/tuple.jl:33",
    status := .proven, prop := ``SimdInnerLengthObservations, thm := some ``SimdInnerLengthObservations_proven,
    notes := "The head/rest representation expresses the normally selected positive-rank method; rank zero selects the preserved source515 overload. All length callees are unconstrained, and both input tuples retain their actual arity bounds." },
  { id := "multidimensional-simd-index-observations",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["simd_index(iter::CartesianIndices, Ilast::CartesianIndex, I1::Int)"],
    statement := "SIMD indexing evaluates firstindex, addition, indexing and constructor dispatch in source order on the original first range and outer index. Every intermediate value and propagated bounds context is retained; errors stop all later calls and preserve shared mutations.",
    source := "base/multidimensional.jl:518-520",
    status := .todo, prop := ``SimdIndexObservations, thm := none,
    notes := "Independent result types and arbitrary thrown values are quantified with no correctness laws. The positive-rank representation selects source519, while source518 remains the separate unchanged rank-zero overload." },
  { id := "multidimensional-generic-split-observations",
    juliaFile := "base/multidimensional.jl", juliaFns := ["split(t, V::Val)"],
    statement := "Generic split rejects non-native Val types and negative native ranks before either helper call; otherwise first and rest receive the same original object and all-true reference tuple in that order, preserving arbitrary independent outputs, errors and shared mutations.",
    source := "base/multidimensional.jl:523-526; base/ntuple.jl:65-72",
    status := .proven, prop := ``GenericSplitObservations, thm := some ``genericSplitObservations_proven,
    notes := "All untyped-input helper dispatches are quantified without correctness laws. The fixed reference-tuple construction uses installed referenceTuple; no tuple-valued-input or output premise is imposed." },
  { id := "multidimensional-native-simd-outer",
    juliaFile := "base/multidimensional.jl", juliaFns := ["simd_outer_range(iter::CartesianIndices)"],
    statement := "Native SIMD outer construction removes exactly the first dimension and preserves every suffix range's position, type tag, stored endpoints and stride, including empty and unchecked OneTo values.",
    source := "base/multidimensional.jl:511-513; base/range.jl:287-288",
    status := .proven, prop := ``NativeSimdOuterCorrect, thm := some `JuliaLean.Proofs.base.multidimensional.Models2Group3.nativeSimdOuterCorrect_proven,
    notes := "All native range tags and stored endpoints are retained. Tuple conversion, element conversion, and construction use the existing closed native models." },
  { id := "multidimensional-native-simd-inner-length",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["simd_inner_length(iter::CartesianIndices, I::CartesianIndex)"],
    statement := "Native SIMD inner length is the first range's signed machine count, retaining wrapped full-width counts and negative unchecked OneTo stops independently of all outer coordinates.",
    source := "base/multidimensional.jl:516; base/range.jl:794-830",
    status := .proven, prop := ``NativeSimdInnerLengthCorrect, thm := some ``nativeSimdInnerLengthCorrect_proven,
    notes := "Uses installed rangeLength and the independent mathematical SizeMachineAxisCount. Only actual tuple arity and first-range representation invariants are assumed." },
  { id := "multidimensional-native-simd-index",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["simd_index(iter::CartesianIndices, Ilast::CartesianIndex, I1::Int)"],
    statement := "Native SIMD indexing prepends first+I1*step modulo 2^64 and retains all outer coordinates; checked BoundsError occurs exactly on native admission failure, while unchecked access retains the installed range arithmetic.",
    source := "base/multidimensional.jl:519-520; base/range.jl:952-985",
    status := .refuted, prop := ``NativeSimdIndexCorrect,
    thm := some ``NativeSimdIndexCorrect_refuted,
    rprop := some ``NativeSimdIndexCorrectReasonable,
    rweaken := some ``NativeSimdIndexCorrectReasonable_weaken,
    rstatus := .todo, rthm := none,
    issue := "bugs/multidim-cartesianindices-length-overflow.yaml",
    notes := "A public wrapped OneTo axis from axes(0:typemax(Int), 1) has stop typemin(Int), accepts scalar index 1, and makes checked simd_index succeed where the signed admission predicate requires BoundsError. The reasonable tier remains open because the public construction uses unreasonable source endpoints." },
  { id := "multidimensional-native-tuple-split",
    juliaFile := "base/multidimensional.jl", juliaFns := ["split(t, V::Val)"],
    statement := "The native tuple instance reassembles to the original ordered tuple and gives its prefix min(requested rank, tuple length), with TypeError for non-native Val and ArgumentError for negative ranks before inspecting elements.",
    source := "base/multidimensional.jl:523-535; base/ntuple.jl:65-72",
    status := .proven, prop := ``NativeTupleSplitCorrect, thm := some ``nativeTupleSplitCorrect_proven,
    notes := "Concrete instance calls installed split1Dispatch and splitrestDispatch. The independent property uses concatenation and prefix cardinality, not take/drop or either recursive helper. Includes empty and oversized split requests." }
]

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Registry

local instance partitionObservationError {E S : Type} :
    MonadExceptOf Error (ConstructorObservationM E S) := constructorObservationError

inductive PartitionSkipEvent (E Axis Outer Value Difference Count Endpoint Other : Type) where
  | axisFirst (axis : Axis) (reply : Except (Sum Error E) Value)
  | axisLast (axis : Axis) (reply : Except (Sum Error E) Value)
  | outerLength (outer : Outer) (reply : Except (Sum Error E) Endpoint)
  | outerFirst (outer : Outer) (reply : Except (Sum Error E) Endpoint)
  | outerLast (outer : Outer) (reply : Except (Sum Error E) Endpoint)
  | equalIndex (index : I64) (endpoint : Endpoint) (reply : Except (Sum Error E) (Sum Bool Other))
  | equalCartesian (index : CI) (endpoint : Endpoint) (reply : Except (Sum Error E) (Sum Bool Other))
  | subtract (left right : Value) (reply : Except (Sum Error E) Difference)
  | add (difference : Difference) (one : I64) (reply : Except (Sum Error E) Count)

def partitionSkipEventError {E A O V D C H X : Type} :
    PartitionSkipEvent E A O V D C H X → Option (Sum Error E)
  | .axisFirst _ (.error error) | .axisLast _ (.error error)
  | .outerLength _ (.error error) | .outerFirst _ (.error error) | .outerLast _ (.error error)
  | .equalIndex _ _ (.error error) | .equalCartesian _ _ (.error error)
  | .subtract _ _ (.error error) | .add _ _ (.error error) => some error
  | _ => none

def partitionSkipNonBool {E A O V D C H X : Type} :
    PartitionSkipEvent E A O V D C H X → Prop
  | .equalIndex _ _ (.ok (.inr _)) | .equalCartesian _ _ (.ok (.inr _)) => True
  | _ => False

def observePartitionArithmetic {E S A O V D C H X : Type}
    (ops : PartitionSkipArithmeticOps (ConstructorObservationM E S) A V D C) :
    PartitionSkipArithmeticOps
      (ConstructorObservationM E (S × List (S × S × PartitionSkipEvent E A O V D C H X)))
      A V D C where
  first := fun axis => observeConstructorAction (ops.first axis) (.axisFirst axis)
  last := fun axis => observeConstructorAction (ops.last axis) (.axisLast axis)
  subtract := fun left right => observeConstructorAction (ops.subtract left right) (.subtract left right)
  add := fun difference one => observeConstructorAction (ops.add difference one) (.add difference one)

def observePartitionIndexed {E S A O V D C H X : Type}
    (ops : PartitionSkipIndexedOps (ConstructorObservationM E S) A O V D C H X) :
    PartitionSkipIndexedOps
      (ConstructorObservationM E (S × List (S × S × PartitionSkipEvent E A O V D C H X)))
      A O V D C H X where
  arithmetic := observePartitionArithmetic ops.arithmetic
  length := fun outer => observeConstructorAction (ops.length outer) (.outerLength outer)
  equal := fun index endpoint => observeConstructorAction (ops.equal index endpoint) (.equalIndex index endpoint)

def observePartitionCartesian {E S A O V D C H X : Type}
    (ops : PartitionSkipCartesianOps (ConstructorObservationM E S) A O V D C H X) :
    PartitionSkipCartesianOps
      (ConstructorObservationM E (S × List (S × S × PartitionSkipEvent E A O V D C H X)))
      A O V D C H X where
  arithmetic := observePartitionArithmetic ops.arithmetic
  first := fun outer => observeConstructorAction (ops.first outer) (.outerFirst outer)
  last := fun outer => observeConstructorAction (ops.last outer) (.outerLast outer)
  equal := fun index endpoint => observeConstructorAction (ops.equal index endpoint) (.equalCartesian index endpoint)

/-- The observable order is a finite language of successful dispatch records.
It is stated independently of either implementation and contains actual input
references, captured endpoints and intermediate arithmetic values. -/
def PartitionIndexedSuccess {E A O V D C H X : Type}
    (axis : A) (outer : O) (fl fr : V) (i : I64) (index : CI)
    (events : List (PartitionSkipEvent E A O V D C H X))
    (answer : D × C × CI) : Prop :=
  answer.2.2 = index ∧
  ∃ (left right origin : V) (length : H) (ending : Bool) (width : D),
    (i.val = 1 → left = fl) ∧ (ending = true → right = fr) ∧
    events =
      (if i.val = 1 then [] else [.axisFirst axis (.ok left)]) ++
      [.outerLength outer (.ok length), .equalIndex i length (.ok (.inl ending))] ++
      (if ending then [] else [.axisLast axis (.ok right)]) ++
      [.axisFirst axis (.ok origin), .subtract left origin (.ok answer.1),
       .subtract right left (.ok width), .add width (int 1) (.ok answer.2.1)]

/-- Every successful rank-one local call preserves the original index and
its chosen endpoint references, including repeated reads. No equality or
arithmetic correctness premise is imposed on dispatched methods. -/
def PartitionCartesianSuccess {E A O V D C H X : Type}
    (axis : A) (outer : O) (fl fr : V) (coordinate : I64)
    (events : List (PartitionSkipEvent E A O V D C H X))
    (answer : D × C × CI) : Prop :=
  answer.2.2 = [coordinate] ∧
  ∃ (left right origin : V) (first last : H) (starting ending : Bool) (width : D),
    (starting = true → left = fl) ∧ (ending = true → right = fr) ∧
    events =
      [.outerFirst outer (.ok first), .equalCartesian [coordinate] first (.ok (.inl starting))] ++
      (if starting then [] else [.axisFirst axis (.ok left)]) ++
      [.outerLast outer (.ok last), .equalCartesian [coordinate] last (.ok (.inl ending))] ++
      (if ending then [] else [.axisLast axis (.ok right)]) ++
      [.axisFirst axis (.ok origin), .subtract left origin (.ok answer.1),
       .subtract right left (.ok width), .add width (int 1) (.ok answer.2.1)]

/-- Actual object identity, finite-call bounds, state continuity and precise
first-failure behavior. Boolean-context failure is separate from a callee's
arbitrary thrown value and retains the callee's mutations. -/
def PartitionSkipCommon {E S A O V D C H X : Type}
    (axis : A) (outer : O) (initial final : S) (bound : Nat)
    (records : List (S × S × PartitionSkipEvent E A O V D C H X))
    (result : Except (Sum Error E) (D × C × CI)) : Prop :=
  ConstructorStateThread initial final records ∧ records.length ≤ bound ∧
  (∀ event ∈ records.map (fun record => record.2.2), match event with
    | .axisFirst actual _ | .axisLast actual _ => actual = axis
    | .outerLength actual _ | .outerFirst actual _ | .outerLast actual _ => actual = outer
    | .add _ one _ => one.val = 1
    | _ => True) ∧
  (∀ (k : Nat) (event : PartitionSkipEvent E A O V D C H X),
    (records.map (fun record => record.2.2))[k]? = some event →
    (∀ error, partitionSkipEventError event = some error →
      k + 1 = records.length ∧ result = .error error) ∧
    (partitionSkipNonBool event → k + 1 = records.length ∧ result = .error (.inl .typeError))) ∧
  (∀ error, result = .error error →
    ∃ event, (records.map (fun record => record.2.2)).getLast? = some event ∧
      (partitionSkipEventError event = some error ∨
        (partitionSkipNonBool event ∧ error = .inl .typeError)))

/-- Internal helper invariant over the full captured-object and caller domain,
including arbitrary returns, effects, user exceptions and divergence. Source:
base/multidimensional.jl:688-692. -/
def PartitionIndexedObservations : Prop :=
  ∀ (E S A O V D C H X : Type)
    (ops : PartitionSkipIndexedOps (ConstructorObservationM E S) A O V D C H X)
    (axis : A) (outer : O) (fl fr : V) (i : I64) (index : CI) (initial : S),
    TupleArity index →
    let observed :=
      (partitionSkipIndexed (observePartitionIndexed ops) axis outer fl fr i index).run (initial, [])
    (observed.map fun (result, (state, _)) => (result, state)) =
      (partitionSkipIndexed ops axis outer fl fr i index).run initial ∧
    match observed with
    | none => True
    | some (result, (final, records)) =>
        PartitionSkipCommon axis outer initial final 8 records result ∧
        (∀ answer, result = .ok answer →
          PartitionIndexedSuccess axis outer fl fr i index
            (records.map (fun record => record.2.2)) answer)

/-- Internal rank-one helper invariant. All actual first/last/comparison
returns and arithmetic targets remain unconstrained. Source:
base/multidimensional.jl:706-710. -/
def PartitionCartesianObservations : Prop :=
  ∀ (E S A O V D C H X : Type)
    (ops : PartitionSkipCartesianOps (ConstructorObservationM E S) A O V D C H X)
    (axis : A) (outer : O) (fl fr : V) (coordinate : I64) (initial : S),
    let observed :=
      (partitionSkipCartesian (observePartitionCartesian ops) axis outer fl fr coordinate).run (initial, [])
    (observed.map fun (result, (state, _)) => (result, state)) =
      (partitionSkipCartesian ops axis outer fl fr coordinate).run initial ∧
    match observed with
    | none => True
    | some (result, (final, records)) =>
        PartitionSkipCommon axis outer initial final 10 records result ∧
        (∀ answer, result = .ok answer →
          PartitionCartesianSuccess axis outer fl fr coordinate
            (records.map (fun record => record.2.2)) answer)

/-- Native arithmetic instance retains arbitrary effectful axis reads. These
are actual selected operations on an unfixed captured type, not hypotheses
about a method being correct. -/
def partitionNativeArithmetic {E S Axis : Type}
    (first last : Axis → ConstructorObservationM E S I64) :
    PartitionSkipArithmeticOps (ConstructorObservationM E S) Axis I64 I64 I64 where
  first := first
  last := last
  subtract := fun left right => pure (JuliaLean.base.int.sub left right)
  add := fun difference one => pure (JuliaLean.base.int.add difference one)

/-- Modular endpoint conservation, stated on observed operand values instead
of the implementation's wrapping operations. The successful suffix must
retain the original CartesianIndex, even at machine extrema. -/
def PartitionNativeConservation {E A O H X : Type} (axis : A)
    (events : List (PartitionSkipEvent E A O I64 I64 I64 H X))
    (answer : I64 × I64 × CI) : Prop :=
  ∃ (left right origin width : I64),
    .axisFirst axis (.ok origin) ∈ events ∧
    .subtract left origin (.ok answer.1) ∈ events ∧
    .subtract right left (.ok width) ∈ events ∧
    .add width (int 1) (.ok answer.2.1) ∈ events ∧
    (answer.1.val + origin.val - left.val) % (2^64 : Int) = 0 ∧
    (answer.2.1.val - 1 - right.val + left.val) % (2^64 : Int) = 0

/-- Source688's native arithmetic conserves both selected endpoints modulo
2^64 for every signed index and effectful native-returning getter. Failures
and state are covered by PartitionIndexedObservations, without a law assumed
about those getters. Source: base/multidimensional.jl:688-692. -/
def PartitionNativeIndexedConservation : Prop :=
  ∀ (E S A O : Type)
    (first last : A → ConstructorObservationM E S I64)
    (length : O → ConstructorObservationM E S I64)
    (axis : A) (outer : O) (fl fr i : I64) (index : CI) (initial : S),
    TupleArity index →
    let ops : PartitionSkipIndexedOps (ConstructorObservationM E S) A O I64 I64 I64 I64 Empty := {
      arithmetic := partitionNativeArithmetic first last
      length := length
      equal := fun index count => pure (.inl (JuliaLean.base.int.eqSame index count)) }
    match (partitionSkipIndexed (observePartitionIndexed ops) axis outer fl fr i index).run (initial, []) with
    | some (.ok answer, (_, records)) =>
        answer.2.2 = index ∧
        PartitionNativeConservation axis (records.map (fun record => record.2.2)) answer
    | _ => True

/-- Source706's native arithmetic has the same endpoint conservation, with
actual CartesianIndex equality and arbitrary effectful captured getters.
The singleton caller index is never replaced with a captured endpoint.
Source: base/multidimensional.jl:706-710. -/
def PartitionNativeCartesianConservation : Prop :=
  ∀ (E S A O : Type)
    (first last : A → ConstructorObservationM E S I64)
    (firstOuter lastOuter : O → ConstructorObservationM E S CI)
    (axis : A) (outer : O) (fl fr coordinate : I64) (initial : S),
    let ops : PartitionSkipCartesianOps (ConstructorObservationM E S) A O I64 I64 I64 CI Empty := {
      arithmetic := partitionNativeArithmetic first last
      first := firstOuter
      last := lastOuter
      equal := fun left right => pure (.inl (cartesianEq left right)) }
    match (partitionSkipCartesian (observePartitionCartesian ops) axis outer fl fr coordinate).run (initial, []) with
    | some (.ok answer, (_, records)) =>
        answer.2.2 = [coordinate] ∧
        PartitionNativeConservation axis (records.map (fun record => record.2.2)) answer
    | _ => True

/-- The wrapper's invariant uses mathematical modular addition to identify
its delegated scalar argument. Positive-rank calls must satisfy the independent
full SIMD trace invariant; empty parents have no observed effects. The unused
middle state field has no role in this specification. -/
def PartitionSimdObservation {E S R First Subscript Value Output : Type}
    (check : Bool) (parent : List R) (skip n : I64) (outer : CI) (initial : S)
    (observed : Option (Except (Sum Error E) (Sum CI Output) ×
      (S × List (S × S × SimdIndexEvent E R First Subscript Value Output)))) : Prop :=
  match observed with
  | none => True
  | some (result, (final, records)) =>
      match parent with
      | [] => result = .ok (.inl []) ∧ records = [] ∧ final = initial
      | head :: _ =>
          match result with
          | .ok (.inl _) => False
          | .ok (.inr value) =>
              SimdIndexObservation check head outer (int (n.val + skip.val)) initial
                (some (.ok value, (final, records)))
          | .error error =>
              SimdIndexObservation check head outer (int (n.val + skip.val)) initial
                (some (.error error, (final, records)))

inductive PartitionSimdEvent (E R First Subscript Value Output : Type) where
  | region (event : SimdIndexEvent E R First Subscript Value Output)
  | selected (check : Bool) (parent : List R) (outer : CI) (inner : I64)
      (reply : Except (Sum Error E) Output)

def observePartitionSimdOps {E S R First Subscript Value Output : Type}
    (ops : PartitionSimdOps (ConstructorObservationM E S) R First Subscript Value Output) :
    PartitionSimdOps
      (ConstructorObservationM E
        (S × List (S × S × PartitionSimdEvent E R First Subscript Value Output)))
      R First Subscript Value Output where
  region := {
    firstindex := fun range => observeConstructorAction (ops.region.firstindex range)
      (fun reply => .region (.firstindex range reply))
    add := fun inner first => observeConstructorAction (ops.region.add inner first)
      (fun reply => .region (.add inner first reply))
    getindex := fun check range index => observeConstructorAction (ops.region.getindex check range index)
      (fun reply => .region (.getindex check range index reply))
    construct := fun value outer => observeConstructorAction (ops.region.construct value outer)
      (fun reply => .region (.construct value outer reply)) }
  selected := fun check parent outer inner => (ops.selected check parent outer inner).map fun action =>
    observeConstructorAction action (.selected check parent outer inner)

/-- Selected overrides are observed as exactly one call with all original
arguments and modularly advanced scalar. Without selection, every observation
comes from the actual complete region body and satisfies its independent
four-stage dataflow, bounds, error and state invariant. -/
def PartitionSimdDispatchObservation {E S R First Subscript Value Output : Type}
    (ops : PartitionSimdOps (ConstructorObservationM E S) R First Subscript Value Output)
    (check : Bool) (parent : List R) (skip n : I64) (outer : CI) (initial : S)
    (observed : Option (Except (Sum Error E) (Sum CI Output) ×
      (S × List (S × S × PartitionSimdEvent E R First Subscript Value Output)))) : Prop :=
  match observed with
  | none => True
  | some (result, (final, records)) =>
      match parent with
      | [] => result = .ok (.inl []) ∧ records = [] ∧ final = initial
      | _ :: _ =>
          match ops.selected check parent outer (int (n.val + skip.val)) with
          | some _ => ∃ reply,
              records = [(initial, final, .selected check parent outer (int (n.val + skip.val)) reply)] ∧
              result = reply.map Sum.inr
          | none =>
              let regionRecords := records.filterMap fun record =>
                match record.2.2 with
                | .region event => some (record.1, record.2.1, event)
                | .selected _ _ _ _ _ => none
              records = regionRecords.map (fun record => (record.1, record.2.1, .region record.2.2)) ∧
              PartitionSimdObservation check parent skip n outer initial
                (some (result, (final, regionRecords)))

/-- Full source714 domain: any parent rank and stored range types, every
native skip/count/index triple, any bounds context and every selected parent
method. Arbitrary errors, successful return types, mutation and divergence
are preserved. The original unused state count never enters a call.
Source: base/multidimensional.jl:714-715; base/multidimensional.jl:518-520. -/
def PartitionSimdIndexObservations : Prop :=
  ∀ (E S R First Subscript Value Output : Type)
    (ops : PartitionSimdOps (ConstructorObservationM E S) R First Subscript Value Output)
    (check : Bool) (parent : List R) (skip ignored n : I64) (outer : CI) (initial : S),
    TupleArity parent → TupleArity outer →
    PartitionSimdDispatchObservation ops check parent skip n outer initial
      ((partitionSimdIndexGeneric (observePartitionSimdOps ops) check parent (skip, ignored, outer) n).run
        (initial, []))

def PartitionEntries : List Entry := [
  { id := "multidimensional-partition-indexed-helper-observations",
    juliaFile := "base/multidimensional.jl", juliaFns := ["skip_len_I(i::Int, I::CartesianIndex)"],
    statement := "The internal indexed partition helper preserves the original CartesianIndex and captured references, source-ordered branch/getter/arithmetic dataflow, arbitrary selected results, first failures and shared mutations, including the repeated first-axis read.",
    source := "base/multidimensional.jl:670-694",
    status := .todo, prop := ``PartitionIndexedObservations, thm := none,
    notes := "Own narrow internal invariant over all dispatched operations without laws; native i==1 and Boolean-context checks are concrete. Covers PartitionSkipArithmeticOps and PartitionSkipIndexedOps composition." },
  { id := "multidimensional-partition-cartesian-helper-observations",
    juliaFile := "base/multidimensional.jl", juliaFns := ["skip_len_I(I::CartesianIndex{1})"],
    statement := "The internal rank-one partition helper preserves its original singleton index, observes outer first and last in order, retains every reached axis read and arithmetic argument, and propagates arbitrary errors, non-Bool comparison failures and shared mutations.",
    source := "base/multidimensional.jl:695-712",
    status := .todo, prop := ``PartitionCartesianObservations, thm := none,
    notes := "All captured object and intermediate types remain unconstrained; no constructor or getter correctness law is assumed." },
  { id := "multidimensional-partition-native-endpoint-conservation",
    juliaFile := "base/multidimensional.jl", juliaFns := ["skip_len_I(i::Int, I::CartesianIndex)"],
    statement := "With actual native Int arithmetic, successful indexed-helper outputs conserve both selected endpoints modulo 2^64 and retain the original index for every input, including machine extrema and effectful getters.",
    source := "base/multidimensional.jl:688-692; base/int.jl:87-88",
    status := .todo, prop := ``PartitionNativeIndexedConservation, thm := none },
  { id := "multidimensional-partition-native-cartesian-conservation",
    juliaFile := "base/multidimensional.jl", juliaFns := ["skip_len_I(I::CartesianIndex{1})"],
    statement := "Native arithmetic and CartesianIndex comparison preserve endpoint conservation modulo 2^64 and the original singleton index, independently of the captured getters' effects or endpoint values.",
    source := "base/multidimensional.jl:706-710; base/int.jl:87-88",
    status := .todo, prop := ``PartitionNativeCartesianConservation, thm := none },
  { id := "multidimensional-partition-simd-index-observations",
    juliaFile := "base/multidimensional.jl", juliaFns := ["simd_index(iter::CartesianPartition, (skip, _, I)::Tuple{Int,Int,CartesianIndex}, n::Int)"],
    statement := "Partition SIMD indexing advances n by skip modulo 2^64, preserves the original parent and outer index, ignores the middle state field, retains bounds context, and preserves selected positive-rank overrides or follows the complete region SIMD call/error/state invariant; empty parents return the empty index without effects.",
    source := "base/multidimensional.jl:714-715,518-520",
    status := .todo, prop := ``PartitionSimdIndexObservations, thm := none,
    notes := "Selected positive-rank simd_index overrides retain all actual arguments and bounds context; the default reuses the new complete positive-rank callee. Fixed zero rank is closed. Parent projections preserve immutable fields; the selected method is not a callback replacing the default body." }
]
end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.base.multidimensional.Models2Group3

local instance reverseObservationError {Extra S : Type} :
    MonadExceptOf Error (ConstructorObservationM Extra S) := constructorObservationError

structure ReverseSingleTupleEvent (Extra R Dimension Output : Type) where
  ranges : List R
  dimension : Dimension
  result : Except (Sum Error Extra) Output

def observeReverseSingleTupleOps {Extra S R Dimension Output : Type}
    (ops : ReverseSingleTupleOps (ConstructorObservationM Extra S) R Dimension Output) :
    ReverseSingleTupleOps
      (ConstructorObservationM Extra
        (S × List (S × S × ReverseSingleTupleEvent Extra R Dimension Output)))
      R Dimension Output where
  reverse := fun ranges dimension =>
    observeConstructorAction (ops.reverse ranges dimension) (fun result => ⟨ranges, dimension, result⟩)

/-- A singleton dimension does not become an extra region dimension or get
converted before forwarding. Exactly one selected scalar reverse sees the
original rank-one region and original dimension. Its actual returned or
thrown value and state transition are retained, including custom Integer
methods, offset ranges and arbitrary result types.
Source: base/multidimensional.jl:569-570. -/
def ReverseSingleTupleObservations : Prop :=
  ∀ (Extra S R Dimension Output : Type)
    (ops : ReverseSingleTupleOps (ConstructorObservationM Extra S) R Dimension Output)
    (range : R) (dimension : Dimension) (state : S),
    match (reverseSingleTupleGeneric (observeReverseSingleTupleOps ops) range dimension).run
        (state, []) with
    | none => True
    | some (result, (final, records)) => records = [(state, final, ⟨[range], dimension, result⟩)]

theorem ReverseSingleTupleObservations_proven : ReverseSingleTupleObservations := by
  intro Extra S R Dimension Output ops range dimension state
  have hfirst : JuliaLean.base.tuple.firstTuple [dimension] = .ok dimension :=
    getindexInt_one dimension []
  unfold reverseSingleTupleGeneric observeReverseSingleTupleOps
  rw [hfirst]
  change match (observeConstructorAction (ops.reverse [range] dimension)
      (fun result => ReverseSingleTupleEvent.mk [range] dimension result)).run (state, []) with
    | none => True
    | some (result, (final, records)) =>
        records = [(state, final, ReverseSingleTupleEvent.mk [range] dimension result)]
  unfold observeConstructorAction
  simp only [ExceptT.run_mk, List.nil_append]
  cases (ops.reverse [range] dimension).run state with
  | none => trivial
  | some _ => rfl

inductive SingletonDecrementEvent (E R StepValue FirstValue Coordinate Valid : Type) where
  | step (range : R) (result : Except E StepValue)
  | subtract (state : I64) (stride : StepValue) (result : Except E Coordinate)
  | first (range : R) (result : Except E FirstValue)
  | notEqual (state : I64) (first : FirstValue) (result : Except E Valid)

def singletonDecrementPhase {E R StepValue FirstValue Coordinate Valid : Type} :
    SingletonDecrementEvent E R StepValue FirstValue Coordinate Valid → Nat
  | .step _ _ => 0
  | .subtract _ _ _ => 1
  | .first _ _ => 2
  | .notEqual _ _ _ => 3

def singletonDecrementError {E R StepValue FirstValue Coordinate Valid : Type} :
    SingletonDecrementEvent E R StepValue FirstValue Coordinate Valid → Option E
  | .step _ (.error error) => some error
  | .subtract _ _ (.error error) => some error
  | .first _ (.error error) => some error
  | .notEqual _ _ (.error error) => some error
  | _ => none

def observeSingletonDecrementOps {E S R StepValue FirstValue Coordinate Valid : Type}
    (ops : SingletonDecrementOps (DimensionObservationM E S)
      R StepValue FirstValue Coordinate Valid) :
    SingletonDecrementOps
      (DimensionObservationM E
        (S × List (S × S × SingletonDecrementEvent E R StepValue FirstValue Coordinate Valid)))
      R StepValue FirstValue Coordinate Valid where
  step := fun range => observeDimensionAction (ops.step range) (.step range)
  wrappingSub := fun state stride =>
    observeDimensionAction (ops.wrappingSub state stride) (.subtract state stride)
  first := fun range => observeDimensionAction (ops.first range) (.first range)
  notEqual := fun state first =>
    observeDimensionAction (ops.notEqual state first) (.notEqual state first)

/-- Argument identity and actual data dependencies, without any arithmetic
or observation law for the selected methods. -/
def SingletonDecrementArguments {E R StepValue FirstValue Coordinate Valid : Type}
    (state : I64) (range : R)
    (events : List (SingletonDecrementEvent E R StepValue FirstValue Coordinate Valid)) : Prop :=
  ∀ event ∈ events, match event with
    | .step actual _ | .first actual _ => actual = range
    | .subtract actual stride _ =>
        actual = state ∧ .step range (.ok stride) ∈ events
    | .notEqual actual first _ =>
        actual = state ∧ .first range (.ok first) ∈ events

/-- A singleton output is preserved even when validity is false or has a
custom type. Completed operations form the exact source-order prefix; errors
are the final reached operation's exact error and all state changes remain visible. -/
def SingletonDecrementObservation {E S R StepValue FirstValue Coordinate Valid : Type}
    (state : I64) (range : R) (initial : S)
    (outcome : Option (Except E (Valid × List Coordinate) ×
      (S × List (S × S × SingletonDecrementEvent E R StepValue FirstValue Coordinate Valid)))) : Prop :=
  match outcome with
  | none => True
  | some (result, (final, records)) =>
      let events := records.map (fun record => record.2.2)
      let phases := events.map singletonDecrementPhase
      DimensionStateThread initial final records ∧
      SingletonDecrementArguments state range events ∧
      (∃ remaining, phases ++ remaining = [0, 1, 2, 3]) ∧
      (∀ (k : Nat) (event : SingletonDecrementEvent E R StepValue FirstValue Coordinate Valid),
        events[k]? = some event → ∀ error, singletonDecrementError event = some error →
          k + 1 = events.length ∧ result = .error error) ∧
      match result with
      | .ok (valid, coordinates) =>
          phases = [0, 1, 2, 3] ∧
          ∃ stride first coordinate,
            coordinates = [coordinate] ∧
            .subtract state stride (.ok coordinate) ∈ events ∧
            .notEqual state first (.ok valid) ∈ events
      | .error error =>
          ∃ event, events.getLast? = some event ∧ singletonDecrementError event = some error

/-- Narrow internal invariant over every native state coordinate, arbitrary
range subtype, all selected callees, all independent intermediate result
types, errors and shared mutations. It imposes no iterator-state membership
or truth-valued-return premise.
Source: base/multidimensional.jl:593-598. -/
def SingletonDecrementObservations : Prop :=
  ∀ (E S R StepValue FirstValue Coordinate Valid : Type)
    (ops : SingletonDecrementOps (DimensionObservationM E S)
      R StepValue FirstValue Coordinate Valid)
    (state : I64) (range : R) (world : S),
    SingletonDecrementObservation state range world
      ((decrementSingleton (observeSingletonDecrementOps ops) state range).run (world, []))

/-- Installed native range observations and exact native -% primitive. -/
def nativeSingletonDecrementOps :
    SingletonDecrementOps RangeResult OrdinalRange64 I64 I64 I64 Bool where
  step := fun range => .ok (rangeStep range)
  wrappingSub := fun state stride => .ok (JuliaLean.base.int.subWrap state stride)
  first := fun range => .ok (rangeFirst range)
  notEqual := fun state first => .ok (state != first)

/-- The advanced coordinate is congruent to state−stride modulo 2^64.
Validity depends only on equality to the stored start, so even invalid or
out-of-range continuation coordinates are advanced without an added bounds
test. Includes overflow, empty ranges and every native coordinate.
Source: base/multidimensional.jl:593-598; base/int.jl:92. -/
def NativeSingletonDecrementCorrect : Prop :=
  ∀ (state : I64) (range : OrdinalRange64),
    match decrementSingleton nativeSingletonDecrementOps state range with
    | .ok (valid, [coordinate]) =>
        (valid = true ↔ state.val ≠ (rangeFirst range).val) ∧
        (coordinate.val - state.val + (rangeStep range).val) % ((2 : Int) ^ 64) = 0
    | _ => False

theorem nativeSingletonDecrementCorrect_proven :
    Models2Group3.NativeSingletonDecrementCorrect := by
  intro state range
  simp only [Models2Group3.decrementSingleton, Models2Group3.nativeSingletonDecrementOps,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  refine ⟨?_, ?_⟩
  · rw [bne_iff_ne]
    exact not_congr Subtype.ext_iff
  · rw [JuliaLean.base.int.subWrap, JuliaLean.Proofs.base.int.sub_int_val]
    have h := wrapInt_sub_self_mod (state.val - (Models1Group5.RangeDependencies.rangeStep range).val)
    have heq : (wrapInt .i64 (state.val - (Models1Group5.RangeDependencies.rangeStep range).val) -
        state.val + (Models1Group5.RangeDependencies.rangeStep range).val) =
        (wrapInt .i64 (state.val - (Models1Group5.RangeDependencies.rangeStep range).val) -
        (state.val - (Models1Group5.RangeDependencies.rangeStep range).val)) := by omega
    rw [heq]
    exact h

/-- Concrete scalar forwarding installs the existing native range reverse
method, retaining checked dimension conversion and all range-construction
errors in its original range error channel. -/
def nativeReverseSingleTupleOps :
    ReverseSingleTupleOps UtilityNativeM OrdinalRange64 JuliaLean.base.tuple.Index
      (List OrdinalRange64) where
  reverse := fun ranges dimension =>
    utilityLiftRange (Models1Group5.reverseRegionDimension ranges dimension)

/-- A rank-one native region rejects every integer dimension other than one
with ArgumentError, before any range reversal or constructor. The property
includes non-native fixed-width dimensions and Bool represented by Index;
range endpoints and strides are unrestricted.
Source: base/multidimensional.jl:551-556,569-570. -/
def NativeSingleReverseInvalidDimension : Prop :=
  ∀ (range : OrdinalRange64) (dimension : JuliaLean.base.tuple.Index),
    dimension.value ≠ 1 →
    (reverseSingleTupleGeneric nativeReverseSingleTupleOps range dimension).run =
      .error (.jl (.argumentError "invalid dimension in reverse"))

theorem NativeSingleReverseInvalidDimension_proven : NativeSingleReverseInvalidDimension := by
  intro range dimension hne
  have hfirst : JuliaLean.base.tuple.firstTuple [dimension] = .ok dimension :=
    getindexInt_one dimension []
  unfold reverseSingleTupleGeneric nativeReverseSingleTupleOps
  rw [hfirst]
  change (utilityLiftRange (Models1Group5.reverseRegionDimension [range] dimension)).run = _
  unfold Models1Group5.reverseRegionDimension
  have h1 : (int (1 : Nat)).val = 1 := by decide
  have hcond : (!decide (1 ≤ dimension.value ∧ dimension.value ≤ (int (1 : Nat)).val)) = true := by
    rw [h1]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  simp only [List.length_singleton, hcond, ↓reduceIte]
  rfl

open JuliaLean.Registry

def RegionReverseEntries : List Entry := [
  { id := "multidimensional-reverse-single-tuple-observations",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["Base._reverse(iter::CartesianIndices{1}, dims::Tuple{Integer})"],
    statement := "The single-dimension-tuple overload extracts the dimension with the installed tuple getter and forwards the original rank-one region and unconverted Integer dimension once. The actual scalar dispatch result, error, and shared-state transition are retained without an output assertion.",
    source := "base/multidimensional.jl:569-570; base/tuple.jl:271",
    status := .proven, prop := ``ReverseSingleTupleObservations, thm := some ``ReverseSingleTupleObservations_proven,
    notes := "All selected scalar reverse methods, Integer subtypes, stored range subtypes, result types, throws and mutations are quantified without correctness laws. Singleton representations encode both source arities intrinsically." },
  { id := "multidimensional-singleton-decrement-observations",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["__dec(state::Tuple{Int}, indices::Tuple{OrdinalRangeInt})"],
    statement := "Singleton decrement performs step and wrapping subtraction before first and inequality. It preserves original arguments, actual intermediate values, operation order, exact errors and state changes; success returns the raw inequality value and a singleton advanced coordinate without Bool or Int assertions.",
    source := "base/multidimensional.jl:593-598",
    status := .proven, prop := ``SingletonDecrementObservations, thm := some `JuliaLean.Proofs.base.multidimensional.Models2Group3.singletonDecrementObservations_proven },
  { id := "multidimensional-native-singleton-decrement",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["__dec(state::Tuple{Int}, indices::Tuple{OrdinalRangeInt})"],
    statement := "With installed native Base operations, singleton decrement subtracts the stride modulo 2^64, and validity is exactly inequality of the original coordinate and stored start. Empty ranges, overflow and out-of-range states remain covered.",
    source := "base/multidimensional.jl:593-598; base/int.jl:92",
    status := .proven, prop := ``NativeSingletonDecrementCorrect, thm := some ``nativeSingletonDecrementCorrect_proven,
    notes := "Uses installed rangeFirst/rangeStep and subWrap. The expected arithmetic is an independent modular relation; no bounds check or no-overflow premise is added." },
  { id := "multidimensional-native-single-reverse-invalid-dimension",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["Base._reverse(iter::CartesianIndices{1}, dims::Tuple{Integer})"],
    statement := "Native rank-one single-tuple reverse rejects every represented Integer dimension other than one with ArgumentError before range reversal, regardless of stored endpoints and stride.",
    source := "base/multidimensional.jl:551-556,569-570",
    status := .proven, prop := ``NativeSingleReverseInvalidDimension, thm := some ``NativeSingleReverseInvalidDimension_proven,
    notes := "Concrete scalar dispatch reuses installed reverseRegionDimension and preserves the original range error channel. The unrestricted generic dispatch property separately covers every valid and invalid custom dimension." }
]

end JuliaLean.Proofs.base.multidimensional.Models2Group3
namespace JuliaLean.Proofs.base.multidimensional.Models2Group3
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Registry
/-- Full original mixed tuple representation, including every nested stored
CartesianIndex's actual machine arity. -/
def MixedForwardArity {B C : Type} (indices : List (Models1Group6.MixedIndex B C)) : Prop :=
  TupleArity indices ∧ ∀ index ∈ indices, match index with
    | .integer _ => True
    | .cartesian fields => TupleArity fields

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.Registry

local instance parentObservationError {E S : Type} :
    MonadExceptOf Error (ConstructorObservationM E S) := constructorObservationError

inductive ParentMatchEvent (E A Element Pointer Shape Strides Other : Type) where
  | element (array : A) (reply : Except (Sum Error E) Element)
  | pointer (array : A) (reply : Except (Sum Error E) Pointer)
  | size (array : A) (reply : Except (Sum Error E) Shape)
  | strides (array : A) (reply : Except (Sum Error E) Strides)
  | equalElement (left right : Element) (reply : Except (Sum Error E) (MaskTruth Other))
  | equalPointer (left right : Pointer) (reply : Except (Sum Error E) (MaskTruth Other))
  | equalSize (left right : Shape) (reply : Except (Sum Error E) (MaskTruth Other))
  | equalStrides (left right : Strides) (reply : Except (Sum Error E) (MaskTruth Other))

def parentEventPhase {E A Element Pointer Shape Strides Other : Type} :
    ParentMatchEvent E A Element Pointer Shape Strides Other → Nat
  | .element _ _ => 0
  | .equalElement _ _ _ => 1
  | .pointer _ _ => 2
  | .equalPointer _ _ _ => 3
  | .size _ _ | .strides _ _ => 4
  | .equalSize _ _ _ | .equalStrides _ _ _ => 5

def parentEventError {E A Element Pointer Shape Strides Other : Type} :
    ParentMatchEvent E A Element Pointer Shape Strides Other → Option (Sum Error E)
  | .element _ (.error error) | .pointer _ (.error error)
  | .size _ (.error error) | .strides _ (.error error)
  | .equalElement _ _ (.error error) | .equalPointer _ _ (.error error)
  | .equalSize _ _ (.error error) | .equalStrides _ _ (.error error) => some error
  | _ => none

def parentEarlyReply {E A Element Pointer Shape Strides Other : Type} :
    ParentMatchEvent E A Element Pointer Shape Strides Other → Option (MaskTruth Other)
  | .equalElement _ _ (.ok value) | .equalPointer _ _ (.ok value) => some value
  | _ => none

def observeParentMatchOps {E S A Element Pointer Shape Strides Other : Type}
    (ops : ParentMatchRuntime (ConstructorObservationM E S) A Element Pointer Shape Strides Other) :
    ParentMatchRuntime
      (ConstructorObservationM E
        (S × List (S × S × ParentMatchEvent E A Element Pointer Shape Strides Other)))
      A Element Pointer Shape Strides Other where
  elementSize := fun array => observeConstructorAction (ops.elementSize array) (.element array)
  pointer := fun array => observeConstructorAction (ops.pointer array) (.pointer array)
  size := fun array => observeConstructorAction (ops.size array) (.size array)
  strides := fun array => observeConstructorAction (ops.strides array) (.strides array)
  equalElementSize := fun left right => observeConstructorAction (ops.equalElementSize left right) (.equalElement left right)
  equalPointer := fun left right => observeConstructorAction (ops.equalPointer left right) (.equalPointer left right)
  equalSize := fun left right => observeConstructorAction (ops.equalSize left right) (.equalSize left right)
  equalStrides := fun left right => observeConstructorAction (ops.equalStrides left right) (.equalStrides left right)

/-- Every equality uses exactly the immediately preceding observations, in
left-then-right order. Only the selected final metadata family may be read. -/
def ParentMatchDataflow {E A Element Pointer Shape Strides Other : Type}
    (strided : Bool) (left right : A)
    (events : List (ParentMatchEvent E A Element Pointer Shape Strides Other)) : Prop :=
  ∀ (k : Nat) (event : ParentMatchEvent E A Element Pointer Shape Strides Other),
    events[k]? = some event → match event with
    | .element actual _ => (k = 0 ∧ actual = left) ∨ (k = 1 ∧ actual = right)
    | .equalElement first second _ =>
        k = 2 ∧ events[0]? = some (.element left (.ok first)) ∧
          events[1]? = some (.element right (.ok second))
    | .pointer actual _ => (k = 3 ∧ actual = left) ∨ (k = 4 ∧ actual = right)
    | .equalPointer first second _ =>
        k = 5 ∧ events[3]? = some (.pointer left (.ok first)) ∧
          events[4]? = some (.pointer right (.ok second))
    | .size actual _ => strided = false ∧ ((k = 6 ∧ actual = left) ∨ (k = 7 ∧ actual = right))
    | .strides actual _ => strided = true ∧ ((k = 6 ∧ actual = left) ∨ (k = 7 ∧ actual = right))
    | .equalSize first second _ =>
        strided = false ∧ k = 8 ∧ events[6]? = some (.size left (.ok first)) ∧
          events[7]? = some (.size right (.ok second))
    | .equalStrides first second _ =>
        strided = true ∧ k = 8 ∧ events[6]? = some (.strides left (.ok first)) ∧
          events[7]? = some (.strides right (.ok second))

/-- A failed early comparison is decisive; a successful true comparison is
required before later observations. The terminal shape/stride equality is
returned raw and may be Missing or another value. No symmetry, purity or
metadata correctness law is assumed. -/
def ParentMatchResult {E A Element Pointer Shape Strides Other : Type}
    (events : List (ParentMatchEvent E A Element Pointer Shape Strides Other))
    (result : Except (Sum Error E) (MaskTruth Other)) : Prop :=
  (∀ (k : Nat) (event : ParentMatchEvent E A Element Pointer Shape Strides Other),
    events[k]? = some event →
    (∀ error, parentEventError event = some error → k + 1 = events.length ∧ result = .error error) ∧
    (∀ value, parentEarlyReply event = some value → match value with
      | .bool true => True
      | .bool false => k + 1 = events.length ∧ result = .ok (.bool false)
      | .missing | .other _ => k + 1 = events.length ∧ result = .error (.inl .typeError))) ∧
  (match result with
   | .ok value =>
       (∃ event, events.getLast? = some event ∧ parentEarlyReply event = some (.bool false) ∧ value = .bool false) ∨
       (events.length = 9 ∧
         ((∃ left right, events.getLast? = some (.equalSize left right (.ok value))) ∨
          (∃ left right, events.getLast? = some (.equalStrides left right (.ok value)))))
   | .error error =>
       ∃ event, events.getLast? = some event ∧
         (parentEventError event = some error ∨
           (error = .inl .typeError ∧ ∃ value, parentEarlyReply event = some value ∧
             match value with | .bool _ => False | _ => True)))

/-- Independent internal protocol invariant over the entire installed
model's runtime boundary, including arbitrary metadata, non-Bool equality,
exceptions, aliasing state and divergence. Reuses the faithful baseline body;
no replacement model is added. Source: base/multidimensional.jl:1154-1155. -/
def ParentMatchProtocol (strided : Bool) : Prop :=
  ∀ (E S A Element Pointer Shape Strides Other : Type)
    (ops : ParentMatchRuntime (ConstructorObservationM E S) A Element Pointer Shape Strides Other)
    (left right : A) (initial : S),
    let observed := observeParentMatchOps ops
    let outcome :=
      (if strided then parentsMatchStridedRaw observed left right
       else parentsMatchDenseRaw observed left right).run (initial, [])
    match outcome with
    | none => True
    | some (result, (final, records)) =>
        let events := records.map (fun record => record.2.2)
        ConstructorStateThread initial final records ∧
        (∃ suffix, events.map parentEventPhase ++ suffix = [0, 0, 1, 2, 2, 3, 4, 4, 5]) ∧
        ParentMatchDataflow strided left right events ∧ ParentMatchResult events result

def ParentMatchDenseObservations : Prop := ParentMatchProtocol false

def ParentMatchStridedObservations : Prop := ParentMatchProtocol true

def ParentMatchEntries : List Entry := [
  { id := "multidimensional-dense-parent-match-observations", juliaFile := "base/multidimensional.jl", juliaFns := ["_parentsmatch(A::DenseArray, B::DenseArray)"],
    statement := "Dense parent matching observes left/right element sizes, then pointers, then shapes in order, with exact operand dataflow and decisive early false/non-Bool/error handling. The final equality remains raw and every reached mutation survives.",
    source := "base/multidimensional.jl:1154", status := .todo, prop := ``ParentMatchDenseObservations, thm := none,
    notes := "Registers the already faithful Models1Group6.parentsMatchDenseRaw without modifying it; own narrow helper invariant over all runtime operations, not a callee law." },
  { id := "multidimensional-strided-parent-match-observations", juliaFile := "base/multidimensional.jl", juliaFns := ["_parentsmatch(A::StridedArray, B::StridedArray)"],
    statement := "Strided parent matching observes left/right element sizes, then pointers, then strides in order, with exact operands and short circuiting. Final non-Bool equality returns, first errors and shared mutations are retained; shape is never read.",
    source := "base/multidimensional.jl:1155", status := .todo, prop := ``ParentMatchStridedObservations, thm := none,
    notes := "Registers the already faithful Models1Group6.parentsMatchStridedRaw; the more-specific DenseArray method remains its separate existing model." }
]
end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies

local instance precheckedObservationError {Extra S : Type} :
    MonadExceptOf Error (ConstructorObservationM Extra S) := constructorObservationError

/-- Mathematical support of the installed concrete range representation. -/
def uncolonRangeContains (range : JuliaLean.base.indices.BaseRange) (value : Int) : Prop :=
  match range with
  | .oneTo stop => 1 ≤ value ∧ value ≤ stop.val
  | .unitRange start stop => start.val ≤ value ∧ value ≤ stop.val

/-- Narrow invariant for the existing internal helper: missing axes have
precisely the singleton mathematical support {1}. It does not compare the
helper with a duplicate constructor body.
Source: base/multidimensional.jl:955. -/
def UncolonEmptySupport : Prop :=
  ∀ value : Int,
    uncolonRangeContains Models1Group6.uncolonEmpty.indices value ↔ value = 1

theorem UncolonEmptySupport_proven : UncolonEmptySupport := by
  intro value
  simp only [uncolonRangeContains, Models1Group6.uncolonEmpty,
    JuliaLean.base.multidimensional.uncolonEmpty]
  rw [int_one]
  omega

structure UncolonEvent (Extra Head Output : Type) where
  head : Head
  result : Except (Sum Error Extra) Output

def observeUncolonOps {Extra S Head Output : Type}
    (ops : UncolonTupleOps (ConstructorObservationM Extra S) Head Output) :
    UncolonTupleOps
      (ConstructorObservationM Extra (S × List (S × S × UncolonEvent Extra Head Output)))
      Head Output where
  slice := fun head => observeConstructorAction (ops.slice head) (fun result => ⟨head, result⟩)

/-- Only the first tuple field can reach Slice dispatch, once, unchanged.
Its result/error and mutations survive. An empty direct generic body throws
BoundsError without invoking any constructor or changing state. The separate
normal empty-tuple overload is covered by UncolonEmptySupport.
Source: base/multidimensional.jl:955-956. -/
def UncolonTupleObservations : Prop :=
  ∀ (Extra S Head Output : Type)
    (ops : UncolonTupleOps (ConstructorObservationM Extra S) Head Output)
    (fields : List Head) (state : S), TupleArity fields →
    match (uncolonTupleGeneric (observeUncolonOps ops) fields).run (state, []) with
    | none => fields ≠ []
    | some (result, (final, records)) =>
        match fields with
        | [] => result = .error (.inl .boundsError) ∧ final = state ∧ records = []
        | head :: _ => records = [(state, final, ⟨head, result⟩)]

theorem uncolonTupleObservations_proven :
    Models2Group3.UncolonTupleObservations := by
  intro Extra S Head Output ops fields state _
  cases fields with
  | nil =>
      unfold Models2Group3.uncolonTupleGeneric
      rw [getindexInt_nil]
      exact ⟨rfl, rfl, rfl⟩
  | cons head tail =>
      unfold Models2Group3.uncolonTupleGeneric
      rw [getindexInt_one]
      change match (Models2Group3.observeConstructorAction (ops.slice head)
          (fun result => Models2Group3.UncolonEvent.mk head result)).run (state, []) with
        | none => head :: tail ≠ []
        | some (result, (final, records)) =>
            records = [(state, final, Models2Group3.UncolonEvent.mk head result)]
      unfold Models2Group3.observeConstructorAction
      simp only [ExceptT.run_mk, List.nil_append]
      cases (ops.slice head).run state with
      | none => exact List.cons_ne_nil head tail
      | some _ => rfl

inductive PrecheckedIterationEvent (E Iterator State First Next : Type) where
  | first (checked : Bool) (iterator : Iterator) (result : Except E First)
  | next (checked : Bool) (iterator : Iterator) (state : State) (result : Except E Next)

def observePrecheckedIterationOps {E World Iterator State First Next : Type}
    (ops : PrecheckedIterationOps (DimensionObservationM E World) Iterator State First Next) :
    PrecheckedIterationOps
      (DimensionObservationM E
        (World × List (World × World × PrecheckedIterationEvent E Iterator State First Next)))
      Iterator State First Next where
  first := fun checked iterator =>
    observeDimensionAction (ops.first checked iterator) (.first checked iterator)
  next := fun checked iterator state =>
    observeDimensionAction (ops.next checked iterator state) (.next checked iterator state)

/-- The fallback never normalizes a caller state or asserts the iterate
return shape. Each call preserves original identities, propagated bounds
context, raw result/error and mutation, including arbitrary custom protocols.
Source: base/multidimensional.jl:964-965. -/
def PrecheckedIterationObservations : Prop :=
  ∀ (E World Iterator State First Next : Type)
    (ops : PrecheckedIterationOps (DimensionObservationM E World) Iterator State First Next)
    (checked : Bool) (iterator : Iterator) (state : State) (world : World),
    (match (precheckedFirstGeneric (observePrecheckedIterationOps ops) checked iterator).run (world, []) with
     | none => True
     | some (result, (final, records)) => records = [(world, final, .first checked iterator result)]) ∧
    (match (precheckedNextGeneric (observePrecheckedIterationOps ops) checked iterator state).run (world, []) with
     | none => True
     | some (result, (final, records)) => records = [(world, final, .next checked iterator state result)])

theorem precheckedIterationObservations_proven :
    Models2Group3.PrecheckedIterationObservations := by
  intro E World Iterator State First Next ops checked iterator state world
  unfold Models2Group3.precheckedFirstGeneric Models2Group3.precheckedNextGeneric
    Models2Group3.observePrecheckedIterationOps Models2Group3.observeDimensionAction
  simp only [ExceptT.run_mk, List.nil_append]
  constructor
  · cases (ops.first checked iterator).run world with
    | none => trivial
    | some _ => rfl
  · cases (ops.next checked iterator state).run world with
    | none => trivial
    | some _ => rfl

/-- Relational concatenation of two completed observation segments. A first
failure leaves no second segment; successful first effects feed the second.
The component relation describes actual observations, not a callee law. -/
def PrecheckedTwoReads {E S Event Value : Type}
    (one : S → Except E Value → S → List (S × S × Event) → Prop) (initial : S)
    (outcome : Option (Except E (Value × Value) × (S × List (S × S × Event)))) : Prop :=
  match outcome with
  | none => True
  | some (result, (final, records)) =>
      match result with
      | .ok (value, state) =>
          ∃ middle firstRecords secondRecords,
            records = firstRecords ++ secondRecords ∧
            one initial (.ok value) middle firstRecords ∧
            one middle (.ok state) final secondRecords
      | .error error =>
          one initial (.error error) final records ∨
          ∃ value middle firstRecords secondRecords,
            records = firstRecords ++ secondRecords ∧
            one initial (.ok value) middle firstRecords ∧
            one middle (.error error) final secondRecords


theorem precheckedTwoReads_step {E S Event Value : Type}
    (one : S → Except E Value → S → List (S × S × Event) → Prop)
    (obs : Models2Group3.DimensionObservationM E (S × List (S × S × Event)) Value)
    (happ : ∀ s evs, obs.run (s, evs) =
      match obs.run (s, []) with
      | none => none
      | some (res, (s', recs)) => some (res, (s', evs ++ recs)))
    (hone : ∀ s res s' recs, obs.run (s, []) = some (res, (s', recs)) → one s res s' recs)
    (state : S) :
    Models2Group3.PrecheckedTwoReads one state
      ((do let v ← obs; let st ← obs; return (v, st)).run (state, [])) := by
  have hbind : ((do let v ← obs; let st ← obs; return (v, st)).run (state, [])) =
      match obs.run (state, []) with
      | none => none
      | some (.error e, s1) => some (.error e, s1)
      | some (.ok v, s1) =>
          match obs.run s1 with
          | none => none
          | some (.error e, s2) => some (.error e, s2)
          | some (.ok st, s2) => some (.ok (v, st), s2) := by
    simp only [ExceptT.run, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
      StateT.bind, Option.bind, Pure.pure, ExceptT.pure, StateT.pure]
    cases obs (state, []) with
    | none => rfl
    | some p1 =>
        rcases p1 with ⟨r1, s1, recs1⟩
        cases r1 with
        | error _ => rfl
        | ok _ =>
            simp only [StateT.bind, Option.bind, ExceptT.bindCont, StateT.pure]
            cases obs (s1, recs1) with
            | none => rfl
            | some p2 => rcases p2 with ⟨r2, s2, recs2⟩; cases r2 <;> rfl
  unfold Models2Group3.PrecheckedTwoReads
  rw [hbind]
  cases h1 : obs.run (state, []) with
  | none => trivial
  | some p1 =>
      rcases p1 with ⟨r1, s1, recs1⟩
      cases r1 with
      | error e => exact Or.inl (hone state (.error e) s1 recs1 h1)
      | ok v =>
          dsimp only
          rw [happ s1 recs1]
          cases h2 : obs.run (s1, []) with
          | none => trivial
          | some p2 =>
              rcases p2 with ⟨r2, s2, recs2⟩
              cases r2 with
              | error e =>
                  exact Or.inr ⟨v, s1, recs1, recs2, rfl,
                    hone state (.ok v) s1 recs1 h1,
                    hone s1 (.error e) s2 recs2 h2⟩
              | ok st =>
                  exact ⟨s1, recs1, recs2, rfl,
                    hone state (.ok v) s1 recs1 h1,
                    hone s1 (.ok st) s2 recs2 h2⟩

structure PrecheckedUnitFirstEvent (E Range Value : Type) where
  range : Range
  result : Except E Value

def observePrecheckedUnitFirstOps {E S Range Value : Type}
    (ops : PrecheckedUnitFirstOps (DimensionObservationM E S) Range Value) :
    PrecheckedUnitFirstOps
      (DimensionObservationM E (S × List (S × S × PrecheckedUnitFirstEvent E Range Value)))
      Range Value where
  first := fun range => observeDimensionAction (ops.first range) (fun result => ⟨range, result⟩)

/-- Two separately reached first calls use the same original range. Values
need not agree: each result occupies its own tuple position, and the second
call sees all first-call mutations. A failure stops exactly its suffix.
Source: base/multidimensional.jl:967. -/
def PrecheckedUnitFirstObservations : Prop :=
  ∀ (E S Range Value : Type)
    (ops : PrecheckedUnitFirstOps (DimensionObservationM E S) Range Value)
    (range : Range) (state : S),
    PrecheckedTwoReads
      (fun before reply after records => records = [(before, after, ⟨range, reply⟩)]) state
      ((precheckedUnitFirstGeneric (observePrecheckedUnitFirstOps ops) range).run (state, []))

theorem precheckedUnitFirstObservations_proven :
    Models2Group3.PrecheckedUnitFirstObservations := by
  intro E S Range Value ops range state
  exact precheckedTwoReads_step
    (fun before reply after records => records = [(before, after, ⟨range, reply⟩)])
    ((Models2Group3.observePrecheckedUnitFirstOps ops).first range)
    (by intro s evs
        unfold Models2Group3.observePrecheckedUnitFirstOps
        dsimp only
        rw [observeDimensionAction_run, observeDimensionAction_run]
        cases (ops.first range).run s <;> rfl)
    (by intro s res s' recs h
        unfold Models2Group3.observePrecheckedUnitFirstOps at h
        dsimp only at h
        rw [observeDimensionAction_run] at h
        cases hf : (ops.first range).run s with
        | none => rw [hf] at h; cases h
        | some p =>
            rw [hf] at h
            injection h with h; injection h with hr h2; injection h2 with hs h3
            exact hr ▸ hs ▸ h3.symm)
    state

inductive PrecheckedUnitNextEvent (E Range State Target Step SumValue Value : Type) where
  | eltype (range : Range) (result : Except E Target)
  | step (range : Range) (result : Except E Step)
  | add (state : State) (stride : Step) (result : Except E SumValue)
  | convert (target : Target) (sum : SumValue) (result : Except E Value)

def precheckedUnitNextPhase {E Range State Target Step SumValue Value : Type} :
    PrecheckedUnitNextEvent E Range State Target Step SumValue Value → Nat
  | .eltype _ _ => 0
  | .step _ _ => 1
  | .add _ _ _ => 2
  | .convert _ _ _ => 3

def precheckedUnitNextError {E Range State Target Step SumValue Value : Type} :
    PrecheckedUnitNextEvent E Range State Target Step SumValue Value → Option E
  | .eltype _ (.error error) => some error
  | .step _ (.error error) => some error
  | .add _ _ (.error error) => some error
  | .convert _ _ (.error error) => some error
  | _ => none

def observePrecheckedUnitNextOps {E World Range State Target Step SumValue Value : Type}
    (ops : PrecheckedUnitNextOps (DimensionObservationM E World) Range State Target Step SumValue Value) :
    PrecheckedUnitNextOps
      (DimensionObservationM E
        (World × List (World × World × PrecheckedUnitNextEvent E Range State Target Step SumValue Value)))
      Range State Target Step SumValue Value where
  eltype := fun range => observeDimensionAction (ops.eltype range) (.eltype range)
  step := fun range => observeDimensionAction (ops.step range) (.step range)
  add := fun state stride => observeDimensionAction (ops.add state stride) (.add state stride)
  convert := fun target sum => observeDimensionAction (ops.convert target sum) (.convert target sum)

def PrecheckedUnitNextArguments {E Range State Target Step SumValue Value : Type}
    (range : Range) (state : State)
    (events : List (PrecheckedUnitNextEvent E Range State Target Step SumValue Value)) : Prop :=
  ∀ event ∈ events, match event with
    | .eltype actual _ | .step actual _ => actual = range
    | .add actual stride _ => actual = state ∧ .step range (.ok stride) ∈ events
    | .convert target sum _ =>
        .eltype range (.ok target) ∈ events ∧
        ∃ stride, .add state stride (.ok sum) ∈ events

/-- Element type is observed before step and addition. Conversion receives
exactly those actual type and arithmetic results, and its one returned object
occupies both output positions. No state-membership, numeric or conversion law
is assumed, and all reached exceptions retain preceding mutations.
Source: base/multidimensional.jl:968-971. -/
def PrecheckedUnitNextObservations : Prop :=
  ∀ (E World Range State Target Step SumValue Value : Type)
    (ops : PrecheckedUnitNextOps (DimensionObservationM E World) Range State Target Step SumValue Value)
    (range : Range) (state : State) (world : World),
    match (precheckedUnitNextGeneric (observePrecheckedUnitNextOps ops) range state).run (world, []) with
    | none => True
    | some (result, (final, records)) =>
        let events := records.map (fun record => record.2.2)
        let phases := events.map precheckedUnitNextPhase
        DimensionStateThread world final records ∧
        PrecheckedUnitNextArguments range state events ∧
        (∃ suffix, phases ++ suffix = [0, 1, 2, 3]) ∧
        (∀ (k : Nat) event, events[k]? = some event → ∀ error,
          precheckedUnitNextError event = some error →
            k + 1 = events.length ∧ result = .error error) ∧
        match result with
        | .ok (value, nextState) =>
            phases = [0, 1, 2, 3] ∧ nextState = value ∧
            ∃ target sum, .convert target sum (.ok value) ∈ events
        | .error error =>
            ∃ event, events.getLast? = some event ∧ precheckedUnitNextError event = some error

inductive PrecheckedLinearFirstEvent (E Range Axis Value : Type) where
  | selected (ranges : List Range) (result : Except E (Sum I64 Value))
  | axes1 (range : Range) (result : Except E Axis)
  | firstAxis (axis : Axis) (result : Except E Value)

def observePrecheckedLinearFirstOps {E S Range Axis Value : Type}
    (ops : PrecheckedLinearFirstOps (DimensionObservationM E S) Range Axis Value) :
    PrecheckedLinearFirstOps
      (DimensionObservationM E
        (S × List (S × S × PrecheckedLinearFirstEvent E Range Axis Value)))
      Range Axis Value where
  axes1 := fun range => observeDimensionAction (ops.axes1 range) (.axes1 range)
  firstAxis := fun axis => observeDimensionAction (ops.firstAxis axis) (.firstAxis axis)
  selected := fun ranges => (ops.selected ranges).map fun action =>
    observeDimensionAction action (.selected ranges)

/-- A rank-one default origin is the actual first of the actual observed
axis. Other default ranks have native origin one and no axis observations;
a genuinely selected overload remains one atomic original-region call. -/
def PrecheckedLinearFirstObservation {E S Range Axis Value : Type}
    (ops : PrecheckedLinearFirstOps (DimensionObservationM E S) Range Axis Value)
    (ranges : List Range) (initial : S) (result : Except E (Sum I64 Value)) (final : S)
    (records : List (S × S × PrecheckedLinearFirstEvent E Range Axis Value)) : Prop :=
  if ranges ≠ [] ∧ (ops.selected ranges).isSome then
    records = [(initial, final, .selected ranges result)]
  else match ranges with
    | [range] =>
        (∃ axis middle reply,
          records = [(initial, middle, .axes1 range (.ok axis)),
            (middle, final, .firstAxis axis reply)] ∧
          result = reply.map (Sum.inr : Value → Sum I64 Value)) ∨
        (∃ error, result = .error error ∧
          records = [(initial, final, .axes1 range (.error error))])
    | _ => result = .ok (.inl (int 1)) ∧ final = initial ∧ records = []

/-- Two complete LinearIndices origin evaluations retain distinct state
transitions and actual results. Default rank zero and ranks above one have
origin one; rank one preserves offset and nonstandard axis results. No first
or axes law is imposed on open calls, and any first invocation failure stops
the second. Source: base/multidimensional.jl:972; base/indices.jl:526-527. -/
def PrecheckedLinearFirstObservations : Prop :=
  ∀ (E S Range Axis Value : Type)
    (ops : PrecheckedLinearFirstOps (DimensionObservationM E S) Range Axis Value)
    (ranges : List Range) (state : S), TupleArity ranges →
    PrecheckedTwoReads (PrecheckedLinearFirstObservation ops ranges) state
      ((precheckedLinearFirstGeneric (observePrecheckedLinearFirstOps ops) ranges).run (state, []))

theorem precheckedLinearFirstObservations_proven :
    Models2Group3.PrecheckedLinearFirstObservations := by
  intro E S Range Axis Value ops ranges state _
  exact precheckedTwoReads_step
    (Models2Group3.PrecheckedLinearFirstObservation ops ranges)
    (Models2Group3.precheckedLinearFirstValue (Models2Group3.observePrecheckedLinearFirstOps ops) ranges)
    (by intro s evs
        unfold Models2Group3.precheckedLinearFirstValue Models2Group3.observePrecheckedLinearFirstOps
        cases he : ranges.isEmpty with
        | true => simp [he, Pure.pure, ExceptT.pure, StateT.pure]
        | false =>
            simp only [he, Bool.false_eq_true, ↓reduceIte]
            cases hsel : ops.selected ranges with
            | some action =>
                simp only [Option.map, observeDimensionAction_run]
                cases action.run s <;> rfl
            | none =>
                simp only [Option.map]
                cases ranges with
                | nil => cases he
                | cons r rs =>
                    cases rs with
                    | nil =>
                        dsimp only
                        rw [observeDimensionAction_bind_run, observeDimensionAction_bind_run]
                        cases (ops.axes1 r).run s with
                        | none => rfl
                        | some p1 =>
                            rcases p1 with ⟨r1, s1⟩
                            cases r1 with
                            | error e => rfl
                            | ok ax =>
                                dsimp only
                                rw [observeDimensionAction_bind_run, observeDimensionAction_bind_run]
                                cases (ops.firstAxis ax).run s1 with
                                | none => rfl
                                | some p2 =>
                                    rcases p2 with ⟨r2, s2⟩
                                    cases r2 <;> simp [Pure.pure, ExceptT.pure, StateT.pure, List.append_assoc]
                    | cons r2 rs2 =>
                        simp [Pure.pure, ExceptT.pure, StateT.pure])
    (by intro s res s' recs h
        unfold Models2Group3.precheckedLinearFirstValue Models2Group3.observePrecheckedLinearFirstOps at h
        unfold Models2Group3.PrecheckedLinearFirstObservation
        cases ranges with
        | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte, ne_eq, not_true_eq_false, false_and,
              Pure.pure, ExceptT.pure, StateT.pure, ExceptT.run_mk, StateT.run] at h ⊢
            injection h with h; injection h with hr h2; injection h2 with hs h3
            exact ⟨hr.symm, hs.symm, h3.symm⟩
        | cons r rs =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, ne_eq, List.cons_ne_nil,
              not_false_eq_true, true_and] at h ⊢
            cases hsel : ops.selected (r :: rs) with
            | some action =>
                simp only [hsel, Option.map, Option.isSome_some, ↓reduceIte, observeDimensionAction_run] at h ⊢
                cases ha : action.run s with
                | none => rw [ha] at h; cases h
                | some p =>
                    rw [ha] at h
                    injection h with h; injection h with hr h2; injection h2 with hs h3
                    exact hr ▸ hs ▸ h3.symm
            | none =>
                simp only [hsel, Option.map, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases rs with
                | nil =>
                    dsimp only at h ⊢
                    rw [observeDimensionAction_bind_run] at h
                    cases hax : (ops.axes1 r).run s with
                    | none => rw [hax] at h; cases h
                    | some p1 =>
                        rcases p1 with ⟨r1, s1⟩
                        rw [hax] at h
                        cases r1 with
                        | error e =>
                            injection h with h; injection h with hr h2; injection h2 with hs h3
                            exact Or.inr ⟨e, hr.symm, hs.symm ▸ h3.symm⟩
                        | ok ax =>
                            dsimp only at h
                            rw [observeDimensionAction_bind_run] at h
                            cases hf : (ops.firstAxis ax).run s1 with
                            | none => rw [hf] at h; cases h
                            | some p2 =>
                                rcases p2 with ⟨r2, s2⟩
                                rw [hf] at h
                                cases r2 with
                                | error e2 =>
                                    injection h with h; injection h with hr h2; injection h2 with hs h3
                                    exact Or.inl ⟨ax, s1, .error e2, hs ▸ h3.symm, hr.symm⟩
                                | ok v2 =>
                                    simp only [Pure.pure, ExceptT.pure, StateT.pure, ExceptT.run_mk, StateT.run] at h
                                    injection h with h; injection h with hr h2; injection h2 with hs h3
                                    exact Or.inl ⟨ax, s1, .ok v2, hs ▸ h3.symm, hr.symm⟩
                | cons r2 rs2 =>
                    simp only [Pure.pure, ExceptT.pure, StateT.pure, ExceptT.run_mk, StateT.run] at h ⊢
                    injection h with h; injection h with hr h2; injection h2 with hs h3
                    exact ⟨hr.symm, hs.symm, h3.symm⟩)
    state

structure PrecheckedLinearNextEvent (E State Value : Type) where
  state : State
  one : I64
  result : Except E Value

def observePrecheckedLinearNextOps {E World State Value : Type}
    (ops : PrecheckedLinearNextOps (DimensionObservationM E World) State Value) :
    PrecheckedLinearNextOps
      (DimensionObservationM E
        (World × List (World × World × PrecheckedLinearNextEvent E State Value))) State Value where
  add := fun state one => observeDimensionAction (ops.add state one) (fun result => ⟨state, one, result⟩)

/-- The unchanged caller state and native literal one reach one addition.
Its actual result object is returned twice, without conversion or an iterator
query. Replacing the stored axis tuple cannot affect the observed execution.
Source: base/multidimensional.jl:973-976. -/
def PrecheckedLinearNextObservations : Prop :=
  ∀ (E World Range State Value : Type)
    (ops : PrecheckedLinearNextOps (DimensionObservationM E World) State Value)
    (ranges replacement : List Range) (state : State) (world : World),
    TupleArity ranges → TupleArity replacement →
    let observed := observePrecheckedLinearNextOps ops
    let outcome := (precheckedLinearNextGeneric observed ranges state).run (world, [])
    outcome = (precheckedLinearNextGeneric observed replacement state).run (world, []) ∧
    match outcome with
    | none => True
    | some (result, (final, records)) =>
        ∃ reply : Except E Value,
          records = [(world, final, ⟨state, int 1, reply⟩)] ∧
          match reply with
          | .ok value => result = .ok (value, value)
          | .error error => result = .error error

theorem precheckedLinearNextObservations_proven :
    Models2Group3.PrecheckedLinearNextObservations := by
  intro E World Range State Value ops ranges replacement state world _ _
  refine ⟨rfl, ?_⟩
  unfold Models2Group3.precheckedLinearNextGeneric Models2Group3.observePrecheckedLinearNextOps
  dsimp only
  rw [observeDimensionAction_bind_run]
  cases (ops.add state (int 1)).run world with
  | none => trivial
  | some p =>
      rcases p with ⟨res, final⟩
      cases res with
      | ok v => exact ⟨.ok v, rfl, rfl⟩
      | error e => exact ⟨.error e, rfl, rfl⟩

inductive PrecheckedCartesianFirstEvent (Extra Range Field Other Value : Type) where
  | selected (ranges : List Range) (result : Except (Sum Error Extra) (Sum CI Value))
  | defaultFirst (event : MapConstructionEvent Extra Range Field Other (Sum CI Value))

abbrev PrecheckedCartesianFirstRecord (Extra S Range Field Other Value : Type) :=
  S × S × PrecheckedCartesianFirstEvent Extra Range Field Other Value

def liftPrecheckedCartesianFirst {Extra S Range Field Other Value A : Type}
    (action : ConstructorObservationM Extra
      (S × List (S × S × MapConstructionEvent Extra Range Field Other (Sum CI Value))) A) :
    ConstructorObservationM Extra
      (S × List (PrecheckedCartesianFirstRecord Extra S Range Field Other Value)) A :=
  ExceptT.mk fun (state, records) =>
    match action.run (state, []) with
    | none => none
    | some (result, (final, nested)) =>
        some (result, (final, records ++ nested.map fun record =>
          (record.1, record.2.1, PrecheckedCartesianFirstEvent.defaultFirst record.2.2)))

def observePrecheckedCartesianFirstOps {Extra S Range Field Other Value : Type}
    (ops : PrecheckedCartesianFirstOps (ConstructorObservationM Extra S) Range Field Other Value) :
    PrecheckedCartesianFirstOps
      (ConstructorObservationM Extra
        (S × List (PrecheckedCartesianFirstRecord Extra S Range Field Other Value)))
      Range Field Other Value where
  defaultFirst :=
    let observed := observeMappedConstructorOps ops.defaultFirst
    { mapping := {
        element := fun range => liftPrecheckedCartesianFirst (observed.mapping.element range)
        selected := fun _ ranges =>
          (observed.mapping.selected observed.mapping.element ranges).map liftPrecheckedCartesianFirst
        applyIterateOther := fun head tail =>
          liftPrecheckedCartesianFirst (observed.mapping.applyIterateOther head tail) }
      tupleConstructor := fun fields => liftPrecheckedCartesianFirst (observed.tupleConstructor fields)
      otherConstructor := fun value => liftPrecheckedCartesianFirst (observed.otherConstructor value) }
  selected := fun ranges => (ops.selected ranges).map fun action =>
    observeConstructorAction action (.selected ranges)

/-- The default first trace conserves the actual mapped fields and completed
constructor result. An actual selected overload preserves its original
receiver and raw answer. No first-result or construction law is supplied. -/
def PrecheckedCartesianFirstObservation {Extra S Range Field Other Value : Type}
    (ops : PrecheckedCartesianFirstOps (ConstructorObservationM Extra S) Range Field Other Value)
    (ranges : List Range) (initial : S)
    (result : Except (Sum Error Extra) (Sum CI Value)) (final : S)
    (records : List (PrecheckedCartesianFirstRecord Extra S Range Field Other Value)) : Prop :=
  if ranges ≠ [] ∧ (ops.selected ranges).isSome then
    records = [(initial, final, .selected ranges result)]
  else
    ∃ nested : List (S × S × MapConstructionEvent Extra Range Field Other (Sum CI Value)),
      records = nested.map (fun record =>
        (record.1, record.2.1, PrecheckedCartesianFirstEvent.defaultFirst record.2.2)) ∧
      MapConstructionObservation ranges (.inl []) initial (some (result, (final, nested)))

/-- Both Cartesian first computations complete independently in source order.
Each actual map/constructor or selected-first trace retains its raw result,
errors and mutations; the second invocation is absent after first failure.
Rank zero remains the closed empty CartesianIndex construction. All stored
range subtypes, selected maps, malformed map results and custom constructors
are covered, with only actual tuple arity assumed.
Source: base/multidimensional.jl:493,977. -/
def PrecheckedCartesianFirstObservations : Prop :=
  ∀ (Extra S Range Field Other Value : Type)
    (ops : PrecheckedCartesianFirstOps (ConstructorObservationM Extra S) Range Field Other Value)
    (ranges : List Range) (state : S), TupleArity ranges →
    PrecheckedTwoReads (PrecheckedCartesianFirstObservation ops ranges) state
      ((precheckedCartesianFirstGeneric (observePrecheckedCartesianFirstOps ops) ranges).run (state, []))

inductive PrecheckedSpecialFirstEvent (E Parameter Range Field Value : Type) where
  | selected (parameter : Parameter) (range : Range) (result : Except E Value)
  | firstRange (range : Range) (result : Except E Field)
  | construct (parameter : Parameter) (one : I64) (field : Field) (result : Except E Value)

def observePrecheckedSpecialFirstOps {E S Parameter Range Field Value : Type}
    (ops : PrecheckedSpecialFirstOps (DimensionObservationM E S) Parameter Range Field Value) :
    PrecheckedSpecialFirstOps
      (DimensionObservationM E
        (S × List (S × S × PrecheckedSpecialFirstEvent E Parameter Range Field Value)))
      Parameter Range Field Value where
  firstRange := fun range => observeDimensionAction (ops.firstRange range) (.firstRange range)
  construct := fun parameter one field =>
    observeDimensionAction (ops.construct parameter one field) (.construct parameter one field)
  selected := fun parameter range => (ops.selected parameter range).map fun action =>
    observeDimensionAction action (.selected parameter range)

def PrecheckedSpecialFirstObservation {E S Parameter Range Field Value : Type}
    (ops : PrecheckedSpecialFirstOps (DimensionObservationM E S) Parameter Range Field Value)
    (parameter : Parameter) (range : Range) (initial : S) (result : Except E Value) (final : S)
    (records : List (S × S × PrecheckedSpecialFirstEvent E Parameter Range Field Value)) : Prop :=
  if (ops.selected parameter range).isSome then
    records = [(initial, final, .selected parameter range result)]
  else
    (∃ field middle,
      records = [(initial, middle, .firstRange range (.ok field)),
        (middle, final, .construct parameter (int 1) field result)]) ∨
    (∃ error, result = .error error ∧
      records = [(initial, final, .firstRange range (.error error))])

/-- The fixed first coordinate is native one, and the actual observed
indices2 first value is the second constructor argument. Both complete first
computations occur separately; their results and mutations need not agree.
The original type parameter is retained without any positive-K restriction,
and every reached error suppresses only its remaining suffix.
Source: base/multidimensional.jl:982; base/reinterpretarray.jl:301. -/
def PrecheckedSpecialFirstObservations : Prop :=
  ∀ (E S Parameter Range Field Value : Type)
    (ops : PrecheckedSpecialFirstOps (DimensionObservationM E S) Parameter Range Field Value)
    (parameter : Parameter) (range : Range) (state : S),
    PrecheckedTwoReads (PrecheckedSpecialFirstObservation ops parameter range) state
      ((precheckedSpecialFirstGeneric (observePrecheckedSpecialFirstOps ops) parameter range).run (state, []))

theorem precheckedSpecialFirstObservations_proven :
    Models2Group3.PrecheckedSpecialFirstObservations := by
  intro E S Parameter Range Field Value ops parameter range state
  exact precheckedTwoReads_step
    (Models2Group3.PrecheckedSpecialFirstObservation ops parameter range)
    (Models2Group3.precheckedSpecialFirstValue (Models2Group3.observePrecheckedSpecialFirstOps ops) parameter range)
    (by intro s evs
        unfold Models2Group3.precheckedSpecialFirstValue Models2Group3.observePrecheckedSpecialFirstOps
        cases hsel : ops.selected parameter range with
        | some action =>
            simp only [hsel, Option.map, observeDimensionAction_run]
            cases action.run s <;> rfl
        | none =>
            simp only [hsel, Option.map]
            rw [observeDimensionAction_bind_run, observeDimensionAction_bind_run]
            cases (ops.firstRange range).run s with
            | none => rfl
            | some p1 =>
                rcases p1 with ⟨r1, s1⟩
                cases r1 with
                | error e => rfl
                | ok f =>
                    dsimp only
                    rw [observeDimensionAction_run, observeDimensionAction_run]
                    cases (ops.construct parameter (int 1) f).run s1 <;> simp [List.append_assoc])
    (by intro s res s' recs h
        unfold Models2Group3.precheckedSpecialFirstValue Models2Group3.observePrecheckedSpecialFirstOps at h
        unfold Models2Group3.PrecheckedSpecialFirstObservation
        cases hsel : ops.selected parameter range with
        | some action =>
            simp only [hsel, Option.map, Option.isSome_some, ↓reduceIte, observeDimensionAction_run] at h ⊢
            cases ha : action.run s with
            | none => rw [ha] at h; cases h
            | some p =>
                rw [ha] at h
                injection h with h; injection h with hr h2; injection h2 with hs h3
                exact hr ▸ hs ▸ h3.symm
        | none =>
            simp only [hsel, Option.map, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h ⊢
            rw [observeDimensionAction_bind_run] at h
            cases hf : (ops.firstRange range).run s with
            | none => rw [hf] at h; cases h
            | some p1 =>
                rcases p1 with ⟨r1, s1⟩
                rw [hf] at h
                cases r1 with
                | error e =>
                    injection h with h; injection h with hr h2; injection h2 with hs h3
                    exact Or.inr ⟨e, hr.symm, hs.symm ▸ h3.symm⟩
                | ok f =>
                    dsimp only at h
                    rw [observeDimensionAction_run] at h
                    cases hc : (ops.construct parameter (int 1) f).run s1 with
                    | none => rw [hc] at h; cases h
                    | some p2 =>
                        rw [hc] at h
                        injection h with h; injection h with hr h2; injection h2 with hs h3
                        exact Or.inl ⟨f, s1, hr ▸ hs ▸ h3.symm⟩)
    state

inductive PrecheckedSpecialNextEvent (Extra Parameter State I J Other NextI NextJ Value : Type) where
  | getI (state : State) (result : Except (Sum Error Extra) I)
  | getJ (state : State) (result : Except (Sum Error Extra) J)
  | less (i : I) (parameter : Parameter) (result : Except (Sum Error Extra) (Sum Bool Other))
  | addI (i : I) (one : I64) (result : Except (Sum Error Extra) NextI)
  | left (parameter : Parameter) (i : NextI) (j : J) (result : Except (Sum Error Extra) Value)
  | addJ (j : J) (one : I64) (result : Except (Sum Error Extra) NextJ)
  | right (parameter : Parameter) (one : I64) (j : NextJ) (result : Except (Sum Error Extra) Value)

def precheckedSpecialNextPhase {Extra Parameter State I J Other NextI NextJ Value : Type} :
    PrecheckedSpecialNextEvent Extra Parameter State I J Other NextI NextJ Value → Nat
  | .getI _ _ => 0
  | .getJ _ _ => 1
  | .less _ _ _ => 2
  | .addI _ _ _ => 3
  | .left _ _ _ _ => 4
  | .addJ _ _ _ => 5
  | .right _ _ _ _ => 6

def precheckedSpecialNextError {Extra Parameter State I J Other NextI NextJ Value : Type} :
    PrecheckedSpecialNextEvent Extra Parameter State I J Other NextI NextJ Value → Option (Sum Error Extra)
  | .getI _ (.error error) => some error
  | .getJ _ (.error error) => some error
  | .less _ _ (.error error) => some error
  | .addI _ _ (.error error) => some error
  | .left _ _ _ (.error error) => some error
  | .addJ _ _ (.error error) => some error
  | .right _ _ _ (.error error) => some error
  | _ => none

def observePrecheckedSpecialNextOps {Extra World Parameter State I J Other NextI NextJ Value : Type}
    (ops : PrecheckedSpecialNextOps (ConstructorObservationM Extra World)
      Parameter State I J Other NextI NextJ Value) :
    PrecheckedSpecialNextOps
      (ConstructorObservationM Extra
        (World × List (World × World ×
          PrecheckedSpecialNextEvent Extra Parameter State I J Other NextI NextJ Value)))
      Parameter State I J Other NextI NextJ Value where
  getI := fun state => observeConstructorAction (ops.getI state) (.getI state)
  getJ := fun state => observeConstructorAction (ops.getJ state) (.getJ state)
  less := fun i parameter => observeConstructorAction (ops.less i parameter) (.less i parameter)
  addI := fun i one => observeConstructorAction (ops.addI i one) (.addI i one)
  addJ := fun j one => observeConstructorAction (ops.addJ j one) (.addJ j one)
  constructLeft := fun parameter i j =>
    observeConstructorAction (ops.constructLeft parameter i j) (.left parameter i j)
  constructRight := fun parameter one j =>
    observeConstructorAction (ops.constructRight parameter one j) (.right parameter one j)

def PrecheckedSpecialNextArguments {Extra Parameter State I J Other NextI NextJ Value : Type}
    (parameter : Parameter) (state : State)
    (events : List (PrecheckedSpecialNextEvent Extra Parameter State I J Other NextI NextJ Value)) : Prop :=
  ∀ event ∈ events, match event with
    | .getI actual _ | .getJ actual _ => actual = state
    | .less i actual _ => actual = parameter ∧ .getI state (.ok i) ∈ events
    | .addI i one _ =>
        one.val = 1 ∧ .less i parameter (.ok (.inl true)) ∈ events
    | .addJ j one _ =>
        one.val = 1 ∧ .getJ state (.ok j) ∈ events ∧
        ∃ i, .less i parameter (.ok (.inl false)) ∈ events
    | .left actual next j _ =>
        actual = parameter ∧ .getJ state (.ok j) ∈ events ∧
        ∃ i one, .addI i one (.ok next) ∈ events
    | .right actual one next _ =>
        actual = parameter ∧ one.val = 1 ∧
        ∃ j increment, .addJ j increment (.ok next) ∈ events

/-- Both state properties are observed before the branch. Exactly one
arithmetic/constructor branch follows the actual Bool comparison; any other
comparison value raises TypeError before arithmetic. The constructor result
is returned twice as the same object, and every source or custom exception
retains all prior mutations. K and caller-state values are unrestricted.
Source: base/multidimensional.jl:983-986. -/
def PrecheckedSpecialNextObservations : Prop :=
  ∀ (Extra World Parameter Range State I J Other NextI NextJ Value : Type)
    (ops : PrecheckedSpecialNextOps (ConstructorObservationM Extra World)
      Parameter State I J Other NextI NextJ Value)
    (parameter : Parameter) (range : Range) (state : State) (world : World),
    match (precheckedSpecialNextGeneric (observePrecheckedSpecialNextOps ops)
        parameter range state).run (world, []) with
    | none => True
    | some (result, (final, records)) =>
        let events := records.map (fun record => record.2.2)
        let phases := events.map precheckedSpecialNextPhase
        ConstructorStateThread world final records ∧
        PrecheckedSpecialNextArguments parameter state events ∧
        ((∃ suffix, phases ++ suffix = [0, 1, 2, 3, 4]) ∨
         (∃ suffix, phases ++ suffix = [0, 1, 2, 5, 6])) ∧
        (∀ (k : Nat) event, events[k]? = some event → ∀ error,
          precheckedSpecialNextError event = some error →
            k + 1 = events.length ∧ result = .error error) ∧
        match result with
        | .ok (value, nextState) =>
            nextState = value ∧
            ((phases = [0, 1, 2, 3, 4] ∧
              ∃ i j, .left parameter i j (.ok value) ∈ events) ∨
             (phases = [0, 1, 2, 5, 6] ∧
              ∃ one j, .right parameter one j (.ok value) ∈ events))
        | .error error =>
            (∃ event, events.getLast? = some event ∧ precheckedSpecialNextError event = some error) ∨
            (error = .inl .typeError ∧ phases = [0, 1, 2] ∧
              ∃ i other, events.getLast? = some (.less i parameter (.ok (.inr other))))

/-- Concrete fallback installs the existing native Tuple iteration model,
including its exact Tuple exception carrier and native state dispatch. -/
def nativePrecheckedTupleOps {Value Other : Type} :
    PrecheckedIterationOps JuliaLean.base.tuple.R
      (Models1Group6.NativeTupleIteration.Fields Value)
      (Models1Group6.NativeTupleIteration.State Other)
      (Option (Value × I64)) (Option (Value × I64)) where
  first := fun _ fields => Models1Group6.NativeTupleIteration.first fields
  next := fun _ fields state => Models1Group6.NativeTupleIteration.next fields state

/-- Native fallback iteration exposes the head or the mathematically indexed
field, preserves its identity, and advances the native state modulo 2^64.
Invalid native positions terminate; a non-Int state retains MethodError and
is never converted. All constructible tuple arities and native state values
are included, under either propagated bounds context.
Source: base/multidimensional.jl:964-965; base/tuple.jl:69-73. -/
def NativePrecheckedTupleCorrect : Prop :=
  ∀ (Value Other : Type) (fields : Models1Group6.NativeTupleIteration.Fields Value)
    (state : Models1Group6.NativeTupleIteration.State Other) (checked : Bool),
    (match precheckedFirstGeneric (nativePrecheckedTupleOps (Other := Other)) checked fields with
     | .ok none => fields.items = []
     | .ok (some (value, next)) => fields.items.head? = some value ∧ next.val = 2
     | .error _ => False) ∧
    (let result := precheckedNextGeneric nativePrecheckedTupleOps checked fields state
     match state with
     | .nonInt _ => result = .error (.julia (.methodError "iterate"))
     | .native index =>
         match result with
         | .ok none => index.val < 1 ∨ (fields.items.length : Int) < index.val
         | .ok (some (value, next)) =>
             ∃ position : Nat, (position : Int) + 1 = index.val ∧
               fields.items[position]? = some value ∧
               (next.val - index.val - 1) % ((2 : Int) ^ 64) = 0
         | .error _ => False)

private theorem idx_toNat_lt {idx : Int} {len : Nat} (hlo : 1 ≤ idx) (hhi : idx ≤ (len : Int)) :
    (idx - 1).toNat < len ∧ ((idx - 1).toNat : Int) + 1 = idx := by omega

private theorem idx_toNat_ge {idx : Int} {len : Nat} (hhi : ¬ idx ≤ (len : Int)) :
    len ≤ (idx - 1).toNat ∧ (len : Int) < idx := by omega

private theorem idx_lt_one {idx : Int} (hlo : ¬ 1 ≤ idx) : idx < 1 := by omega

private theorem tp_iterate_int1 {Value : Type}
    (fields : Models1Group6.NativeTupleIteration.Fields Value) :
    JuliaLean.base.multidimensional.Models1Group6.NativeTupleIteration.iterateInt fields (int 1) =
      .ok (fields.items[0]?.map (fun value => (value, int 2))) := by
  rw [Models1Group6.Topic9.tp_iterate_eq fields (int 1), int_one, add_int1_int1]
  rfl

private theorem mk_first {m : Type → Type} {I S F N : Type}
    (f : Bool → I → m F) (g : Bool → I → S → m N) (b : Bool) (i : I) :
    (PrecheckedIterationOps.mk f g).first b i = f b i := rfl

private theorem precheckedNext_tuple_native_eq {Value Other : Type} (checked : Bool)
    (fields : Models1Group6.NativeTupleIteration.Fields Value) (index : I64) :
    precheckedNextGeneric
      (nativePrecheckedTupleOps (Other := Other)) checked fields (.native index) =
      .ok (if 1 ≤ index.val then
        fields.items[(index.val - 1).toNat]?.map
          (fun value => (value, JuliaLean.base.int.add index (int 1)))
        else none) :=
  Models1Group6.Topic9.tp_iterate_eq fields index

theorem nativePrecheckedTupleCorrect_proven :
    NativePrecheckedTupleCorrect := by
  intro Value Other fields state checked
  refine ⟨?_, ?_⟩
  · rw [precheckedFirstGeneric.eq_def,
      nativePrecheckedTupleOps.eq_def,
      mk_first,
      JuliaLean.base.multidimensional.Models1Group6.NativeTupleIteration.first.eq_def,
      tp_iterate_int1 fields]
    cases fields.items with
    | nil => rfl
    | cons head tail => exact ⟨rfl, int_two⟩
  · intro result
    cases state with
    | nonInt _ => rfl
    | native index =>
        change match precheckedNextGeneric
            (nativePrecheckedTupleOps (Other := Other)) checked fields (.native index) with
          | .ok none => index.val < 1 ∨ (fields.items.length : Int) < index.val
          | .ok (some (value, next)) =>
              ∃ position : Nat, (position : Int) + 1 = index.val ∧
                fields.items[position]? = some value ∧
                (next.val - index.val - 1) % ((2 : Int) ^ 64) = 0
          | .error _ => False
        rw [precheckedNext_tuple_native_eq]
        by_cases hlo : 1 ≤ index.val
        · rw [ite_eq_left hlo]
          by_cases hhi : index.val ≤ (fields.items.length : Int)
          · have ⟨hk, hpos⟩ := idx_toNat_lt hlo hhi
            rw [List.getElem?_eq_getElem hk]
            refine ⟨(index.val - 1).toNat, hpos, List.getElem?_eq_getElem hk, ?_⟩
            rw [Models1Group6.Topic9.tp_successor_value, Int.sub_sub,
              Int.sub_emod, Models1Group5.Topic9.scalar7_wrap_mod, Int.sub_self, Int.zero_emod]
          · have ⟨hk, hgt⟩ := idx_toNat_ge hhi
            rw [List.getElem?_eq_none hk]
            exact Or.inr hgt
        · rw [ite_eq_right hlo]
          exact Or.inl (idx_lt_one hlo)

/-- The represented native unit-range element type is Int64. Its target type
object is the single Unit value; all getters, arithmetic and same-type
conversion are installed concrete Base operations. -/
def nativePrecheckedUnitFirstOps : PrecheckedUnitFirstOps Result NativeUnitInput I64 where
  first := fun range => .ok (rangeFirst (nativeUnitRange range))

def nativePrecheckedUnitNextOps :
    PrecheckedUnitNextOps Result NativeUnitInput I64 Unit I64 I64 I64 where
  eltype := fun _ => .ok ()
  step := fun range => .ok (rangeStep (nativeUnitRange range))
  add := fun state stride => .ok (JuliaLean.base.int.add state stride)
  convert := fun _ value => .ok (JuliaLean.base.number.convertSame value)

def nativePrecheckedLinearNextOps : PrecheckedLinearNextOps Result I64 I64 where
  add := fun state one => .ok (JuliaLean.base.int.add state one)

def NativePrecheckedSuccessor (state : I64) (result : Result (I64 × I64)) : Prop :=
  ∃ value : I64, result = .ok (value, value) ∧
    (value.val - state.val - 1) % ((2 : Int) ^ 64) = 0

/-- Native unit initialization retains the stored first even for empty
ranges. Native unit and linear successors advance every caller state modulo
2^64 without exhaustion checks. These are independent stored-field and
modular promises, with no valid-state or no-overflow premise.
Source: base/multidimensional.jl:967-976; base/int.jl:88; base/number.jl:6. -/
def NativePrecheckedUnitLinearCorrect : Prop :=
  ∀ (range : NativeUnitInput) (ranges : List NativeUnitInput) (state : I64),
    TupleArity ranges →
    (match precheckedUnitFirstGeneric nativePrecheckedUnitFirstOps range with
     | .ok (value, next) =>
         value = next ∧ value.val = (match range with | .inl _ => 1 | .inr r => r.start.val)
     | .error _ => False) ∧
    NativePrecheckedSuccessor state (precheckedUnitNextGeneric nativePrecheckedUnitNextOps range state) ∧
    NativePrecheckedSuccessor state (precheckedLinearNextGeneric nativePrecheckedLinearNextOps ranges state)

theorem nativePrecheckedUnitLinearCorrect_proven :
    Models2Group3.NativePrecheckedUnitLinearCorrect := by
  intro range ranges state _
  have h1 : (int 1).val = 1 := by decide
  have hstep : (Models1Group5.RangeDependencies.rangeStep (Models2Group3.nativeUnitRange range)).val = 1 := by
    cases range with
    | inl r => exact h1
    | inr r => exact h1
  refine ⟨?_, ?_, ?_⟩
  · simp only [Models2Group3.precheckedUnitFirstGeneric, Models2Group3.nativePrecheckedUnitFirstOps,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    refine ⟨trivial, ?_⟩
    cases range with
    | inl r => exact h1
    | inr r => rfl
  · refine ⟨JuliaLean.base.int.add state (Models1Group5.RangeDependencies.rangeStep (Models2Group3.nativeUnitRange range)), rfl, ?_⟩
    unfold JuliaLean.base.int.add
    rw [JuliaLean.Proofs.base.int.add_int_val, hstep]
    have h := wrapInt_sub_self_mod (state.val + 1)
    have heq : wrapInt .i64 (state.val + 1) - state.val - 1 = wrapInt .i64 (state.val + 1) - (state.val + 1) := by omega
    rw [heq]; exact h
  · refine ⟨JuliaLean.base.int.add state (int 1), rfl, ?_⟩
    unfold JuliaLean.base.int.add
    rw [JuliaLean.Proofs.base.int.add_int_val, h1]
    have h := wrapInt_sub_self_mod (state.val + 1)
    have heq : wrapInt .i64 (state.val + 1) - state.val - 1 = wrapInt .i64 (state.val + 1) - (state.val + 1) := by omega
    rw [heq]; exact h

abbrev NativeSpecialCoordinate :=
  (parameter : I64) × Models1Group6.NativePrechecked.SpecialIndex I64 parameter

/-- Installed native arithmetic and existing two-native-field representation;
constructor field conversions use the installed same-type identity. -/
def nativePrecheckedSpecialNextOps :
    PrecheckedSpecialNextOps Result I64 (I64 × I64) I64 I64 Empty I64 I64 NativeSpecialCoordinate where
  getI := fun state => .ok state.1
  getJ := fun state => .ok state.2
  less := fun i parameter => .ok (.inl (JuliaLean.base.int.lt i parameter))
  addI := fun i one => .ok (JuliaLean.base.int.add i one)
  addJ := fun j one => .ok (JuliaLean.base.int.add j one)
  constructLeft := fun parameter i j =>
    .ok ⟨parameter, ⟨JuliaLean.base.number.convertSame i, JuliaLean.base.number.convertSame j⟩⟩
  constructRight := fun parameter i j =>
    .ok ⟨parameter, ⟨JuliaLean.base.number.convertSame i, JuliaLean.base.number.convertSame j⟩⟩

/-- Native branch geometry and parameter retention, including nonpositive K,
extreme coordinates and wrapping at either update. The single constructed
coordinate is returned in both positions, and the inactive coordinate is
preserved exactly. Source: base/multidimensional.jl:983-986;
base/reinterpretarray.jl:275-278; base/int.jl:84,88. -/
def NativePrecheckedSpecialCorrect : Prop :=
  ∀ (parameter i j : I64) (range : NativeUnitInput),
    ∃ value : NativeSpecialCoordinate,
      precheckedSpecialNextGeneric nativePrecheckedSpecialNextOps parameter range (i, j) =
        .ok (value, value) ∧
      value.1 = parameter ∧
      if i.val < parameter.val then
        (value.2.i.val - i.val - 1) % ((2 : Int) ^ 64) = 0 ∧ value.2.j = j
      else value.2.i.val = 1 ∧ (value.2.j.val - j.val - 1) % ((2 : Int) ^ 64) = 0

theorem nativePrecheckedSpecialCorrect_proven :
    Models2Group3.NativePrecheckedSpecialCorrect := by
  intro parameter i j range
  have h1 : (int 1).val = 1 := by decide
  have hlt : JuliaLean.base.int.lt i parameter = decide (i.val < parameter.val) :=
    JuliaLean.Proofs.base.int.lt_eq i parameter
  unfold Models2Group3.precheckedSpecialNextGeneric Models2Group3.nativePrecheckedSpecialNextOps
    Models2Group3.regionQueryBool JuliaLean.base.number.convertSame
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hlt]
  by_cases h : i.val < parameter.val
  · simp only [h, decide_true, ↓reduceIte]
    refine ⟨_, rfl, rfl, ?_, rfl⟩
    unfold JuliaLean.base.int.add
    rw [JuliaLean.Proofs.base.int.add_int_val, h1]
    have h := wrapInt_sub_self_mod (i.val + 1)
    have heq : wrapInt .i64 (i.val + 1) - i.val - 1 = wrapInt .i64 (i.val + 1) - (i.val + 1) := by omega
    rw [heq]; exact h
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, rfl, h1, ?_⟩
    unfold JuliaLean.base.int.add
    rw [JuliaLean.Proofs.base.int.add_int_val, h1]
    have h := wrapInt_sub_self_mod (j.val + 1)
    have heq : wrapInt .i64 (j.val + 1) - j.val - 1 = wrapInt .i64 (j.val + 1) - (j.val + 1) := by omega
    rw [heq]; exact h

open JuliaLean.Registry

def PrecheckedEntries : List Entry := [
  { id := "multidimensional-uncolon-empty-support", juliaFile := "base/multidimensional.jl",
    juliaFns := ["uncolon(::Tuple{})"],
    statement := "The existing empty-uncolon helper supplies a Slice whose underlying range has exactly the singleton mathematical support {1}.",
    source := "base/multidimensional.jl:955", status := .proven,
    prop := ``UncolonEmptySupport, thm := some ``UncolonEmptySupport_proven,
    notes := "Registers a narrow independent invariant for the already installed Models1Group6.uncolonEmpty helper. No model duplication or baseline edit." },
  { id := "multidimensional-uncolon-tuple-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["uncolon(inds::Tuple)"],
    statement := "Generic uncolon reads only the first tuple field before one Slice constructor selected on its actual type. The raw result/error and shared mutation survive; an empty direct generic body raises BoundsError before construction.",
    source := "base/multidimensional.jl:956; base/tuple.jl:33", status := .proven,
    prop := ``UncolonTupleObservations, thm := some ``uncolonTupleObservations_proven,
    notes := "Every constructible tuple and arbitrary head type is covered. Normal empty dispatch uses the separately covered source955 helper. No Slice-constructor correctness or return-type law is assumed." },
  { id := "multidimensional-prechecked-fallback-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_prechecked_iterate(iter)", "_prechecked_iterate(iter, state)"],
    statement := "Prechecked iteration fallbacks forward the original iterator, caller state when present, and propagated bounds context once, retaining arbitrary iterate returns, errors and state transitions without protocol-shape assertions.",
    source := "base/multidimensional.jl:964-965", status := .proven,
    prop := ``PrecheckedIterationObservations, thm := some ``precheckedIterationObservations_proven,
    notes := "Full Any iterator/state domain and arbitrary result types; open iterate callees are quantified without correctness laws." },
  { id := "multidimensional-native-prechecked-tuple", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_prechecked_iterate(iter)", "_prechecked_iterate(iter, state)"],
    statement := "Native Tuple fallback preserves the exact head or one-based field and advances state modulo 2^64. Invalid native positions terminate, while non-Int states raise the installed MethodError without conversion.",
    source := "base/multidimensional.jl:964-965; base/tuple.jl:69-73", status := .proven,
    prop := ``NativePrecheckedTupleCorrect, thm := some ``nativePrecheckedTupleCorrect_proven,
    notes := "Concrete instance reuses installed NativeTupleIteration first/next. Includes every native state and machine-constructible tuple, both bounds contexts and arbitrary referenced payloads." },
  { id := "multidimensional-prechecked-unit-first-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_prechecked_iterate(iter::AbstractUnitRange)"],
    statement := "Unit-range prechecked initialization evaluates first twice in order. Each actual result occupies its own tuple position, the second observes first-call mutations, and a reached error suppresses all later calls.",
    source := "base/multidimensional.jl:967", status := .proven,
    prop := ``PrecheckedUnitFirstObservations, thm := some ``precheckedUnitFirstObservations_proven,
    notes := "No equality, purity, membership, numeric return or callee law is imposed. The two results may differ or retain different referenced objects." },
  { id := "multidimensional-prechecked-unit-next-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_prechecked_iterate(iter::AbstractUnitRange, i)"],
    statement := "Unit-range successor observes eltype before step, then adds the original caller state and actual stride and converts using the actual target/result. The one converted object is returned twice; every error and preceding state transition is preserved.",
    source := "base/multidimensional.jl:968-971", status := .proven,
    prop := ``PrecheckedUnitNextObservations, thm := some `JuliaLean.Proofs.base.multidimensional.Models2Group3.precheckedUnitNextObservations_proven },
  { id := "multidimensional-prechecked-linear-first-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_prechecked_iterate(iter::LinearIndices)"],
    statement := "LinearIndices initialization performs two complete first computations. Default nonvector ranks have native origin one; rank one uses each actual observed axis and first value. Genuine selected overloads, distinct returns, errors and shared mutations remain exact.",
    source := "base/multidimensional.jl:972; base/indices.jl:526-527", status := .proven,
    prop := ``PrecheckedLinearFirstObservations, thm := some ``precheckedLinearFirstObservations_proven,
    notes := "Covers precheckedLinearFirstValue's known Base dispatch and selected overloads without replacing the default with a callback. Only actual tuple arity is assumed." },
  { id := "multidimensional-prechecked-linear-next-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_prechecked_iterate(iter::LinearIndices, i)"],
    statement := "Linear successor adds native one to the original arbitrary state once and returns the raw result twice. It does not inspect iterator axes or convert to the iterator element type; replacing the axes leaves its full observed execution unchanged.",
    source := "base/multidimensional.jl:973-976", status := .proven,
    prop := ``PrecheckedLinearNextObservations, thm := some ``precheckedLinearNextObservations_proven,
    notes := "All addition callees, raw results, exceptions and shared mutations are unconstrained; both tuple representations have only their actual arity invariant." },
  { id := "multidimensional-prechecked-cartesian-first-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_prechecked_iterate(iter::CartesianIndices)"],
    statement := "Cartesian initialization independently repeats the complete first map/constructor dispatch, retaining both actual results and all state changes. Mapping and construction errors stop the appropriate suffix; rank zero retains concrete empty CartesianIndex construction.",
    source := "base/multidimensional.jl:493,977; base/tuple.jl:358-401", status := .todo,
    prop := ``PrecheckedCartesianFirstObservations, thm := none,
    notes := "Covers precheckedCartesianFirstValue, the completed regionFirstGeneric and shared map helpers through their real dependencies. Full arbitrary range, selected map/first, non-tuple return and constructor dispatch domain; no callee laws." },
  { id := "multidimensional-prechecked-special-first-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_prechecked_iterate(iter::SCartesianIndices2)"],
    statement := "Special Cartesian initialization evaluates first twice. Each default evaluation observes the stored range and constructs with native first coordinate one, its actual second-coordinate value and unchanged type parameter; selected overloads and all errors/effects survive.",
    source := "base/multidimensional.jl:982; base/reinterpretarray.jl:301", status := .proven,
    prop := ``PrecheckedSpecialFirstObservations, thm := some ``precheckedSpecialFirstObservations_proven,
    notes := "Covers precheckedSpecialFirstValue's complete known body. K is not restricted to positive Int; selected range observations and constructor output types remain arbitrary." },
  { id := "multidimensional-prechecked-special-next-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_prechecked_iterate(iter::SCartesianIndices2{K}, (;i, j)) where {K}"],
    statement := "Special successor reads i then j before comparing i with K, performs only the selected arithmetic/constructor branch, and returns the one constructor result twice. Non-Bool comparison raises TypeError before arithmetic; exact user errors and all reached mutations are retained.",
    source := "base/multidimensional.jl:983-986", status := .todo,
    prop := ``PrecheckedSpecialNextObservations, thm := none,
    notes := "Arbitrary property-destructured state objects, legal type-parameter representations and independent field/arithmetic/constructor result types. Covers the concrete Boolean-control assertion; no positivity, membership, success or no-overflow premise." },
  { id := "multidimensional-native-prechecked-unit-linear", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_prechecked_iterate(iter::AbstractUnitRange)",
      "_prechecked_iterate(iter::AbstractUnitRange, i)", "_prechecked_iterate(iter::LinearIndices, i)"],
    statement := "Native unit initialization returns its stored first endpoint twice even for empty ranges, while native unit and linear successors advance every caller state modulo 2^64 without exhaustion checks.",
    source := "base/multidimensional.jl:967-976; base/int.jl:88; base/number.jl:6", status := .proven,
    prop := ``NativePrecheckedUnitLinearCorrect, thm := some ``nativePrecheckedUnitLinearCorrect_proven,
    notes := "Concrete instances use installed native range observations, Int addition and same-type conversion. Empty ranges, negative unchecked OneTo stops and overflow remain admitted." },
  { id := "multidimensional-native-prechecked-special", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_prechecked_iterate(iter::SCartesianIndices2{K}, (;i, j)) where {K}"],
    statement := "For native fields and parameter, special successor retains K and the inactive coordinate, updates the selected coordinate modulo 2^64, resets the leading coordinate to one on carry, and returns the same constructed value twice.",
    source := "base/multidimensional.jl:983-986; base/reinterpretarray.jl:275-278; base/int.jl:84,88", status := .proven,
    prop := ``NativePrecheckedSpecialCorrect, thm := some ``nativePrecheckedSpecialCorrect_proven,
    notes := "Uses installed comparison/addition, same-type field conversion and the existing SpecialIndex representation. No K>1, in-bounds, valid-iterator-state or no-overflow assumption." }
]

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Registry

local instance lateWrapperError {Extra S : Type} :
    MonadExceptOf Error (ConstructorObservationM Extra S) := constructorObservationError

/-- The immutable view identity, unused stored fields, and exact parent alias
survive successful fill. The selected operation receives the full original
selector tuple and value once; its returned value is ignored but every shared
mutation and thrown value is retained. Source1583-1584. -/
def BitRangeViewFillObservations : Prop :=
  ∀ (E S BitRef Range Metadata X Ignored : Type)
    (ops : BitViewFillOps (DimensionObservationM E S) BitRef Range X Ignored)
    (view : BitRangeView BitRef Range Metadata) (value : X) (initial : S),
    TupleArity (.inr view.head :: view.tail) →
    let observed : BitViewFillOps
        (DimensionObservationM E
          (S × List (S × S × (BitRef × X × List (Sum I64 Range) × Except E Ignored))))
        BitRef Range X Ignored := {
      unsafeFill := fun parent argument selectors =>
        observeDimensionAction (ops.unsafeFill parent argument selectors)
          (fun reply => (parent, argument, selectors, reply)) }
    match (fillBitRangeViewOpen observed view value).run (initial, []) with
    | none => True
    | some (reply, (final, records)) =>
        (∃ ignored, reply = .ok view ∧ records =
          [(initial, final, (view.parent, value, .inr view.head :: view.tail, .ok ignored))]) ∨
        (∃ error, reply = .error error ∧ records =
          [(initial, final, (view.parent, value, .inr view.head :: view.tail, .error error))])

theorem bitRangeViewFillObservations_proven :
    Models2Group3.BitRangeViewFillObservations := by
  intro E S BitRef Range Metadata X Ignored ops view value initial _
  unfold Models2Group3.fillBitRangeViewOpen
  dsimp only
  rw [observeDimensionAction_bind_run]
  cases (ops.unsafeFill view.parent value (.inr view.head :: view.tail)).run initial with
  | none => trivial
  | some p =>
      rcases p with ⟨res, final⟩
      cases res with
      | ok v => exact Or.inl ⟨v, rfl, rfl⟩
      | error e => exact Or.inr ⟨e, rfl, rfl⟩

/-- Coordinates retain their order, native signed values, and zero-rank shape.
The one array-selected call receives the same object and bounds context and
preserves its raw result, thrown value, and mutation. Source1637. -/
def CartesianAssignedObservations : Prop :=
  ∀ (E S A Value : Type)
    (ops : CartesianAssignedOps (DimensionObservationM E S) A Value)
    (bounds : Bool) (array : A) (index : CI) (initial : S),
    TupleArity index →
    let observed : CartesianAssignedOps
        (DimensionObservationM E (S × List (S × S × (Bool × A × CI × Except E Value))))
        A Value := {
      assigned := fun actualBounds actual coordinates =>
        observeDimensionAction (ops.assigned actualBounds actual coordinates)
          (fun reply => (actualBounds, actual, coordinates, reply)) }
    match (isassignedCartesianOpen observed bounds array index).run (initial, []) with
    | none => True
    | some (reply, (final, records)) =>
        records = [(initial, final, (bounds, array, index, reply))]

theorem cartesianAssignedObservations_proven :
    Models2Group3.CartesianAssignedObservations := by
  intro E S A Value ops bounds array index initial _
  unfold Models2Group3.isassignedCartesianOpen cartesianToTuple
    Models2Group3.observeDimensionAction
  simp only [ExceptT.run_mk, List.nil_append]
  cases (ops.assigned bounds array index).run initial with
  | none => trivial
  | some _ => rfl

inductive MixedAssignedEvent (E A B C Converted Index Value : Type) where
  | convert (bounds : Bool) (array : A) (indices : List (Models1Group6.MixedIndex B C))
      (reply : Except E Converted)
  | construct (bounds : Bool) (converted : Converted) (reply : Except E Index)
  | assigned (bounds : Bool) (array : A) (index : Index) (reply : Except E Value)

def observeMixedAssignedOps {E S A B C Converted Index Value : Type}
    (ops : MixedAssignedOps (DimensionObservationM E S) A B C Converted Index Value) :
    MixedAssignedOps
      (DimensionObservationM E
        (S × List (S × S × MixedAssignedEvent E A B C Converted Index Value)))
      A B C Converted Index Value where
  toIndices := fun bounds array indices =>
    observeDimensionAction (ops.toIndices bounds array indices) (.convert bounds array indices)
  construct := fun bounds converted =>
    observeDimensionAction (ops.construct bounds converted) (.construct bounds converted)
  assigned := fun bounds array index =>
    observeDimensionAction (ops.assigned bounds array index) (.assigned bounds array index)

/-- Full mixed-domain conversion provenance. The actual conversion object
reaches the constructor and the actual constructor object reaches assignedness;
all input coordinates and Integer kinds survive the first call. First errors
suppress every later operation and retain mutations. No assumed constructor
or conversion postcondition is used. Source1638-1640. -/
def MixedAssignedObservations : Prop :=
  ∀ (E S A B C Converted Index Value : Type)
    (ops : MixedAssignedOps (DimensionObservationM E S) A B C Converted Index Value)
    (bounds : Bool) (array : A) (indices : List (Models1Group6.MixedIndex B C)) (initial : S),
    MixedForwardArity indices →
    match (isassignedMixedOpen (observeMixedAssignedOps ops) bounds array indices).run (initial, []) with
    | none => True
    | some (result, (final, records)) =>
        (∃ error, result = .error error ∧ records =
          [(initial, final, .convert bounds array indices (.error error))]) ∨
        (∃ converted first error, result = .error error ∧ records =
          [(initial, first, .convert bounds array indices (.ok converted)),
           (first, final, .construct bounds converted (.error error))]) ∨
        (∃ converted first index second, records =
          [(initial, first, .convert bounds array indices (.ok converted)),
           (first, second, .construct bounds converted (.ok index)),
           (second, final, .assigned bounds array index result)])

theorem mixedAssignedObservations_proven :
    Models2Group3.MixedAssignedObservations := by
  intro E S A B C Converted Index Value ops bounds array indices initial _
  unfold Models2Group3.isassignedMixedOpen Models2Group3.observeMixedAssignedOps
  dsimp only
  rw [observeDimensionAction_bind_run]
  cases (ops.toIndices bounds array indices).run initial with
  | none => trivial
  | some p1 =>
      rcases p1 with ⟨r1, s1⟩
      cases r1 with
      | error e => exact Or.inl ⟨e, rfl, rfl⟩
      | ok conv =>
          dsimp only
          rw [observeDimensionAction_bind_run]
          cases (ops.construct bounds conv).run s1 with
          | none => trivial
          | some p2 =>
              rcases p2 with ⟨r2, s2⟩
              cases r2 with
              | error e => exact Or.inr (Or.inl ⟨conv, s1, e, rfl, rfl⟩)
              | ok idx =>
                  dsimp only
                  rw [observeDimensionAction_run]
                  cases (ops.assigned bounds array idx).run s2 with
                  | none => trivial
                  | some _ => exact Or.inr (Or.inr ⟨conv, s1, idx, s2, rfl⟩)

inductive PermutationArrayEvent (E P B PAxes BAxes Perm Value : Type) where
  | destinationAxes (array : P) (reply : Except E PAxes)
  | sourceAxes (array : B) (reply : Except E BAxes)
  | check (destination : PAxes) (sourceAxes : BAxes) (permutation : Perm) (reply : Except E Value)

def observePermutationArrayOps {E S P B PAxes BAxes Perm Value : Type}
    (ops : ArrayPermutationCheckOps (DimensionObservationM E S) P B PAxes BAxes Perm Value) :
    ArrayPermutationCheckOps
      (DimensionObservationM E
        (S × List (S × S × PermutationArrayEvent E P B PAxes BAxes Perm Value)))
      P B PAxes BAxes Perm Value where
  axesP := fun array => observeDimensionAction (ops.axesP array) (.destinationAxes array)
  axesB := fun array => observeDimensionAction (ops.axesB array) (.sourceAxes array)
  check := fun destination sourceAxes permutation =>
    observeDimensionAction (ops.check destination sourceAxes permutation) (.check destination sourceAxes permutation)

/-- Array dimension checking observes destination axes first, source axes
second, and passes their actual results with the same permutation. This applies
to arbitrary user axes objects, shared aliases, mutation, and exceptions without
assuming valid permutations or correctly shaped axes. Source1678. -/
def PermutationArrayObservations : Prop :=
  ∀ (E S P B PAxes BAxes Perm Value : Type)
    (ops : ArrayPermutationCheckOps (DimensionObservationM E S) P B PAxes BAxes Perm Value)
    (destination : P) (sourceArray : B) (permutation : Perm) (initial : S),
    match (checkPermutationArraysOpen (observePermutationArrayOps ops)
      destination sourceArray permutation).run (initial, []) with
    | none => True
    | some (result, (final, records)) =>
        (∃ error, result = .error error ∧ records =
          [(initial, final, .destinationAxes destination (.error error))]) ∨
        (∃ destinationAxes first error, result = .error error ∧ records =
          [(initial, first, .destinationAxes destination (.ok destinationAxes)),
           (first, final, .sourceAxes sourceArray (.error error))]) ∨
        (∃ destinationAxes first sourceAxes second, records =
          [(initial, first, .destinationAxes destination (.ok destinationAxes)),
           (first, second, .sourceAxes sourceArray (.ok sourceAxes)),
           (second, final, .check destinationAxes sourceAxes permutation result)])

theorem permutationArrayObservations_proven :
    Models2Group3.PermutationArrayObservations := by
  intro E S P B PAxes BAxes Perm Value ops destination sourceArray permutation initial
  unfold Models2Group3.checkPermutationArraysOpen Models2Group3.observePermutationArrayOps
  dsimp only
  rw [observeDimensionAction_bind_run]
  cases (ops.axesP destination).run initial with
  | none => trivial
  | some p1 =>
      rcases p1 with ⟨r1, s1⟩
      cases r1 with
      | error e => exact Or.inl ⟨e, rfl, rfl⟩
      | ok dAxes =>
          dsimp only
          rw [observeDimensionAction_bind_run]
          cases (ops.axesB sourceArray).run s1 with
          | none => trivial
          | some p2 =>
              rcases p2 with ⟨r2, s2⟩
              cases r2 with
              | error e => exact Or.inr (Or.inl ⟨dAxes, s1, e, rfl, rfl⟩)
              | ok sAxes =>
                  dsimp only
                  rw [observeDimensionAction_run]
                  cases (ops.check dAxes sAxes permutation).run s2 with
                  | none => trivial
                  | some _ => exact Or.inr (Or.inr ⟨dAxes, s1, sAxes, s2, rfl⟩)

/-- Reuse the already-installed polymorphic unique wrapper. Its return type
can itself be an arbitrary effectful computation, so this existing definition
retains the selected _unique_dims action and needs no duplicate model. The
Colon tag includes the keyword default; Integer includes every declared subtype.
The selected action sees the original array and dimension once and preserves
its complete raw result, thrown value, and shared mutations. Source1764. -/
def UniqueForwardObservations : Prop :=
  ∀ (E S A Integer Value : Type)
    (selected : A → Sum Unit Integer → DimensionObservationM E S Value)
    (array : A) (dimension : Sum Unit Integer) (initial : S),
    let observed := fun actual argument =>
      observeDimensionAction (selected actual argument)
        (fun reply => (actual, argument, reply))
    match (JuliaLean.base.multidimensional.unique observed array dimension).run (initial, []) with
    | none => True
    | some (reply, (final, records)) =>
        records = [(initial, final, (array, dimension, reply))]

theorem uniqueForwardObservations_proven :
    Models2Group3.UniqueForwardObservations := by
  intro E S A Integer Value selected array dimension initial
  unfold JuliaLean.base.multidimensional.unique Models2Group3.observeDimensionAction
  simp only [ExceptT.run_mk, List.nil_append]
  cases (selected array dimension).run initial with
  | none => trivial
  | some _ => rfl

inductive IntegerAssignedEvent (Extra A Integer Value Other : Type) where
  | convert (array : A) (indices : List Integer) (reply : Except (Sum Error Extra) Value)
  | bounds (array : A) (indices : Value) (reply : Except (Sum Error Extra) (Sum Bool Other))
  | style (array : A) (reply : Except (Sum Error Extra) (Sum Unit Value))
  | length (indices : Value) (reply : Except (Sum Error Extra) Value)
  | notOne (count : Value) (one : I64) (reply : Except (Sum Error Extra) (Sum Bool Other))
  | dimensions (array : A) (reply : Except (Sum Error Extra) Value)
  | notDimensions (count dimensions : Value) (reply : Except (Sum Error Extra) (Sum Bool Other))
  | linear (array : A) (indices : Value) (reply : Except (Sum Error Extra) Value)
  | subscripts (array : A) (indices : Value) (reply : Except (Sum Error Extra) Value)
  | scalar (bounds : Bool) (array : A) (index : Value) (reply : Except (Sum Error Extra) (Sum Bool Value))
  | splat (bounds : Bool) (array : A) (indices : Value) (reply : Except (Sum Error Extra) (Sum Bool Value))
  | access (array : A) (indices : Value) (reply : Except (Sum Error Extra) Value)

def integerAssignedPhase {Extra A Integer Value Other : Type} :
    IntegerAssignedEvent Extra A Integer Value Other → Nat
  | .convert .. => 0 | .bounds .. => 1 | .style .. => 2 | .length .. => 3
  | .notOne .. => 4 | .dimensions .. => 5 | .notDimensions .. => 6
  | .linear .. => 7 | .scalar .. => 8 | .subscripts .. => 9 | .splat .. => 10 | .access .. => 11

def integerAssignedError {Extra A Integer Value Other : Type} :
    IntegerAssignedEvent Extra A Integer Value Other → Option (Sum Error Extra)
  | .convert _ _ (.error error) | .bounds _ _ (.error error) | .style _ (.error error)
  | .length _ (.error error) | .notOne _ _ (.error error) | .dimensions _ (.error error)
  | .notDimensions _ _ (.error error) | .linear _ _ (.error error) | .subscripts _ _ (.error error)
  | .scalar _ _ _ (.error error) | .splat _ _ _ (.error error) | .access _ _ (.error error) => some error
  | _ => none

def observeIntegerAssignedOps {Extra S A Integer Value Other : Type}
    (ops : IntegerAssignedOps (ConstructorObservationM Extra S) A Integer Value Other) :
    IntegerAssignedOps
      (ConstructorObservationM Extra
        (S × List (S × S × IntegerAssignedEvent Extra A Integer Value Other)))
      A Integer Value Other where
  toIndices := fun array indices => observeConstructorAction (ops.toIndices array indices) (.convert array indices)
  checkboundsSplat := fun array indices => observeConstructorAction (ops.checkboundsSplat array indices) (.bounds array indices)
  indexStyle := fun array => observeConstructorAction (ops.indexStyle array) (.style array)
  length := fun indices => observeConstructorAction (ops.length indices) (.length indices)
  notEqualOne := fun count one => observeConstructorAction (ops.notEqualOne count one) (.notOne count one)
  ndims := fun array => observeConstructorAction (ops.ndims array) (.dimensions array)
  notEqualDimensions := fun count dimensions =>
    observeConstructorAction (ops.notEqualDimensions count dimensions) (.notDimensions count dimensions)
  toLinearSplat := fun array indices => observeConstructorAction (ops.toLinearSplat array indices) (.linear array indices)
  toSubscriptsSplat := fun array indices => observeConstructorAction (ops.toSubscriptsSplat array indices) (.subscripts array indices)
  assignedScalar := fun bounds array index => observeConstructorAction (ops.assignedScalar bounds array index) (.scalar bounds array index)
  assignedSplat := fun bounds array indices => observeConstructorAction (ops.assignedSplat bounds array indices) (.splat bounds array indices)
  getindexSplat := fun array indices => observeConstructorAction (ops.getindexSplat array indices) (.access array indices)

/-- Independent event provenance, including the two explicit inbounds calls.
The dependency relations use observed actual return values, with no callee laws. -/
def IntegerAssignedDataflow {Extra A Integer Value Other : Type}
    (array : A) (indices : List Integer)
    (events : List (IntegerAssignedEvent Extra A Integer Value Other)) : Prop :=
  ∀ event ∈ events, match event with
  | .convert actual arguments _ => actual = array ∧ arguments = indices
  | .bounds actual argument _ | .linear actual argument _ | .subscripts actual argument _
  | .access actual argument _ =>
      actual = array ∧ .convert array indices (.ok argument) ∈ events
  | .style actual _ | .dimensions actual _ => actual = array
  | .length argument _ => .convert array indices (.ok argument) ∈ events
  | .notOne count one _ => one.val = 1 ∧ ∃ converted,
      .convert array indices (.ok converted) ∈ events ∧ .length converted (.ok count) ∈ events
  | .notDimensions count dimensions _ => ∃ converted,
      .convert array indices (.ok converted) ∈ events ∧ .length converted (.ok count) ∈ events ∧
      .dimensions array (.ok dimensions) ∈ events
  | .scalar bounds actual argument _ => bounds = false ∧ actual = array ∧ ∃ converted,
      .convert array indices (.ok converted) ∈ events ∧ .linear array converted (.ok argument) ∈ events
  | .splat bounds actual argument _ => bounds = false ∧ actual = array ∧ ∃ converted,
      .convert array indices (.ok converted) ∈ events ∧ .subscripts array converted (.ok argument) ∈ events

/-- Built-in errors can enter through either the direct multidimensional tag or
an installed array/show error carrier; these tags denote the same Julia classes. -/
def AssignedCaughtClass (error : Error) : Prop :=
  error = .boundsError ∨ error = .undefRefError ∨ error = .array .bounds ∨
  error = .array .undefinedReference ∨ error = .array (.showError .undefRefError) ∨
  error = .array (.showError (.dict .undefRef))

def IntegerAssignedOrder {Extra A Integer Value Other : Type} (check : Bool)
    (events : List (IntegerAssignedEvent Extra A Integer Value Other)) : Prop :=
  let phases := events.map integerAssignedPhase
  let start := if check then [0, 1, 2, 3] else [0, 2, 3]
  (∃ tail, phases ++ tail = start ++ [4, 7, 8] ∨ phases ++ tail = start ++ [4, 11] ∨
    phases ++ tail = start ++ [5, 6, 9, 10] ∨ phases ++ tail = start ++ [5, 6, 11]) ∧
  (∀ array reply, .style array reply ∈ events →
    match reply with
    | .ok (.inl _) => 5 ∉ phases ∧ 6 ∉ phases ∧ 9 ∉ phases ∧ 10 ∉ phases
    | .ok (.inr _) => 4 ∉ phases ∧ 7 ∉ phases ∧ 8 ∉ phases
    | .error _ => True) ∧
  (∀ array indices reply, .bounds array indices reply ∈ events →
    match reply with
    | .ok (.inl true) => True
    | _ => phases = [0, 1]) ∧
  (∀ count one reply, .notOne count one reply ∈ events →
    match reply with
    | .ok (.inl true) => 11 ∉ phases
    | .ok (.inl false) => 7 ∉ phases ∧ 8 ∉ phases
    | _ => phases = start ++ [4]) ∧
  (∀ count dimensions reply, .notDimensions count dimensions reply ∈ events →
    match reply with
    | .ok (.inl true) => 11 ∉ phases
    | .ok (.inl false) => 9 ∉ phases ∧ 10 ∉ phases
    | _ => phases = start ++ [5, 6])

/-- The terminal classification separates raw forwarded outcomes, ignored
successful access values, caught access errors, uncaught errors elsewhere, and
non-Bool control values. It does not assume successful or Boolean callees. -/
def IntegerAssignedTerminal {Extra A Integer Value Other : Type}
    (result : Except (Sum Error Extra) (Sum Bool Value))
    (events : List (IntegerAssignedEvent Extra A Integer Value Other)) : Prop :=
  (∀ before event after error,
    events = before ++ event :: after → integerAssignedError event = some error →
    after = [] ∧
      ((∃ array indices builtin, event = .access array indices (.error (.inl builtin)) ∧
          AssignedCaughtClass builtin ∧ result = .ok (.inl false)) ∨
       result = .error error)) ∧
  (match events.getLast? with
   | some (.scalar _ _ _ reply) | some (.splat _ _ _ reply) => result = reply
   | some (.access _ _ (.ok _)) => result = .ok (.inl true)
   | some (.access _ _ (.error (.inl error))) =>
       (AssignedCaughtClass error ∧ result = .ok (.inl false)) ∨
       (¬ AssignedCaughtClass error ∧ result = .error (.inl error))
   | some (.bounds _ _ (.ok (.inl false))) => result = .ok (.inl false)
   | some (.bounds _ _ (.ok (.inr _))) | some (.notOne _ _ (.ok (.inr _)))
   | some (.notDimensions _ _ (.ok (.inr _))) => result = .error (.inl .typeError)
   | some event => ∃ error, integerAssignedError event = some error ∧ result = .error error
   | none => False)

/-- Full-domain assignedness control contract: conversion precedes every
query, each raw result reaches the correct next operation, bounds elision
removes only the marked check, and only access-time BoundsError/UndefRefError
become false. Other exceptions and every mutation remain observable. A true
access result does not require the ignored accessed value to be Boolean or
different from the array. Source1641-1663; documented behavior is
base/essentials.jl:1124-1128. -/
def IntegerAssignedObservations : Prop :=
  ∀ (Extra S A Integer Value Other : Type)
    (ops : IntegerAssignedOps (ConstructorObservationM Extra S) A Integer Value Other)
    (check : Bool) (array : A) (indices : List Integer) (initial : S),
    TupleArity indices →
    match (isassignedIntegersOpen (Extra := Extra) (observeIntegerAssignedOps ops) check array indices).run (initial, []) with
    | none => True
    | some (result, (final, records)) =>
        ConstructorStateThread initial final records ∧
        IntegerAssignedOrder check (records.map (fun record => record.2.2)) ∧
        IntegerAssignedDataflow array indices (records.map (fun record => record.2.2)) ∧
        IntegerAssignedTerminal result (records.map (fun record => record.2.2))

/-- The catch scope is narrower than the complete method: arbitrary failures
from access retain the state reached by that action; precisely the two caught
Julia classes yield false, every successful raw value yields true, and all
other built-in/user thrown objects survive unchanged. This helper is also used
by the registered full public-method invariant above. -/
def AssignedCatchObservations : Prop :=
  ∀ (Extra S A Integer Value Other : Type)
    (ops : IntegerAssignedOps (ConstructorObservationM Extra S) A Integer Value Other)
    (array : A) (indices : Value) (initial : S),
    match (ops.getindexSplat array indices).run initial with
    | none => (assignedAccessCatch (Extra := Extra) ops array indices).run initial = none
    | some (.ok _, final) =>
        (assignedAccessCatch (Extra := Extra) ops array indices).run initial = some (.ok (.inl true), final)
    | some (.error (.inl error), final) =>
        (AssignedCaughtClass error ∧
          (assignedAccessCatch (Extra := Extra) ops array indices).run initial = some (.ok (.inl false), final)) ∨
        (¬ AssignedCaughtClass error ∧
          (assignedAccessCatch (Extra := Extra) ops array indices).run initial = some (.error (.inl error), final))
    | some (.error (.inr error), final) =>
        (assignedAccessCatch (Extra := Extra) ops array indices).run initial = some (.error (.inr error), final)

theorem assignedCatchObservations_proven :
    Models2Group3.AssignedCatchObservations := by
  intro Extra S A Integer Value Other ops array indices initial
  unfold Models2Group3.assignedAccessCatch tryCatchThe MonadExceptOf.tryCatch
  change match ExceptT.run (ops.getindexSplat array indices) initial with
    | none => _
    | some (.ok _, final) => _
    | some (.error (.inl error), final) => _
    | some (.error (.inr error), final) => _
  simp only [instMonadExceptOfExceptTOfMonad, ExceptT.tryCatch, ExceptT.run, ExceptT.mk,
    Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind,
    Pure.pure, ExceptT.pure, StateT.pure, throwThe, MonadExceptOf.throw]
  cases ops.getindexSplat array indices initial with
  | none => rfl
  | some p =>
      rcases p with ⟨res, final⟩
      cases res with
      | ok _ => rfl
      | error err =>
          cases err with
          | inr _ => rfl
          | inl berr =>
              haveI : Decidable (Models2Group3.AssignedCaughtClass berr) := by
                unfold Models2Group3.AssignedCaughtClass; infer_instance
              by_cases hc : Models2Group3.AssignedCaughtClass berr
              · refine Or.inl ⟨hc, ?_⟩
                rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
              · refine Or.inr ⟨hc, ?_⟩
                cases berr <;>
                  first | rfl | (exfalso; apply hc; simp [Models2Group3.AssignedCaughtClass]; done) |
                  (rename_i aerr; cases aerr <;>
                    first | rfl | (exfalso; apply hc; simp [Models2Group3.AssignedCaughtClass]; done) |
                    (rename_i serr; cases serr <;>
                      first | rfl | (exfalso; apply hc; simp [Models2Group3.AssignedCaughtClass]; done) |
                      (rename_i derr; cases derr <;>
                        first | rfl | (exfalso; apply hc; simp [Models2Group3.AssignedCaughtClass]; done))))

def LateWrapperEntries : List Entry := [
  { id := "multidimensional-bit-view-fill-observations", juliaFile := "base/multidimensional.jl", juliaFns := ["fill!(::SubArray{Bool,<:Any,<:BitArray,<:Tuple{AbstractUnitRange{Int},Vararg{Union{Int,AbstractUnitRange{Int}}}}}, x)"],
    statement := "The range-view fill wrapper passes the original shared parent, complete selector tuple and value once, returns the unchanged view after success, ignores the callee return, and preserves all mutation and errors.",
    source := "base/multidimensional.jl:1583-1584", status := .proven, prop := ``BitRangeViewFillObservations, thm := some ``bitRangeViewFillObservations_proven,
    notes := "Unsafe fill selects on the source-unfixed value and range subtype. Immutable SubArray fields retain parent identity; no chunk storage is duplicated." },
  { id := "multidimensional-cartesian-assigned-observations", juliaFile := "base/multidimensional.jl", juliaFns := ["isassigned(A::AbstractArray, i::CartesianIndex)"],
    statement := "Cartesian assignedness preserves every signed coordinate, tuple order, zero rank, original array identity and bounds context in its one selected downstream call, including arbitrary raw results, errors and mutation.",
    source := "base/multidimensional.jl:1637", status := .proven, prop := ``CartesianAssignedObservations, thm := some ``cartesianAssignedObservations_proven },
  { id := "multidimensional-mixed-assigned-observations", juliaFile := "base/multidimensional.jl", juliaFns := ["isassigned(A::AbstractArray, i::Union{Integer,CartesianIndex}...)"],
    statement := "Mixed assignedness preserves conversion-to-construction-to-query dataflow, the original array and bounds context, and all reached effects and first errors without assuming any intermediate return type.",
    source := "base/multidimensional.jl:1638-1640", status := .proven, prop := ``MixedAssignedObservations, thm := some ``mixedAssignedObservations_proven },
  { id := "multidimensional-integer-assigned-observations", juliaFile := "base/multidimensional.jl", juliaFns := ["isassigned(A::AbstractArray, i::Integer...)"],
    statement := "Integer assignedness preserves conversion, optional bounds check, style-before-length order, short-circuit metadata queries, explicit inbounds forwarding and raw outcomes; only getindex BoundsError or UndefRefError is caught and shared mutations survive every path.",
    source := "base/multidimensional.jl:1641-1663", status := .todo, prop := ``IntegerAssignedObservations, thm := none,
    notes := "All Integer subtypes and user AbstractArrays are represented. Unknown returned iterables use the inherited Core._apply_iterate projection. No callee law or successful-result restriction is imposed." },
  { id := "multidimensional-assigned-catch-observations", juliaFile := "base/multidimensional.jl", juliaFns := ["isassigned(A::AbstractArray, i::Integer...)"],
    statement := "The narrow access catch converts exactly BoundsError and UndefRefError to false, maps any successful access value to true, and retains the reached state and every other built-in or arbitrary user exception.",
    source := "base/multidimensional.jl:1653-1661", status := .proven, prop := ``AssignedCatchObservations, thm := some ``assignedCatchObservations_proven },
  { id := "multidimensional-array-permutation-check-observations", juliaFile := "base/multidimensional.jl", juliaFns := ["checkdims_perm(P::AbstractArray{TP,N}, B::AbstractArray{TB,N}, perm) where {TP,TB,N}"],
    statement := "Array permutation checking observes destination axes before source axes, forwards both actual results and the unchanged permutation, and preserves arbitrary final values, first errors and shared mutations.",
    source := "base/multidimensional.jl:1678", status := .proven, prop := ``PermutationArrayObservations, thm := some ``permutationArrayObservations_proven },
  { id := "multidimensional-unique-forward-observations", juliaFile := "base/multidimensional.jl", juliaFns := ["unique(A::AbstractArray; dims::D = :) where {D<:Union{Colon,Integer}}"],
    statement := "The installed polymorphic unique wrapper forwards the original array and complete Colon-or-Integer dimension once, preserving the actual selected method's raw result, exception and shared-state transition.",
    source := "base/multidimensional.jl:1764", status := .proven, prop := ``UniqueForwardObservations, thm := some ``uniqueForwardObservations_proven,
    notes := "Already-modelled: JuliaLean.base.multidimensional.unique is instantiated with an effectful result type; no duplicate model is added." }
]

end JuliaLean.Proofs.base.multidimensional.Models2Group3
