import JuliaLean.base.accumulate
import JuliaLean.Registry.Types
import JuliaLean.base.range
import JuliaLean.Reasonable.Array

namespace JuliaLean.Proofs.base.accumulate
set_option maxRecDepth 4096

open JuliaLean JuliaLean.base.accumulate

private def scalarIndex (axes : List (List JInt64)) (indices : List JInt64) : Bool :=
  axes.length == indices.length && (axes.zip indices).all (fun (axis, index) => axis.contains index)

private def readCell (axes : List (List JInt64)) (indices : List JInt64) : AccResult Unit :=
  if scalarIndex axes indices then .ok () else .error (.julia .boundsError)

private def linearIndices (axes : List (List JInt64)) : List JInt64 :=
  JuliaLean.base.range.unitRangeList (JInt.wrap .i64 1)
    (JInt.wrap .i64 ((axes.map List.length).prod : Nat))

/-- A constant-Unit array supplies the complete installed operations interface.
Its scalars and arithmetic cannot fail; checked indexing alone detects unsafe accesses. -/
private def unitArrayOps : AccumulateOps Unit (List (List JInt64)) (List (List JInt64)) JInt64
    Unit Unit Unit Unit Nat where
  arrays := {
    axes := id
    outputAxes := id
    axesEqual := fun a b => a == b
    linearIndices := linearIndices
    outputLinearIndices := linearIndices
    linearIndicesEqual := fun a b => a == b
    isEmpty := fun axes => axes.any List.isEmpty
    isVector := fun axes => axes.length == 1
    get := readCell
    getOutput := readCell
    set := fun axes indices _ => do let _ ← readCell axes indices; pure axes
    getLinear := fun axes index => readCell [linearIndices axes] [index]
    setLinear := fun axes index _ => do let _ ← readCell [linearIndices axes] [index]; pure axes
    copyTo := fun out input => if out == input then .ok out else .error (.dimensionMismatch "axes") }
  apply := fun _ _ _ => .ok ()
  reduceFirst := fun _ _ => .ok ()
  applyInit := fun _ _ _ => .ok ()
  similarPromoted := fun _ input _ => .ok input
  iteratorAccumulate := fun _ input _ => .ok input
  dimPositive := fun dim => decide (0 < dim)
  dimGreaterThan := fun dim rank => decide (rank < dim)
  dimEquals := fun dim rank => dim == rank
  dimToNat := fun dim => .ok dim
  oneDim := 1
  oneIndex := JInt.wrap .i64 1
  indexSucc := fun index => index + JInt.wrap .i64 1
  indexPred := fun index => index - JInt.wrap .i64 1
  indexRange := JuliaLean.base.range.unitRangeList
  prefixFirst := fun _ => ()
  prefixStep := fun _ _ _ => .ok ()
  prefixApply := fun _ _ _ => .ok ()
  prefixCombine := fun _ _ _ => .ok ()
  sumOp := ()
  productOp := ()
  arithmeticStyle := fun _ => .other
  emptyKeywords := ⟨[], none, fun _ => ""⟩

def AccumulateDimsAccessesInBounds : Prop :=
  ∀ (axes : List (List JInt64)) (dim : Nat) (init : Option Unit),
    (∀ axis ∈ axes, ∃ first last, axis = JuliaLean.base.range.unitRangeList first last) →
    accumulateAlongDimension unitArrayOps () axes axes dim init ≠ .error (.julia .boundsError)

private theorem unitRange_nonempty (first last : JInt64) (h : first.val ≤ last.val) :
    ∃ tail, JuliaLean.base.range.unitRangeList first last = first :: tail := by
  unfold JuliaLean.base.range.unitRangeList
  rw [ite_eq_right (by omega)]
  rw [show (last.val - first.val + 1).toNat = (last.val - first.val).toNat + 1 by omega,
    List.range_succ_eq_map, List.map_cons]
  have hz : first + JuliaLean.base.range.jint (0 : Int) = first := by
    apply Subtype.ext
    change wrapInt .i64 (first.val + 0) = first.val
    simpa using wrapInt_of_inRange .i64 first.val first.property
  simp only [Int.natCast_zero] at *
  rw [hz]
  exact ⟨_, rfl⟩

private theorem rest_reads_outside (index bad : JInt64) (tail : List JInt64)
    (hneq : bad ≠ index) :
    accumulateFirstAxisRest unitArrayOps () [[index]] [[index]] () [] (bad :: tail) =
      .error (.julia .boundsError) := by
  have hr : readCell [[index]] [bad] = .error (.julia .boundsError) := by
    simp [readCell, scalarIndex, hneq]
  unfold accumulateFirstAxisRest
  change (do
    let value ← readCell [[index]] [bad]
    let next ← unitArrayOps.apply () () value
    let out ← unitArrayOps.arrays.set [[index]] [bad] next
    accumulateFirstAxisRest unitArrayOps () out [[index]] next [] tail) = _
  rw [hr]
  rfl

private theorem slice_reads_outside (index bad : JInt64) (tail : List JInt64)
    (hneq : bad ≠ index)
    (ht : JuliaLean.base.range.unitRangeList (index + JInt.wrap .i64 1) index = bad :: tail) :
    accumulateFirstAxisSlice unitArrayOps () [[index]] [[index]] [index] [] none =
      .error (.julia .boundsError) := by
  have hr : readCell [[index]] [index] = .ok () := by simp [readCell, scalarIndex]
  have hs : unitArrayOps.arrays.set [[index]] [index] () = .ok [[index]] := by
    change (do let _ ← readCell [[index]] [index]; pure [[index]]) = _
    rw [hr]
    rfl
  change (do
    let value ← readCell [[index]] [index]
    let first ← unitArrayOps.reduceFirst () value
    let out ← unitArrayOps.arrays.set [[index]] [index] first
    accumulateFirstAxisRest unitArrayOps () out [[index]] first []
      (JuliaLean.base.range.unitRangeList (index + JInt.wrap .i64 1) index)) = _
  simp only [hr, hs, show unitArrayOps.reduceFirst () () = .ok () from rfl,
    bind, Except.bind]
  rw [ht]
  exact rest_reads_outside index bad tail hneq

private theorem singleton_reads_outside (index bad : JInt64) (tail : List JInt64)
    (hneq : bad ≠ index)
    (ht : JuliaLean.base.range.unitRangeList (index + JInt.wrap .i64 1) index = bad :: tail) :
    accumulateAlongDimension unitArrayOps () [[index]] [[index]] 1 none =
      .error (.julia .boundsError) := by
  have hs := slice_reads_outside index bad tail hneq ht
  have hp : unitArrayOps.dimPositive 1 = true := rfl
  have ha : unitArrayOps.arrays.axes [[index]] = [[index]] := rfl
  have hb : unitArrayOps.arrays.outputAxes [[index]] = [[index]] := rfl
  have he : unitArrayOps.arrays.axesEqual [[index]] [[index]] = true := by
    simp [unitArrayOps]
  have hg : unitArrayOps.dimGreaterThan 1 1 = false := rfl
  have hn : unitArrayOps.dimToNat 1 = .ok 1 := rfl
  have hd : unitArrayOps.dimEquals 1 1 = true := rfl
  simp [accumulateAlongDimension, hp, ha, hb, he, hg, hn, hd,
    accumulateFirstAxisSlices, cartesianIndices, hs, bind, Except.bind]

set_option maxRecDepth 1000 in
private theorem extreme_axis_reads_outside : accumulateAlongDimension unitArrayOps () [[JInt.typemax .i64]]
    [[JInt.typemax .i64]] 1 none = .error (.julia .boundsError) := by
  have hwrap : JInt.typemax .i64 + JInt.wrap .i64 1 = JInt.typemin .i64 := by decide
  have hneq : JInt.typemin .i64 ≠ JInt.typemax .i64 := by decide
  have rangeHead : ∃ tail, JuliaLean.base.range.unitRangeList
      (JInt.typemax .i64 + JInt.wrap .i64 1) (JInt.typemax .i64) =
        JInt.typemin .i64 :: tail := by
    rw [hwrap]
    exact unitRange_nonempty _ _ (by decide)
  obtain ⟨tail, ht⟩ := rangeHead
  exact singleton_reads_outside _ _ tail hneq ht

theorem accumulateDimsAccessesInBounds_refuted : ¬ AccumulateDimsAccessesInBounds := by
  intro h
  have ha : ∀ axis ∈ ([[JInt.typemax .i64]] : List (List JInt64)),
      ∃ first last, axis = JuliaLean.base.range.unitRangeList first last := by
    intro axis haxis
    have heq : axis = [JInt.typemax .i64] := by simpa using haxis
    subst axis
    exact ⟨JInt.typemax .i64, JInt.typemax .i64, by decide⟩
  exact h [[JInt.typemax .i64]] 1 none ha extreme_axis_reads_outside

open JuliaLean.Reasonable in
/-- Reasonable-input tier of `AccumulateDimsAccessesInBounds`: 1-based `ReasonableAxes` and
an in-rank dimension `1 ≤ dim ≤ axes.length` (the `unitArrayOps` `scalarIndex`
harness checks exact rank equality without Julia's trailing-1 indexing rule). -/
def AccumulateDimsAccessesInBoundsReasonable : Prop :=
  ∀ (axes : List (List JInt64)) (dim : Nat) (init : Option Unit),
    (∃ bounds : List (Int × Int),
      ReasonableAxes bounds ∧
      axes = bounds.map (fun b => JuliaLean.base.range.unitRangeList (JInt.wrap .i64 b.1) (JInt.wrap .i64 b.2))) →
    1 ≤ dim ∧ dim ≤ axes.length →
    (∀ axis ∈ axes, ∃ first last, axis = JuliaLean.base.range.unitRangeList first last) →
    accumulateAlongDimension unitArrayOps () axes axes dim init ≠ .error (.julia .boundsError)

theorem accumulateDimsAccessesInBoundsReasonable_weaken :
    AccumulateDimsAccessesInBounds → AccumulateDimsAccessesInBoundsReasonable :=
  fun h axes dim init _ _ hax => h axes dim init hax

private theorem wrap_i64_val (x : Int) (hlo : -2 ^ 63 ≤ x) (hhi : x ≤ 2 ^ 63 - 1) :
    (JInt.wrap .i64 x).val = x :=
  wrapInt_of_inRange .i64 x (by
    change -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807
    omega)

private theorem jint64_add_val (a b : JInt64)
    (hlo : -2 ^ 63 ≤ a.val + b.val) (hhi : a.val + b.val ≤ 2 ^ 63 - 1) :
    (a + b).val = a.val + b.val := by
  change wrapInt .i64 (a.val + b.val) = a.val + b.val
  exact wrapInt_of_inRange .i64 _ (by
    change -9223372036854775808 ≤ a.val + b.val ∧ a.val + b.val ≤ 9223372036854775807
    omega)

private theorem jint64_sub_val (a b : JInt64)
    (hlo : -2 ^ 63 ≤ a.val - b.val) (hhi : a.val - b.val ≤ 2 ^ 63 - 1) :
    (a - b).val = a.val - b.val := by
  change wrapInt .i64 (a.val - b.val) = a.val - b.val
  exact wrapInt_of_inRange .i64 _ (by
    change -9223372036854775808 ≤ a.val - b.val ∧ a.val - b.val ≤ 9223372036854775807
    omega)

private theorem getLast?_getD_eq_getLast {α : Type} (a : α) (rest : List α) :
    rest.getLast?.getD a = (a :: rest).getLast (List.cons_ne_nil a rest) := by
  cases rest with
  | nil => rfl
  | cons b bs =>
    simp [List.getLast?_eq_some_getLast]

private theorem getLast_map_range {α : Type} (f : Nat → α) (m : Nat) (hm : 0 < m) :
    ((List.range m).map f).getLast (by simp; omega) = f (m - 1) := by
  rw [List.getLast_map, List.getLast_eq_getElem]
  simp

private theorem mem_unitRangeList_one (n : Int) (hn_lo : 1 ≤ n) (hn_hi : n ≤ 2 ^ 31)
    (x : JInt64) (hx_lo : 1 ≤ x.val) (hx_hi : x.val ≤ n) :
    x ∈ JuliaLean.base.range.unitRangeList (JInt.wrap .i64 1) (JInt.wrap .i64 n) := by
  have h1 : (JInt.wrap .i64 1).val = 1 := by decide
  have hn : (JInt.wrap .i64 n).val = n := wrap_i64_val n (by omega) (by omega)
  unfold JuliaLean.base.range.unitRangeList
  rw [if_neg (by omega)]
  refine List.mem_map.mpr ⟨(x.val - 1).toNat, List.mem_range.mpr (by omega), ?_⟩
  apply Subtype.ext
  have hk : (JuliaLean.base.range.jint (((x.val - 1).toNat : Nat) : Int)).val =
      ((x.val - 1).toNat : Int) :=
    wrap_i64_val _ (by omega) (by omega)
  rw [jint64_add_val _ _ (by omega) (by omega), h1, hk]
  omega

private theorem unitRangeList_one_cons (n : Int) (hn_lo : 1 ≤ n) (hn_hi : n ≤ 2 ^ 31) :
    ∃ rest, JuliaLean.base.range.unitRangeList (JInt.wrap .i64 1) (JInt.wrap .i64 n) =
      JInt.wrap .i64 1 :: rest ∧
      rest.getLast?.getD (JInt.wrap .i64 1) = JInt.wrap .i64 n := by
  have h1 : (JInt.wrap .i64 1).val = 1 := by decide
  have hn : (JInt.wrap .i64 n).val = n := wrap_i64_val n (by omega) (by omega)
  obtain ⟨rest, hcons⟩ := unitRange_nonempty (JInt.wrap .i64 1) (JInt.wrap .i64 n) (by omega)
  refine ⟨rest, hcons, ?_⟩
  rw [getLast?_getD_eq_getLast]
  have hne : JuliaLean.base.range.unitRangeList (JInt.wrap .i64 1) (JInt.wrap .i64 n) ≠ [] := by
    rw [hcons]; exact List.cons_ne_nil _ _
  have hlast : (JInt.wrap .i64 1 :: rest).getLast (List.cons_ne_nil _ _) =
      (JuliaLean.base.range.unitRangeList (JInt.wrap .i64 1) (JInt.wrap .i64 n)).getLast hne := by
    congr 1
    exact hcons.symm
  rw [hlast]
  have hdef : JuliaLean.base.range.unitRangeList (JInt.wrap .i64 1) (JInt.wrap .i64 n) =
      (List.range ((JInt.wrap .i64 n).val - (JInt.wrap .i64 1).val + 1).toNat).map
        (fun (k : Nat) => JInt.wrap .i64 1 + JuliaLean.base.range.jint (k : Int)) := by
    unfold JuliaLean.base.range.unitRangeList
    rw [if_neg (by omega)]
  have hpos : 0 < ((JInt.wrap .i64 n).val - (JInt.wrap .i64 1).val + 1).toNat := by omega
  have hgl : (JuliaLean.base.range.unitRangeList (JInt.wrap .i64 1) (JInt.wrap .i64 n)).getLast hne =
      JInt.wrap .i64 1 + JuliaLean.base.range.jint
        ((((JInt.wrap .i64 n).val - (JInt.wrap .i64 1).val + 1).toNat - 1 : Nat) : Int) := by
    simpa only [hdef] using
      getLast_map_range (fun (k : Nat) => JInt.wrap .i64 1 + JuliaLean.base.range.jint (k : Int)) _ hpos
  rw [hgl]
  apply Subtype.ext
  have hk : (JuliaLean.base.range.jint
      ((((JInt.wrap .i64 n).val - (JInt.wrap .i64 1).val + 1).toNat - 1 : Nat) : Int)).val =
      ((((JInt.wrap .i64 n).val - (JInt.wrap .i64 1).val + 1).toNat - 1 : Nat) : Int) :=
    wrap_i64_val _ (by omega) (by omega)
  rw [jint64_add_val _ _ (by omega) (by omega), hk, h1, hn]
  omega

private theorem mem_unitRangeList_two (n : Int) (hn_lo : 1 ≤ n) (hn_hi : n ≤ 2 ^ 31)
    (x : JInt64)
    (hx : x ∈ JuliaLean.base.range.unitRangeList (JInt.wrap .i64 1 + JInt.wrap .i64 1) (JInt.wrap .i64 n)) :
    2 ≤ x.val ∧ x.val ≤ n := by
  have h2 : (JInt.wrap .i64 1 + JInt.wrap .i64 1).val = 2 := by decide
  have hn : (JInt.wrap .i64 n).val = n := wrap_i64_val n (by omega) (by omega)
  unfold JuliaLean.base.range.unitRangeList at hx
  split at hx
  · cases hx
  · obtain ⟨k, hk_range, rfl⟩ := List.mem_map.mp hx
    have hk_lt := List.mem_range.mp hk_range
    have hkj : (JuliaLean.base.range.jint (k : Int)).val = (k : Int) :=
      wrap_i64_val _ (by omega) (by omega)
    rw [jint64_add_val _ _ (by omega) (by omega), h2, hkj]
    omega

private def InAxes (axList : List (List JInt64)) (coords : List JInt64) : Prop :=
  axList.length = coords.length ∧ ∀ p ∈ axList.zip coords, p.2 ∈ p.1

private theorem inAxes_append {a1 a2 : List (List JInt64)} {c1 c2 : List JInt64}
    (h1 : InAxes a1 c1) (h2 : InAxes a2 c2) : InAxes (a1 ++ a2) (c1 ++ c2) := by
  refine ⟨by simp [h1.1, h2.1], ?_⟩
  intro p hp
  rw [List.zip_append h1.1] at hp
  rcases List.mem_append.mp hp with hp | hp
  · exact h1.2 p hp
  · exact h2.2 p hp

private theorem inAxes_singleton {axis : List JInt64} {x : JInt64} (hx : x ∈ axis) :
    InAxes [axis] [x] := by
  refine ⟨rfl, ?_⟩
  intro p hp
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hp
  subst hp
  exact hx

private theorem cartesianIndices_inAxes :
    ∀ (axList : List (List JInt64)) (c : List JInt64),
      c ∈ cartesianIndices axList → InAxes axList c
  | [], c, hc => by
    simp only [cartesianIndices, List.mem_singleton] at hc
    subst hc
    exact ⟨rfl, by simp⟩
  | axis :: rest, c, hc => by
    simp only [cartesianIndices, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨suffix, hsuff, index, hidx, rfl⟩ := hc
    have hrest := cartesianIndices_inAxes rest suffix hsuff
    refine ⟨by simp [hrest.1], ?_⟩
    intro p hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hidx
    · exact hrest.2 p hp

private theorem readCell_ok_of_inAxes {axes : List (List JInt64)} {coords : List JInt64}
    (h : InAxes axes coords) : readCell axes coords = .ok () := by
  have hsc : scalarIndex axes coords = true := by
    unfold scalarIndex
    rw [h.1, beq_self_eq_true, Bool.true_and]
    exact List.all_eq_true.mpr (fun p hp => List.contains_iff_mem.mpr (h.2 p hp))
  simp [readCell, hsc]

private theorem set_ok_of_inAxes {axes : List (List JInt64)} {coords : List JInt64}
    (h : InAxes axes coords) : unitArrayOps.arrays.set axes coords () = .ok axes := by
  change (do let _ ← readCell axes coords; pure axes) = .ok axes
  rw [readCell_ok_of_inAxes h]
  rfl

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β}
    {a : α} {b : β} (hx : x = .ok a) (hf : f a = .ok b) : (x >>= f) = .ok b := by
  rw [hx]
  exact hf

private theorem firstAxisRest_ok (axis : List JInt64) (after : List (List JInt64))
    (tail : List JInt64) (htail : InAxes after tail) :
    ∀ (indices : List JInt64), (∀ i ∈ indices, i ∈ axis) →
      accumulateFirstAxisRest unitArrayOps () (axis :: after) (axis :: after) () tail indices =
        .ok (axis :: after)
  | [], _ => rfl
  | idx :: rest, hall => by
    have hidx : idx ∈ axis := hall idx List.mem_cons_self
    have hin : InAxes (axis :: after) ([idx] ++ tail) :=
      inAxes_append (inAxes_singleton hidx) htail
    unfold accumulateFirstAxisRest
    refine except_bind_ok (readCell_ok_of_inAxes hin) ?_
    refine except_bind_ok rfl ?_
    refine except_bind_ok (set_ok_of_inAxes hin) ?_
    exact firstAxisRest_ok axis after tail htail rest (fun i hi => hall i (List.mem_cons_of_mem _ hi))

private theorem firstAxisSlice_ok (n : Int) (hn_lo : 1 ≤ n) (hn_hi : n ≤ 2 ^ 31)
    (after : List (List JInt64)) (tail : List JInt64) (htail : InAxes after tail)
    (init : Option Unit) :
    let axis := JuliaLean.base.range.unitRangeList (JInt.wrap .i64 1) (JInt.wrap .i64 n)
    accumulateFirstAxisSlice unitArrayOps () (axis :: after) (axis :: after) axis tail init =
      .ok (axis :: after) := by
  intro axis
  obtain ⟨rest, hcons, hlast⟩ := unitRangeList_one_cons n hn_lo hn_hi
  have h1mem : JInt.wrap .i64 1 ∈ axis := by
    dsimp only [axis]; rw [hcons]; exact List.mem_cons_self
  have hin1 : InAxes (axis :: after) ([JInt.wrap .i64 1] ++ tail) :=
    inAxes_append (inAxes_singleton h1mem) htail
  have hinit : initialAccumulator unitArrayOps.applyInit unitArrayOps.reduceFirst () init () = .ok () := by
    cases init <;> rfl
  have hslice : accumulateFirstAxisSlice unitArrayOps () (axis :: after) (axis :: after)
      (JInt.wrap .i64 1 :: rest) tail init = .ok (axis :: after) := by
    unfold accumulateFirstAxisSlice
    refine except_bind_ok (readCell_ok_of_inAxes hin1) ?_
    refine except_bind_ok hinit ?_
    refine except_bind_ok (set_ok_of_inAxes hin1) ?_
    rw [hlast]
    apply firstAxisRest_ok axis after tail htail
    intro x hx
    have ⟨hxlo, hxhi⟩ := mem_unitRangeList_two n hn_lo hn_hi x hx
    exact mem_unitRangeList_one n hn_lo hn_hi x (by omega) hxhi
  simpa only [← hcons] using hslice

private theorem firstAxisSlices_ok (n : Int) (hn_lo : 1 ≤ n) (hn_hi : n ≤ 2 ^ 31)
    (after : List (List JInt64)) (init : Option Unit) :
    ∀ (tails : List (List JInt64)), (∀ t ∈ tails, InAxes after t) →
      let axis := JuliaLean.base.range.unitRangeList (JInt.wrap .i64 1) (JInt.wrap .i64 n)
      accumulateFirstAxisSlices unitArrayOps () (axis :: after) (axis :: after) axis init tails =
        .ok (axis :: after)
  | [], _ => rfl
  | tail :: tails, hall => by
    unfold accumulateFirstAxisSlices
    refine except_bind_ok
      (firstAxisSlice_ok n hn_lo hn_hi after tail (hall tail List.mem_cons_self) init) ?_
    exact firstAxisSlices_ok n hn_lo hn_hi after init tails
      (fun t ht => hall t (List.mem_cons_of_mem _ ht))

private theorem accumulateN_ok (n : Int) (hn_lo : 1 ≤ n) (hn_hi : n ≤ 2 ^ 31)
    (before after : List (List JInt64)) (init : Option Unit) :
    let axis := JuliaLean.base.range.unitRangeList (JInt.wrap .i64 1) (JInt.wrap .i64 n)
    let axes := before ++ [axis] ++ after
    (match init with
     | none => accumulateNNoInit unitArrayOps () axes axes before axis after
     | some v => accumulateNWithInit unitArrayOps () axes axes before axis after v) = .ok axes := by
  intro axis axes
  obtain ⟨rest, hcons, hlast⟩ := unitRangeList_one_cons n hn_lo hn_hi
  have h1mem : JInt.wrap .i64 1 ∈ axis := by dsimp only [axis]; rw [hcons]; exact List.mem_cons_self
  have hinit : initialAccumulator unitArrayOps.applyInit unitArrayOps.reduceFirst () init () = .ok () := by
    cases init <;> rfl
  have hindices : ∀ x ∈ JuliaLean.base.range.unitRangeList
      (JInt.wrap .i64 1 + JInt.wrap .i64 1) (JInt.wrap .i64 n),
      x ∈ axis ∧ x - JInt.wrap .i64 1 ∈ axis := by
    intro x hx
    have ⟨hxlo, hxhi⟩ := mem_unitRangeList_two n hn_lo hn_hi x hx
    have h1val : (JInt.wrap .i64 1).val = 1 := by decide
    have hsub : (x - JInt.wrap .i64 1).val = x.val - 1 :=
      jint64_sub_val x (JInt.wrap .i64 1) (by omega) (by omega)
    exact ⟨mem_unitRangeList_one n hn_lo hn_hi x (by omega) hxhi,
      mem_unitRangeList_one n hn_lo hn_hi (x - JInt.wrap .i64 1) (by omega) (by omega)⟩
  have hcore :
      (match init with
       | none => accumulateNNoInit unitArrayOps () axes axes before (JInt.wrap .i64 1 :: rest) after
       | some v => accumulateNWithInit unitArrayOps () axes axes before (JInt.wrap .i64 1 :: rest) after v) =
      .ok axes := by
    have hsuff0 : ∀ s ∈ cartesianIndices after, InAxes after s := cartesianIndices_inAxes after
    have hrows0 : ∀ r ∈ cartesianIndices before, InAxes before r := cartesianIndices_inAxes before
    cases init with
    | none =>
      unfold accumulateNNoInit
      refine except_bind_ok (a := axes) ?_ ?_
      · generalize cartesianIndices after = suffixes at hsuff0 ⊢
        induction suffixes with
        | nil => rfl
        | cons suffix suffixes ih =>
          refine except_bind_ok (a := axes) ?_ (ih (fun s hs => hsuff0 s (List.mem_cons_of_mem _ hs)))
          have hsuf := hsuff0 suffix List.mem_cons_self
          have hrows := hrows0
          generalize cartesianIndices before = rows at hrows ⊢
          induction rows with
          | nil => rfl
          | cons row rows ihRow =>
            have hpos : InAxes axes (row ++ [JInt.wrap .i64 1] ++ suffix) :=
              inAxes_append (inAxes_append (hrows row List.mem_cons_self) (inAxes_singleton h1mem)) hsuf
            refine except_bind_ok (readCell_ok_of_inAxes hpos) ?_
            refine except_bind_ok rfl ?_
            refine except_bind_ok (set_ok_of_inAxes hpos) ?_
            exact ihRow (fun r hr => hrows r (List.mem_cons_of_mem _ hr))
      · have hsucc : unitArrayOps.indexSucc (JInt.wrap .i64 1) =
            JInt.wrap .i64 1 + JInt.wrap .i64 1 := rfl
        have hrange : unitArrayOps.indexRange = JuliaLean.base.range.unitRangeList := rfl
        rw [hlast, hsucc, hrange]
        have hidx := hindices
        generalize JuliaLean.base.range.unitRangeList (JInt.wrap .i64 1 + JInt.wrap .i64 1)
          (JInt.wrap .i64 n) = axisRest at hidx ⊢
        generalize cartesianIndices after = suffixes at hsuff0 ⊢
        induction suffixes with
        | nil => rfl
        | cons suffix suffixes ih =>
          refine except_bind_ok (a := axes) ?_ (ih (fun s hs => hsuff0 s (List.mem_cons_of_mem _ hs)))
          clear ih
          have hsuf := hsuff0 suffix List.mem_cons_self
          induction axisRest with
          | nil => rfl
          | cons cur curRest ihAxis =>
            refine except_bind_ok (a := axes) ?_
              (ihAxis (fun x hx => hidx x (List.mem_cons_of_mem _ hx)))
            clear ihAxis
            have ⟨hcur, hprev⟩ := hidx cur List.mem_cons_self
            have hrows := hrows0
            generalize cartesianIndices before = rows at hrows ⊢
            induction rows with
            | nil => rfl
            | cons row rows ihRow =>
              have hposPrev : InAxes axes (row ++ [cur - JInt.wrap .i64 1] ++ suffix) :=
                inAxes_append (inAxes_append (hrows row List.mem_cons_self) (inAxes_singleton hprev)) hsuf
              have hposCur : InAxes axes (row ++ [cur] ++ suffix) :=
                inAxes_append (inAxes_append (hrows row List.mem_cons_self) (inAxes_singleton hcur)) hsuf
              refine except_bind_ok (readCell_ok_of_inAxes hposPrev) ?_
              refine except_bind_ok (readCell_ok_of_inAxes hposCur) ?_
              refine except_bind_ok rfl ?_
              refine except_bind_ok (set_ok_of_inAxes hposCur) ?_
              exact ihRow (fun r hr => hrows r (List.mem_cons_of_mem _ hr))
    | some v =>
      unfold accumulateNWithInit
      refine except_bind_ok (a := axes) ?_ ?_
      · generalize cartesianIndices after = suffixes at hsuff0 ⊢
        induction suffixes with
        | nil => rfl
        | cons suffix suffixes ih =>
          refine except_bind_ok (a := axes) ?_ (ih (fun s hs => hsuff0 s (List.mem_cons_of_mem _ hs)))
          have hsuf := hsuff0 suffix List.mem_cons_self
          have hrows := hrows0
          generalize cartesianIndices before = rows at hrows ⊢
          induction rows with
          | nil => rfl
          | cons row rows ihRow =>
            have hpos : InAxes axes (row ++ [JInt.wrap .i64 1] ++ suffix) :=
              inAxes_append (inAxes_append (hrows row List.mem_cons_self) (inAxes_singleton h1mem)) hsuf
            refine except_bind_ok (readCell_ok_of_inAxes hpos) ?_
            refine except_bind_ok rfl ?_
            refine except_bind_ok (set_ok_of_inAxes hpos) ?_
            exact ihRow (fun r hr => hrows r (List.mem_cons_of_mem _ hr))
      · have hsucc : unitArrayOps.indexSucc (JInt.wrap .i64 1) =
            JInt.wrap .i64 1 + JInt.wrap .i64 1 := rfl
        have hrange : unitArrayOps.indexRange = JuliaLean.base.range.unitRangeList := rfl
        rw [hlast, hsucc, hrange]
        have hidx := hindices
        generalize JuliaLean.base.range.unitRangeList (JInt.wrap .i64 1 + JInt.wrap .i64 1)
          (JInt.wrap .i64 n) = axisRest at hidx ⊢
        generalize cartesianIndices after = suffixes at hsuff0 ⊢
        induction suffixes with
        | nil => rfl
        | cons suffix suffixes ih =>
          refine except_bind_ok (a := axes) ?_ (ih (fun s hs => hsuff0 s (List.mem_cons_of_mem _ hs)))
          clear ih
          have hsuf := hsuff0 suffix List.mem_cons_self
          induction axisRest with
          | nil => rfl
          | cons cur curRest ihAxis =>
            refine except_bind_ok (a := axes) ?_
              (ihAxis (fun x hx => hidx x (List.mem_cons_of_mem _ hx)))
            clear ihAxis
            have ⟨hcur, hprev⟩ := hidx cur List.mem_cons_self
            have hrows := hrows0
            generalize cartesianIndices before = rows at hrows ⊢
            induction rows with
            | nil => rfl
            | cons row rows ihRow =>
              have hposPrev : InAxes axes (row ++ [cur - JInt.wrap .i64 1] ++ suffix) :=
                inAxes_append (inAxes_append (hrows row List.mem_cons_self) (inAxes_singleton hprev)) hsuf
              have hposCur : InAxes axes (row ++ [cur] ++ suffix) :=
                inAxes_append (inAxes_append (hrows row List.mem_cons_self) (inAxes_singleton hcur)) hsuf
              refine except_bind_ok (readCell_ok_of_inAxes hposPrev) ?_
              refine except_bind_ok (readCell_ok_of_inAxes hposCur) ?_
              refine except_bind_ok rfl ?_
              refine except_bind_ok (set_ok_of_inAxes hposCur) ?_
              exact ihRow (fun r hr => hrows r (List.mem_cons_of_mem _ hr))
  simpa only [← hcons] using hcore

theorem accumulateDimsAccessesInBoundsReasonable_proven :
    AccumulateDimsAccessesInBoundsReasonable := by
  intro axes dim init ⟨bounds, hbounds, haxes⟩ ⟨hdim_lo, hdim_hi⟩ _
  have hpos : unitArrayOps.dimPositive dim = true := by
    simp [unitArrayOps]
    omega
  have hax1 : unitArrayOps.arrays.axes axes = axes := rfl
  have hax2 : unitArrayOps.arrays.outputAxes axes = axes := rfl
  have heq : unitArrayOps.arrays.axesEqual axes axes = true := by
    simp [unitArrayOps]
  have hnotgt : unitArrayOps.dimGreaterThan dim axes.length = false := by
    simp [unitArrayOps]
    omega
  have htoNat : unitArrayOps.dimToNat dim = .ok dim := rfl
  have hlt : dim - 1 < axes.length := by omega
  have hblt : dim - 1 < bounds.length := by
    rw [haxes, List.length_map] at hlt
    exact hlt
  have hhead : (axes.drop (dim - 1)).head? = some axes[dim - 1] := by
    rw [List.head?_drop, List.getElem?_eq_getElem hlt]
  have hbound : JuliaLean.Reasonable.ReasonableAxis bounds[dim - 1].1 bounds[dim - 1].2 :=
    hbounds.2.1 bounds[dim - 1] (List.getElem_mem hblt)
  have haxisEq : axes[dim - 1] =
      JuliaLean.base.range.unitRangeList (JInt.wrap .i64 1) (JInt.wrap .i64 bounds[dim - 1].2) := by
    simp only [haxes, List.getElem_map, hbound.1]
  have hres_ok : accumulateAlongDimension unitArrayOps () axes axes dim init = .ok axes := by
    unfold accumulateAlongDimension
    simp only [hpos, hax1, hax2, heq, hnotgt, htoNat, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, bind, Except.bind, pure, Except.pure, hhead]
    by_cases hempty : axes[dim - 1].isEmpty
    · simp [hempty]
    · simp only [hempty, Bool.false_eq_true, ↓reduceIte]
      have hn_pos : 1 ≤ bounds[dim - 1].2 := by
        by_cases hzero : bounds[dim - 1].2 = 0
        · exfalso
          have hnil : axes[dim - 1] = [] := by
            rw [haxisEq, hzero]
            decide
          simp [hnil] at hempty
        · have := hbound.2.1; omega
      by_cases hdim1 : dim = 1
      · subst hdim1
        have hdimEq : unitArrayOps.dimEquals 1 1 = true := rfl
        simp only [hdimEq, ↓reduceIte]
        have haxesSplit : axes = axes[0] :: axes.drop 1 := by
          cases axes with
          | nil => simp at hlt
          | cons a as => rfl
        have hfs := firstAxisSlices_ok bounds[0].2 hn_pos hbound.2.2 (axes.drop 1) init
          (cartesianIndices (axes.drop 1)) (cartesianIndices_inAxes (axes.drop 1))
        dsimp only at hfs
        rw [← haxisEq] at hfs
        have hsplit0 : axes[1 - 1] :: axes.drop 1 = axes := haxesSplit.symm
        rw [hsplit0] at hfs
        exact hfs
      · have hdimNe : unitArrayOps.dimEquals dim 1 = false := by
          change (dim == 1) = false
          exact beq_false_of_ne hdim1
        simp only [hdimNe, Bool.false_eq_true, ↓reduceIte]
        have hsplit : axes = axes.take (dim - 1) ++ [axes[dim - 1]] ++ axes.drop dim := by
          have hdrop : axes.drop (dim - 1) = axes[dim - 1] :: axes.drop dim := by
            rw [List.drop_eq_getElem_cons hlt, show dim - 1 + 1 = dim by omega]
          calc axes = axes.take (dim - 1) ++ axes.drop (dim - 1) := (List.take_append_drop (dim - 1) axes).symm
            _ = axes.take (dim - 1) ++ (axes[dim - 1] :: axes.drop dim) := by rw [hdrop]
            _ = axes.take (dim - 1) ++ [axes[dim - 1]] ++ axes.drop dim := by
                rw [List.append_assoc, List.singleton_append]
        have hacc := accumulateN_ok bounds[dim - 1].2 hn_pos hbound.2.2
          (axes.take (dim - 1)) (axes.drop dim) init
        dsimp only at hacc
        rw [← haxisEq, ← hsplit] at hacc
        cases init with
        | none => exact hacc
        | some v => exact hacc
  rw [hres_ok]
  intro hcontra
  cases hcontra

open JuliaLean.Registry

def entriesMemorySafety : List Entry := [
  { id := "memsafety-accumulate-offset-axis-overflow", juliaFile := "base/accumulate.jl"
    juliaFns := ["accumulate!", "_accumulate!", "_accumulaten!"]
    statement := "Every unchecked access computed after the dimensional axis checks remains on the common input and output axis."
    source := "AbstractArray axis invariant; base/accumulate.jl:337-355,374-434"
    status := .refuted, prop := ``AccumulateDimsAccessesInBounds
    thm := some ``accumulateDimsAccessesInBounds_refuted
    rprop := some ``AccumulateDimsAccessesInBoundsReasonable
    rweaken := some ``accumulateDimsAccessesInBoundsReasonable_weaken
    rstatus := .proven, rthm := some ``accumulateDimsAccessesInBoundsReasonable_proven
    issue := "none found (queries: accumulate offset axis overflow; accumulate typemax firstindex; accumulate custom axes bounds; PRs same)"
    notes := "The installed dimensional accumulate method evaluates first(axis)+1 using native wrapping arithmetic. A singleton typemax(Int) axis therefore reaches an out-of-axis read at typemin(Int). Both Julia versions reproduce with forced bounds checks." }
]

end JuliaLean.Proofs.base.accumulate

namespace JuliaLean.Proofs.base.accumulate.Source
open JuliaLean JuliaLean.base.accumulate

abbrev Observe (Error World Arg R : Type) :=
  ExceptT Error (StateT (World × List Arg) Option) R
abbrev Action (Error World R : Type) := World → Option (Except Error R × World)

def record {Error World Arg R : Type} (action : Arg → Action Error World R)
    (arg : Arg) : Observe Error World Arg R :=
  ExceptT.mk <| StateT.mk fun (before, log) =>
    (action arg before).map fun (result, after) => (result, (after, log ++ [arg]))

def ConservesCall {Arg R : Type} (expected : Arg)
    (execute : {Error World : Type} → (Arg → Observe Error World Arg R) → Observe Error World Arg R) : Prop :=
  ∀ (Error World : Type) (action : Arg → Action Error World R) (before : World),
    match execute (record action) (before, []) with
    | none => action expected before = none
    | some (result, (after, calls)) =>
      calls = [expected] ∧ action expected before = some (result, after)

private theorem conservesCall_direct {Arg R : Type} (expected : Arg) :
    ConservesCall (R := R) expected (fun selected => selected expected) := by
  intro Error World action before
  dsimp [record, ExceptT.mk, StateT.mk]
  cases h : action expected before with
  | none => rfl
  | some result => rcases result with ⟨result, after⟩; exact ⟨rfl, rfl⟩

def FrontendArgumentsAndEffects : Prop :=
  (∀ (Op A B D R : Type) (sum : Op) (out : B) (input : A) (dim : D),
    ConservesCall (R := R) (sum, out, input, some dim)
      (fun selected => JuliaLean.base.accumulate.Source.cumsumBangArray
        (fun op out input dims => selected (op, out, input, dims)) sum out input dim)) ∧
  (∀ (A B D R : Type) (out : B) (input : A) (dim : D),
    ConservesCall (R := R) (out, input, dim, AccumulationArithmeticStyle.rounds)
      (fun selected => JuliaLean.base.accumulate.Source.cumsumDimUnknown
        (fun out input dim style => selected (out, input, dim, style)) out input dim)) ∧
  (∀ (A R : Type) (input : A), ConservesCall (R := R) (input, JInt.lit .i64 1)
      (fun selected => JuliaLean.base.accumulate.Source.cumsumVectorDefault
        (fun input dim => selected (input, dim)) input)) ∧
  (∀ (Op A R : Type) (sum : Op) (input : A), ConservesCall (R := R) (sum, input)
      (fun selected => JuliaLean.base.accumulate.Source.cumsumIterator
        (fun op input => selected (op, input)) sum input)) ∧
  (∀ (Op A B D R : Type) (product : Op) (out : B) (input : A) (dim : D),
    ConservesCall (R := R) (product, out, input, some dim)
      (fun selected => JuliaLean.base.accumulate.Source.cumprodBangArray
        (fun op out input dims => selected (op, out, input, dims)) product out input dim)) ∧
  (∀ (A B R : Type) (out : B) (input : A), ConservesCall (R := R) (out, input, JInt.lit .i64 1)
      (fun selected => JuliaLean.base.accumulate.Source.cumprodBangVector
        (fun out input dim => selected (out, input, dim)) out input)) ∧
  (∀ (Op A D R : Type) (product : Op) (input : A) (dim : D),
    ConservesCall (R := R) (product, input, some dim)
      (fun selected => JuliaLean.base.accumulate.Source.cumprodArray
        (fun op input dims => selected (op, input, dims)) product input dim)) ∧
  (∀ (A R : Type) (input : A), ConservesCall (R := R) (input, JInt.lit .i64 1)
      (fun selected => JuliaLean.base.accumulate.Source.cumprodVectorDefault
        (fun input dim => selected (input, dim)) input)) ∧
  (∀ (Op A R : Type) (product : Op) (input : A), ConservesCall (R := R) (product, input)
      (fun selected => JuliaLean.base.accumulate.Source.cumprodIterator
        (fun op input => selected (op, input)) product input))

theorem frontendArgumentsAndEffects_proven : FrontendArgumentsAndEffects := by
  unfold FrontendArgumentsAndEffects
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> exact conservesCall_direct _

abbrev Effect (Error World : Type) := ExceptT Error (StateM World)

def DimensionBranching : Prop :=
  ∀ (Error World Op A B D R : Type) (equal : D → JInt .i64 → Effect Error World Bool)
    (scan : Op → B → A → Effect Error World R) (copyTo : B → A → Effect Error World R)
    (op : Op) (out : B) (input : A) (dim : D) (before after : World),
    (∀ (answer : Bool), equal dim (JInt.lit .i64 1) before = (.ok answer, after) →
      JuliaLean.base.accumulate.Source.cumsumDimRounds (fun dim one => do
        pure (.inl (← equal dim one) : Bool ⊕ Empty))
        (fun _ _ (invalid : Empty) => nomatch invalid) scan copyTo op out input dim before =
        (if answer then scan op out input after else copyTo out input after) ∧
      JuliaLean.base.accumulate.Source.cumsumDimGeneric (fun dim one => do
        pure (.inl (← equal dim one) : Bool ⊕ Empty))
        (fun _ _ (invalid : Empty) => nomatch invalid) scan copyTo op out input dim before =
        (if answer then scan op out input after else copyTo out input after)) ∧
    (∀ error, equal dim (JInt.lit .i64 1) before = (.error error, after) →
      JuliaLean.base.accumulate.Source.cumsumDimRounds (fun dim one => do
        pure (.inl (← equal dim one) : Bool ⊕ Empty))
        (fun _ _ (invalid : Empty) => nomatch invalid) scan copyTo op out input dim before = (.error error, after) ∧
      JuliaLean.base.accumulate.Source.cumsumDimGeneric (fun dim one => do
        pure (.inl (← equal dim one) : Bool ⊕ Empty))
        (fun _ _ (invalid : Empty) => nomatch invalid) scan copyTo op out input dim before = (.error error, after))

theorem dimensionBranching_proven : DimensionBranching := by
  intro Error World Op A B D R equal scan copyTo op out input dim before after
  constructor
  · intro answer h
    cases answer <;> simp [JuliaLean.base.accumulate.Source.cumsumDimRounds,
      JuliaLean.base.accumulate.Source.cumsumDimGeneric, bind, ExceptT.bind, ExceptT.bindCont,
      ExceptT.mk, StateT.mk, StateT.bind, pure, ExceptT.pure, StateT.pure, h]
  · intro error h
    simp [JuliaLean.base.accumulate.Source.cumsumDimRounds,
      JuliaLean.base.accumulate.Source.cumsumDimGeneric, bind, ExceptT.bind, ExceptT.bindCont,
      ExceptT.mk, StateT.mk, StateT.bind, pure, ExceptT.pure, StateT.pure, h]

def FrontendFirstFailure : Prop :=
  (∀ (Error World Op A B Ty R D : Type)
    (promote : Op → A → Effect Error World Ty) (similar : A → Ty → Effect Error World B)
    (scan : Op → B → A → Effect Error World R) (sumscan : B → A → D → Effect Error World R)
    (op : Op) (input : A) (dim : D) (before after : World) (error : Error),
    promote op input before = (.error error, after) →
      JuliaLean.base.accumulate.Source.accumulatePairwise promote similar scan op input before = (.error error, after) ∧
      JuliaLean.base.accumulate.Source.cumsumArray promote similar sumscan op input dim before = (.error error, after)) ∧
  (∀ (Error World A B D Ty Style R : Type)
    (eltype : B → Effect Error World Ty) (style : Ty → Effect Error World Style)
    (scan : B → A → D → Style → Effect Error World R)
    (out : B) (input : A) (dim : D) (before after : World) (error : Error),
    eltype out before = (.error error, after) →
      JuliaLean.base.accumulate.Source.cumsumBangVector eltype style scan out input dim before = (.error error, after))

theorem frontendFirstFailure_proven : FrontendFirstFailure := by
  constructor
  · intro Error World Op A B Ty R D promote similar scan sumscan op input dim before after error h
    simp [JuliaLean.base.accumulate.Source.accumulatePairwise,
      JuliaLean.base.accumulate.Source.cumsumArray, bind, ExceptT.bind, ExceptT.bindCont,
      ExceptT.mk, StateT.mk, StateT.bind, pure, StateT.pure, h]
  · intro Error World A B D Ty Style R eltype style scan out input dim before after error h
    simp [JuliaLean.base.accumulate.Source.cumsumBangVector, bind, ExceptT.bind, ExceptT.bindCont,
      ExceptT.mk, StateT.mk, StateT.bind, pure, StateT.pure, h]

def EmptyVectorPreservesOutput : Prop :=
  ∀ (Error World Op A B X Y Init : Type)
    (isempty : A → Effect Error World Bool) (first : A → Effect Error World X)
    (reduceFirst : Op → X → Effect Error World Y) (apply : Op → Init → X → Effect Error World Y)
    (scan : Op → B → Y → A → JInt .i64 → Effect Error World B)
    (op : Op) (out : B) (input : A) (init : Init) (before after : World),
    isempty input before = (.ok true, after) →
      JuliaLean.base.accumulate.Source.accumulateVectorNoInit isempty first reduceFirst scan op out input before = (.ok out, after) ∧
      JuliaLean.base.accumulate.Source.accumulateVectorWithInit isempty first apply scan op out input init before = (.ok out, after)

theorem emptyVectorPreservesOutput_proven : EmptyVectorPreservesOutput := by
  intro Error World Op A B X Y Init isempty first reduceFirst apply scan op out input init before after h
  simp [JuliaLean.base.accumulate.Source.accumulateVectorNoInit,
    JuliaLean.base.accumulate.Source.accumulateVectorWithInit, bind, ExceptT.bind, ExceptT.bindCont,
    ExceptT.mk, StateT.mk, StateT.bind, pure, ExceptT.pure, StateT.pure, h]

def MissingDimensionRejects : Prop :=
  ∀ (World Op A B Init R : Type) (op : Op) (out : B) (input : A) (init : Option Init) (world : World),
    JuliaLean.base.accumulate.Source.accumulateDimensionsMissing
      (m := Effect AccumulateError World) (R := R) op out input init world =
        (.error (.julia (.argumentError "Keyword argument dims must be provided for multidimensional arrays")), world)

theorem missingDimensionRejects_proven : MissingDimensionRejects := by
  intros World Op A B Init R op out input init world
  rfl

def InferenceHelpersEmptyAndNeutral : Prop :=
  (∀ (World Op Iter X IterState Init R : Type)
    (iterate : Iter → Effect AccumulateError World (Option (X × IterState)))
    (isnothing : Init → Effect AccumulateError World Bool)
    (reduceFirst : Op → X → Effect AccumulateError World R)
    (apply : Op → Init → X → Effect AccumulateError World R)
    (op : Op) (values : Iter) (init : Init) (before after : World),
    iterate values before = (.ok none, after) →
      JuliaLean.base.accumulate.Source.runF iterate isnothing reduceFirst apply op values init before =
        (.error (.julia (.argumentError "No value arguments present")), after)) ∧
  (∀ (Op X R : Type) (op : Op) (values : List X) (initial : R),
    JuliaLean.base.accumulate.Source.runH
      (fun _ current _ => (pure current : AccResult R)) op values initial = .ok initial)

theorem inferenceHelpersEmptyAndNeutral_proven : InferenceHelpersEmptyAndNeutral := by
  constructor
  · intro World Op Iter X IterState Init R iterate isnothing reduceFirst apply op values init before after h
    simp [JuliaLean.base.accumulate.Source.runF, bind, ExceptT.bind, ExceptT.bindCont,
      ExceptT.mk, StateT.bind, pure, StateT.pure, throw, throwThe, MonadExceptOf.throw, h]
  · intro Op X R op values initial
    induction values generalizing initial with
    | nil => rfl
    | cons value rest ih =>
      simpa [JuliaLean.base.accumulate.Source.runH, List.forIn_cons, bind, Except.bind,
        pure, Except.pure] using ih initial

abbrev ConditionEffect (Error World : Type) := ExceptT Error (StateT World Option)

def NonBooleanConditionPrimitive : Prop :=
  ∀ (Error World Op A B D R Other : Type)
    (equal : D → JInt .i64 → ConditionEffect Error World (Bool ⊕ Other))
    (primitive : String → JuliaLean.base.accumulate.Source.ConditionExpectedType →
      Other → ConditionEffect Error World Empty)
    (scan : Op → B → A → ConditionEffect Error World R)
    (copyTo : B → A → ConditionEffect Error World R)
    (op : Op) (out : B) (input : A) (dim : D) (invalid : Other)
    (before middle after : World) (error : Error),
    equal dim (JInt.lit .i64 1) before = some (.ok (.inr invalid), middle) →
    primitive "if" .boolean invalid middle = some (.error error, after) →
      JuliaLean.base.accumulate.Source.cumsumDimRounds equal primitive scan copyTo op out input dim before =
        some (.error error, after) ∧
      JuliaLean.base.accumulate.Source.cumsumDimGeneric equal primitive scan copyTo op out input dim before =
        some (.error error, after)

theorem nonBooleanConditionPrimitive_proven : NonBooleanConditionPrimitive := by
  intro Error World Op A B D R Other equal primitive scan copyTo op out input dim invalid
    before middle after error he hp
  simp [JuliaLean.base.accumulate.Source.cumsumDimRounds,
    JuliaLean.base.accumulate.Source.cumsumDimGeneric, bind, ExceptT.bind, ExceptT.bindCont,
    ExceptT.mk, StateT.bind, StateT.mk, pure, ExceptT.pure, StateT.pure, he, hp]

open JuliaLean.Registry

def entries : List Entry := [
  { id := "accumulate-nonboolean-dimension-condition", juliaFile := "base/accumulate.jl",
    juliaFns := ["_cumsum!@59", "_cumsum!@65"],
    statement := "A non-Bool result of the dimension comparison invokes jl_type_error with context if, expected Bool and the actual offending result before either accumulation or copying. The runtime primitive's complete exception and resulting state are preserved.",
    source := "base/accumulate.jl:59-61,65-67; base/missing.jl:74-76; src/interpreter.c:gotoifnot @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``NonBooleanConditionPrimitive, thm := some ``nonBooleanConditionPrimitive_proven,
    notes := "The internal dim argument is untyped; a Missing comparison can validly produce a non-Bool. jl_type_error is the named noreturn runtime primitive, typed m Empty, with all original inputs retained." },
  { id := "accumulate-frontend-arguments-and-effects", juliaFile := "base/accumulate.jl",
    juliaFns := ["cumsum!@51", "_cumsum!@62", "cumsum@149", "cumsum@150", "cumprod!@161", "cumprod!@172", "cumprod@196", "cumprod@230", "cumprod@231"],
    statement := "Cumulative-operation frontends preserve the selected operation, original input and output objects, explicit dimension keyword or native default dimension, arithmetic-rounds tag, and the selected call's complete result, exception, state and divergence.",
    source := "base/accumulate.jl:51-52,62-64,149-150,161-162,172,196-198,230-231 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``FrontendArgumentsAndEffects, thm := some ``frontendArgumentsAndEffects_proven },
  { id := "accumulate-dimensional-scan-dispatch", juliaFile := "base/accumulate.jl",
    juliaFns := ["_cumsum!@59", "_cumsum!@65"],
    statement := "The selected dimension comparison receives native Int one; a true result selects accumulation and a false result selects copying, each with the original objects and comparison post-state. Comparison errors stop before either branch with their exact post-state.",
    source := "base/accumulate.jl:59-61,65-67 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``DimensionBranching, thm := some ``dimensionBranching_proven },
  { id := "accumulate-frontend-first-failure", juliaFile := "base/accumulate.jl",
    juliaFns := ["accumulate_pairwise@38", "cumsum!@54", "cumsum@116"],
    statement := "A failing selected result-type query stops allocation and accumulation, and a failing selected output-element-type query stops arithmetic-style dispatch. The exact exception and every mutation before the failure are preserved.",
    source := "base/accumulate.jl:38-41,54-57,116-119 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``FrontendFirstFailure, thm := some ``frontendFirstFailure_proven },
  { id := "accumulate-empty-vector-preserves-output", juliaFile := "base/accumulate.jl",
    juliaFns := ["_accumulate!@362", "_accumulate!@368"],
    statement := "When the selected emptiness check reports an empty vector, accumulation returns the exact original output after that check, without reading an element, invoking the operation or storing a value, with or without an initial value.",
    source := "base/accumulate.jl:362-366,368-372 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``EmptyVectorPreservesOutput, thm := some ``emptyVectorPreservesOutput_proven },
  { id := "accumulate-missing-dimension-argument-error", juliaFile := "base/accumulate.jl",
    juliaFns := ["_accumulate!@358"],
    statement := "The multidimensional no-dimension fallback raises ArgumentError with its documented instruction to supply dims, without changing ambient state, for every operation, array and optional initial value.",
    source := "base/accumulate.jl:358-360 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``MissingDimensionRejects, thm := some ``missingDimensionRejects_proven }
]
end JuliaLean.Proofs.base.accumulate.Source

namespace JuliaLean.Proofs.base.accumulate

def entries : List JuliaLean.Registry.Entry := entriesMemorySafety ++ Source.entries

end JuliaLean.Proofs.base.accumulate
