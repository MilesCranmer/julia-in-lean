import JuliaLean.Proofs.base.multidimensional.cartesian_arithmetic

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean JuliaLean.base.multidimensional JuliaLean.Registry
section

namespace Models1Group6.Topic9Group19
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6

set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

theorem permIntValue (n : Nat) (hn : n < 32) : (int (n : Int)).val = (n : Int) := by
  change wrapInt .i64 (n : Int) = (n : Int)
  exact wrapInt_of_inRange .i64 (n : Int) (by
    change -9223372036854775808 ≤ (n : Int) ∧ (n : Int) ≤ 9223372036854775807
    omega)

theorem permTupleGetAt {α : Type} (xs : List α) (default : α) (k : Nat)
    (hk : k < xs.length) (hlen : xs.length < 32) :
    tupleGet xs (int ((k + 1 : Nat) : Int)) = .ok (xs[k]?.getD default) := by
  have hv := permIntValue (k + 1) (by omega)
  simp only [tupleGet, hv]
  have hlo : 1 ≤ ((k + 1 : Nat) : Int) := by omega
  simp only [hlo, ite_true, Int.toNat_natCast, Nat.add_sub_cancel,
    List.getElem?_eq_getElem hk, Option.getD_some]

theorem permTupleGetAtIndex {α : Type} (xs : List α) (default : α) (k : Nat)
    (hk : k < xs.length) (hlen : xs.length < 32) :
    tupleGet xs (int ((k : Int) + 1)) = .ok (xs[k]?.getD default) := by
  simpa only [Int.natCast_add, Int.natCast_one] using permTupleGetAt xs default k hk hlen

theorem permIntSuccessor (k : Nat) (hk : k + 1 < 32) :
    (int ((k : Int) + 1)).val = Int.ofNat (k + 1) := by
  simpa only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_one] using permIntValue (k + 1) hk

theorem permMapRangeGet {α : Type} (xs : List α) (default : α) :
    (List.range xs.length).map (fun k => xs[k]?.getD default) = xs := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range]
  · intro i hleft hright
    simp only [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hright,
      Option.getD_some]

theorem permFoldCongr {α β : Type} (xs : List α) (f g : β → α → Result β)
    (h : ∀ b x, x ∈ xs → f b x = g b x) (initial : β) :
    xs.foldlM f initial = xs.foldlM g initial := by
  induction xs generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldlM_cons]
    rw [h initial x (by simp only [List.mem_cons, true_or])]
    congr 1
    funext b
    apply ih
    intro b x hx
    exact h b x (List.mem_cons_of_mem _ hx)

theorem permFoldMap {α β γ : Type} (xs : List α) (f : α → β)
    (g : γ → β → Result γ) (initial : γ) :
    (xs.map f).foldlM g initial = xs.foldlM (fun b x => g b (f x)) initial := by
  induction xs generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldlM_cons]
    congr 1
    funext b
    exact ih b

theorem permFoldOr {α : Type} (xs : List α) (p : α → Bool) (initial : Bool) :
    xs.foldl (fun b x => b || p x) initial = (initial || xs.any p) := by
  induction xs generalizing initial with
  | nil => cases initial <;> rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.any_cons, ih, Bool.or_assoc]

theorem permFoldAnd {α : Type} (xs : List α) (p : α → Bool) (initial : Bool) :
    xs.foldl (fun b x => b && p x) initial = (initial && xs.all p) := by
  induction xs generalizing initial with
  | nil => cases initial <;> rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]

theorem permNodupSubset {α : Type} [DecidableEq α] (xs ys : List α)
    (hnd : xs.Nodup) (hsub : xs ⊆ ys) (hlen : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have hy : ys = [] := List.length_eq_zero_iff.mp hlen.symm
    subst ys
    exact List.Perm.refl []
  | cons x xs ih =>
    have hm : x ∈ ys := hsub (by simp only [List.mem_cons, true_or])
    have hnd' := List.nodup_cons.mp hnd
    have hsub' : xs ⊆ ys.erase x := by
      intro y hy
      apply (List.mem_erase_of_ne (by intro he; subst y; exact hnd'.1 hy)).mpr
      exact hsub (List.mem_cons_of_mem _ hy)
    have hlen' : xs.length = (ys.erase x).length := by
      rw [List.length_erase_of_mem hm]
      simp only [List.length_cons] at hlen
      omega
    exact (List.Perm.cons x (ih (ys.erase x) hnd'.2 hsub' hlen')).trans
      (List.perm_cons_erase hm).symm

theorem permExpectedNodup (n : Nat) :
    ((List.range n).map (fun k => Int.ofNat (k + 1))).Nodup := by
  apply List.pairwise_map.mpr
  apply (List.nodup_range).imp
  intro a b hne he
  apply hne
  exact Nat.add_right_cancel (Int.ofNat.inj he)

def permInnerStep (xs : CI) (i : I64) (seen : Bool) (k : Nat) : Result Bool := do
  if seen then return true
  let value ← tupleGet xs (int ((k : Int) + 1))
  return JuliaLean.base.int.eq value i

theorem permInnerStepCorrect (xs : CI) (i : I64) (seen : Bool) (k : Nat)
    (hk : k < xs.length) (hlen : xs.length < 32) :
    permInnerStep xs i seen k =
      .ok (seen || decide ((xs[k]?.getD (int 0)).val = i.val)) := by
  cases seen with
  | false =>
    change (tupleGet xs (int ((k : Int) + 1)) >>= fun value =>
      Except.ok (JuliaLean.base.int.eq value i)) =
        Except.ok (decide ((xs[k]?.getD (int 0)).val = i.val))
    rw [permTupleGetAtIndex xs (int 0) k hk hlen]
    exact congrArg Except.ok (nb_eq (xs[k]?.getD (int 0)) i)
  | true => rfl

theorem permInnerRangeFold (xs : CI) (hlen : xs.length < 32) (i : I64) (initial : Bool) :
    (List.range xs.length).foldlM (permInnerStep xs i) initial =
      .ok (initial || xs.any (fun value => decide (value.val = i.val))) := by
  have hc := permFoldCongr (List.range xs.length) (permInnerStep xs i)
    (fun seen k => .ok (seen || decide ((xs[k]?.getD (int 0)).val = i.val)))
    (fun seen k hk => permInnerStepCorrect xs i seen k (List.mem_range.mp hk) hlen) initial
  rw [hc, ← permFoldMap (List.range xs.length) (fun k => xs[k]?.getD (int 0))
      (fun seen value => .ok (seen || decide (value.val = i.val))) initial,
    permMapRangeGet]
  change xs.foldlM (fun seen value => pure (seen || decide (value.val = i.val))) initial = _
  rw [List.foldlM_pure, permFoldOr]
  rfl

theorem permInnerFold (xs : CI) (hn : 0 < xs.length) (hlen : xs.length < 32)
    (i : I64) (initial : Bool) :
    tupleFoldOneTo (fun seen j => do
      if seen then return true
      let value ← tupleGet xs j
      return JuliaLean.base.int.eq value i) initial xs.length =
      .ok (initial || xs.any (fun value => decide (value.val = i.val))) := by
  have hn0 : xs.length ≠ 0 := by omega
  simp only [tupleFoldOneTo, hn0, ite_false]
  exact permInnerRangeFold xs hlen i initial

theorem permExpectedMembership (xs : CI) :
    (List.range xs.length).all (fun k =>
      xs.any (fun value => decide (value.val = Int.ofNat (k + 1)))) =
        decide ((xs.map (·.val)).Perm
          ((List.range xs.length).map (fun k => Int.ofNat (k + 1)))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    apply List.Perm.symm
    apply permNodupSubset _ _ (permExpectedNodup _)
    · intro value hv
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
      obtain ⟨x, hx, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp h k hk)
      exact List.mem_map.mpr ⟨x, hx, of_decide_eq_true he⟩
    · simp only [List.length_map, List.length_range]
  · intro h
    apply List.all_eq_true.mpr
    intro k hk
    have hm : Int.ofNat (k + 1) ∈ xs.map (·.val) :=
      h.symm.subset (List.mem_map.mpr ⟨k, hk, rfl⟩)
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
    exact List.any_eq_true.mpr ⟨x, hx, decide_eq_true he⟩

theorem permGeneralFold (xs : CI) (hn : 0 < xs.length) (hlen : xs.length < 32) :
    tupleFoldOneTo (fun all i => do
      let found ← tupleFoldOneTo (fun seen j => do
        if seen then return true
        let value ← tupleGet xs j
        return JuliaLean.base.int.eq value i) false xs.length
      return Bool.and all found) true xs.length =
        .ok (decide ((xs.map (·.val)).Perm
          ((List.range xs.length).map (fun k => Int.ofNat (k + 1))))) := by
  have hn0 : xs.length ≠ 0 := by omega
  rw [tupleFoldOneTo]
  simp only [hn0, ite_false]
  rw [permFoldCongr (List.range xs.length) _
    (fun all k => .ok (all && xs.any (fun value => decide (value.val = Int.ofNat (k + 1))))) ?_ true]
  · change (List.range xs.length).foldlM
      (fun all k => pure (all && xs.any (fun value => decide (value.val = Int.ofNat (k + 1))))) true = _
    rw [List.foldlM_pure, permFoldAnd]
    simp only [Bool.true_and, permExpectedMembership]
    rfl
  · intro all k hk
    rw [permInnerFold xs hn hlen (int ((k : Int) + 1)) false]
    simp only [Bool.false_or, bind, Except.bind, pure, Except.pure]
    rw [permIntSuccessor k (by have := List.mem_range.mp hk; omega)]

theorem permShortTupleCorrect :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.ShortTuplePermutationCorrect := by
  intro permutation
  rcases permutation with ⟨xs, hlen⟩
  change ispermShortTuple ⟨xs, hlen⟩ = .ok (decide ((xs.map (·.val)).Perm
    ((List.range xs.length).map (fun k => Int.ofNat (k + 1)))))
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil =>
      rw [← permExpectedMembership [a]]
      simp only [ispermShortTuple, nb_eq]
      change (Except.ok (decide (a.val = 1)) : Result Bool) =
        Except.ok ((decide (a.val = 1) || false) && true)
      simp only [Bool.or_false, Bool.and_true]
    | cons b xs =>
      cases xs with
      | nil =>
        rw [← permExpectedMembership [a, b]]
        simp only [ispermShortTuple, nb_eq]
        change (Except.ok ((decide (a.val = 1) && decide (b.val = 2)) ||
            (decide (a.val = 2) && decide (b.val = 1))) : Result Bool) =
          Except.ok (((decide (a.val = 1) || (decide (b.val = 1) || false))) &&
            ((decide (a.val = 2) || (decide (b.val = 2) || false)) && true))
        by_cases ha1 : a.val = 1 <;> by_cases ha2 : a.val = 2 <;>
          by_cases hb1 : b.val = 1 <;> by_cases hb2 : b.val = 2
        all_goals first | omega | simp only [ha1, ha2, hb1, hb2, decide_true, decide_false,
          Bool.or_false, Bool.false_or, Bool.and_true, Bool.true_and, Bool.false_and,
          Bool.and_false, Bool.or_true, Bool.true_or]
        all_goals rfl
      | cons c xs =>
        exact permGeneralFold (a :: b :: c :: xs) (by simp only [List.length_cons]; omega) hlen

theorem permEntriesPositive (permutation : ShortIntTuple)
    (hp : JuliaLean.Proofs.base.multidimensional.Models1Group6.ShortTuplePermutation permutation)
    (i : I64) (hi : i ∈ permutation.val) : 1 ≤ i.val := by
  have hm := hp.subset (List.mem_map.mpr ⟨i, hi, rfl⟩)
  obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
  rw [← he]
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_one]
  omega

theorem permMapRangeZip {α β : Type} (xs : List α) (ys : List β)
    (defaultA : α) (defaultB : β) (hlen : xs.length = ys.length) :
    (List.range ys.length).map (fun k => (xs[k]?.getD defaultA, ys[k]?.getD defaultB)) =
      xs.zip ys := by
  rw [← List.zip_map']
  rw [permMapRangeGet]
  have hx : (List.range ys.length).map (fun k => xs[k]?.getD defaultA) = xs := by
    rw [← hlen]
    exact permMapRangeGet xs defaultA
  rw [hx]

theorem permSourceLookup {α : Type} (xs : List α) (i : I64) (hi : 1 ≤ i.val) :
    tupleGet xs i =
      match xs[(i.val - 1).toNat]? with
      | none => .error .boundsError
      | some x => .ok x := by
  have he : i.val.toNat - 1 = (i.val - 1).toNat := by omega
  simp only [tupleGet, hi, ite_true, he]
  cases xs[(i.val - 1).toNat]? <;> rfl

theorem permForInCongr {α β : Type} (xs : List α)
    (f g : α → β → Result (ForInStep β))
    (h : ∀ x, x ∈ xs → ∀ b, f x b = g x b) (initial : β) :
    forIn xs initial f = forIn xs initial g := by
  induction xs generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons]
    rw [h x (by simp only [List.mem_cons, true_or]) initial]
    cases hg : g x initial with
    | error error => rfl
    | ok step =>
      cases step with
      | done b => rfl
      | yield b =>
        apply ih
        intro y hy b
        exact h y (List.mem_cons_of_mem _ hy) b

def permOutcomeResult (outcomes : List (Result Bool)) : Result Unit :=
  match outcomes.find? (fun outcome => match outcome with
    | .ok true => false
    | _ => true) with
  | none => .ok ()
  | some (.ok _) => .error (.dimensionMismatch "destination tensor of incorrect size")
  | some (.error error) => .error error

theorem permOutcomeForIn (outcomes : List (Result Bool)) :
    (do
      for outcome in outcomes do
        if !(← outcome) then
          throw (.dimensionMismatch "destination tensor of incorrect size")
      return () : Result Unit) = permOutcomeResult outcomes := by
  induction outcomes with
  | nil => rfl
  | cons outcome outcomes ih =>
    cases outcome with
    | error error => rfl
    | ok b =>
      cases b with
      | false => rfl
      | true =>
        simpa only [List.forIn_cons, bind, Except.bind, pure, Except.pure,
          Bool.not_true, Bool.false_eq_true, ite_false, permOutcomeResult,
          List.find?_cons] using ih

def permAxisOutcome {Axis : Type} (axisEqual : Axis → Axis → Result Bool)
    (source : List Axis) (pair : Axis × I64) : Result Bool :=
  match source[(pair.2.val - 1).toNat]? with
  | none => .error .boundsError
  | some sourceAxis => axisEqual pair.1 sourceAxis

theorem permIndexedAxisComparisons {Axis : Type} (axisEqual : Axis → Axis → Result Bool)
    (destination source : List Axis) (permutation : ShortIntTuple) (default : Axis)
    (hlen : destination.length = permutation.val.length)
    (hpositive : ∀ i ∈ permutation.val, 1 ≤ i.val) :
    (do
      for dimension in JuliaLean.base.tuple.keysTuple permutation.val do
        let i := int dimension
        let destinationAxis ← tupleGet destination i
        let sourceDimension ← tupleGet permutation.val i
        let sourceAxis ← tupleGet source sourceDimension
        if !(← axisEqual destinationAxis sourceAxis) then
          throw (.dimensionMismatch "destination tensor of incorrect size")
      return () : Result Unit) =
      permOutcomeResult ((destination.zip permutation.val).map (permAxisOutcome axisEqual source)) := by
  rw [← permOutcomeForIn]
  rw [← permMapRangeZip destination permutation.val default (int 0) hlen]
  simp only [JuliaLean.base.tuple.keysTuple, JuliaLean.base.tuple.oneTo,
    JuliaLean.base.tuple.lengthTuple, List.forIn_map]
  apply congrArg (fun (action : Result PUnit) => action >>= fun _ => pure ())
  apply permForInCongr
  intro k hk state
  have hk' : k < permutation.val.length := List.mem_range.mp hk
  rw [permTupleGetAt destination default k (by omega) (by simpa only [hlen] using permutation.property),
    permTupleGetAt permutation.val (int 0) k hk' permutation.property]
  change (do
      let sourceAxis ← tupleGet source (permutation.val[k]?.getD (int 0))
      let equal ← axisEqual (destination[k]?.getD default) sourceAxis
      if !equal then throw (.dimensionMismatch "destination tensor of incorrect size")
      pure (ForInStep.yield PUnit.unit) : Result (ForInStep PUnit)) = _
  have hm : permutation.val[k]?.getD (int 0) ∈ permutation.val := by
    simp only [List.getElem?_eq_getElem hk', Option.getD_some]
    exact List.getElem_mem hk'
  rw [permSourceLookup source _ (hpositive _ hm)]
  unfold permAxisOutcome
  cases source[((permutation.val[k]?.getD (int 0)).val - 1).toNat]? <;> rfl

attribute [local irreducible] int tupleGet JInt.wrap wrapInt

theorem permCheckDimsWithDefault {Axis : Type} {rank : Nat}
    (axisEqual : Axis → Axis → Result Bool)
    (destination source : RankedAxes Axis rank) (permutation : ShortIntTuple)
    (default : Axis) :
    checkDimsPermShort axisEqual destination source permutation =
      JuliaLean.Proofs.base.multidimensional.Models1Group6.PermutedAxesReference
        axisEqual destination source permutation := by
  unfold JuliaLean.Proofs.base.multidimensional.Models1Group6.PermutedAxesReference
  by_cases hlen : permutation.val.length = rank
  · simp only [hlen, ne_eq, not_true_eq_false, ite_false]
    have hcheck : (permutation.val.length != source.val.length) = false := by
      simp only [source.property, hlen, bne_self_eq_false]
    by_cases hp : JuliaLean.Proofs.base.multidimensional.Models1Group6.ShortTuplePermutation permutation
    · rw [ite_eq_right (fun hnot => hnot hp)]
      change checkDimsPermShort axisEqual destination source permutation =
        permOutcomeResult ((destination.val.zip permutation.val).map
          (permAxisOutcome axisEqual source.val))
      rw [← permIndexedAxisComparisons axisEqual destination.val source.val permutation default
        (destination.property.trans hlen.symm) (permEntriesPositive permutation hp)]
      rw [checkDimsPermShort]
      simp only [hcheck, Bool.false_eq_true, ite_false]
      rw [permShortTupleCorrect permutation]
      simp only [hp, decide_true]
      rfl
    · rw [ite_eq_left hp, checkDimsPermShort]
      simp only [hcheck, Bool.false_eq_true, ite_false]
      rw [permShortTupleCorrect permutation]
      simp only [hp, decide_false]
      rfl
  · rw [ite_eq_left hlen, checkDimsPermShort]
    have hcheck : (permutation.val.length != source.val.length) = true := by
      rw [source.property]
      exact bne_iff_ne.mpr hlen
    rw [ite_eq_left hcheck]
    change Except.error (Error.argumentError ("expected permutation of size " ++
        toString source.val.length ++ ", but length(perm)=" ++ toString permutation.val.length)) = _
    rw [source.property]

theorem permCheckDimsProtocol {Axis : Type} {rank : Nat}
    (axisEqual : Axis → Axis → Result Bool)
    (destination source : RankedAxes Axis rank) (permutation : ShortIntTuple) :
    checkDimsPermShort axisEqual destination source permutation =
      JuliaLean.Proofs.base.multidimensional.Models1Group6.PermutedAxesReference
        axisEqual destination source permutation := by
  cases hd : destination.val with
  | nil =>
    have hrank : rank = 0 := by
      have h := destination.property
      rw [hd] at h
      exact h.symm
    have hs : source.val = [] := by
      apply List.length_eq_zero_iff.mp
      exact source.property.trans hrank
    by_cases hp : permutation.val = []
    · have hlength : permutation.val.length = rank := by rw [hp, hrank]; rfl
      have hperm : JuliaLean.Proofs.base.multidimensional.Models1Group6.ShortTuplePermutation permutation := by
        simp only [JuliaLean.Proofs.base.multidimensional.Models1Group6.ShortTuplePermutation,
          hp, List.map_nil, List.length_nil, List.range_zero]
        exact List.Perm.refl []
      have hmodel : checkDimsPermShort axisEqual destination source permutation = .ok () := by
        rw [checkDimsPermShort]
        simp only [hs, hp, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ite_false]
        rw [permShortTupleCorrect permutation]
        simp only [hperm, decide_true]
        rfl
      rw [hmodel]
      unfold JuliaLean.Proofs.base.multidimensional.Models1Group6.PermutedAxesReference
      rw [ite_eq_right (fun hne => hne hlength), ite_eq_right (fun hn => hn hperm)]
      rw [hd]
      rfl
    · have hneq : permutation.val.length ≠ rank := by
        rw [hrank]
        intro he
        exact hp (List.length_eq_zero_iff.mp he)
      have hcheck : (permutation.val.length != source.val.length) = true := by
        rw [source.property]
        exact bne_iff_ne.mpr hneq
      rw [checkDimsPermShort, ite_eq_left hcheck]
      change Except.error (Error.argumentError ("expected permutation of size " ++
        toString source.val.length ++ ", but length(perm)=" ++ toString permutation.val.length)) = _
      unfold JuliaLean.Proofs.base.multidimensional.Models1Group6.PermutedAxesReference
      rw [ite_eq_left hneq, source.property]
  | cons default rest => exact permCheckDimsWithDefault axisEqual destination source permutation default

theorem Models1G6CheckdimsPermShortProtocol_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.CheckDimsPermShortProtocol := by
  intro Axis rank axisEqual destinationAxes sourceAxes permutation _
  cases destinationAxes with
  | error error => rfl
  | ok destination =>
    cases sourceAxes with
    | error error => rfl
    | ok source => exact permCheckDimsProtocol axisEqual destination source permutation

end Models1Group6.Topic9Group19

end

end JuliaLean.Proofs.base.multidimensional
