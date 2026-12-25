import JuliaLean.Proofs.base.multidimensional.stored_region_endpoints

namespace JuliaLean.Proofs.base.multidimensional.Models1Group5
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open Topic9

private theorem position_rank {axes : Region64} {xs : CI} {p : Nat}
    (h : RegionPosition axes xs p) : xs.length = axes.length := by
  induction axes generalizing xs p with
  | nil => cases xs <;> exact (by first | rfl | exact False.elim h)
  | cons axis axes ih =>
    cases xs with
    | nil => exact False.elim h
    | cons x xs =>
      obtain ⟨_, q, _, _, hq, _⟩ := h
      exact congrArg Nat.succ (ih hq)

private theorem cardinality_cons (axis : OrdinalRange64) (axes : Region64) :
    RegionCardinality (axis :: axes) = rangeCardinality axis * RegionCardinality axes := rfl

private theorem normalized_range_bound (axis : OrdinalRange64) (valid : RangeConstructible axis)
    (d : Nat) (hd : d < rangeCardinality axis) :
    let value := (rangeFirst axis).val + (d : Int) * (rangeStep axis).val
    IntTy.min .i64 ≤ value ∧ value ≤ IntTy.max .i64 := by
  dsimp only
  have hn : 0 < rangeCardinality axis := by omega
  have last := ctor7_nonempty_last axis valid hn
  have firstBounds := (rangeFirst axis).property
  have lastBounds := (rangeLast axis).property
  have hd0 : (0 : Int) ≤ d := Int.natCast_nonneg _
  have hd1 : (d : Int) ≤ ((rangeCardinality axis - 1 : Nat) : Int) := by omega
  by_cases sign : 0 ≤ (rangeStep axis).val
  · have lo := Int.mul_nonneg hd0 sign
    have hi := Int.mul_le_mul_of_nonneg_right hd1 sign
    omega
  · have s : 0 ≤ -(rangeStep axis).val := by omega
    have lo := Int.mul_nonneg hd0 s
    have hi := Int.mul_le_mul_of_nonneg_right hd1 s
    rw [Int.mul_neg] at lo hi
    rw [Int.mul_neg] at hi
    omega

private theorem digit_is_last {axis : OrdinalRange64} {x : I64} {d : Nat}
    (h : RangeConstructible axis) (hd : d < rangeCardinality axis)
    (hx : x.val = (rangeFirst axis).val + (d : Int) * (rangeStep axis).val) :
    x = rangeLast axis ↔ d + 1 = rangeCardinality axis := by
  have hn : 0 < rangeCardinality axis := by omega
  have hl := ctor7_nonempty_last axis h hn
  constructor
  · intro eq
    have he : (d : Int) * (rangeStep axis).val =
        ((rangeCardinality axis - 1 : Nat) : Int) * (rangeStep axis).val := by
      rw [eq, hl] at hx
      omega
    have := (Int.mul_eq_mul_right_iff (ctor7_stride_ne axis h)).mp he
    omega
  · intro eq
    have hcast : (d : Int) = ((rangeCardinality axis - 1 : Nat) : Int) := by omega
    exact Subtype.ext (by rw [hx, hl, hcast])

private theorem digit_is_first {axis : OrdinalRange64} {x : I64} {d : Nat}
    (h : RangeConstructible axis)
    (hx : x.val = (rangeFirst axis).val + (d : Int) * (rangeStep axis).val) :
    x = rangeFirst axis ↔ d = 0 := by
  constructor
  · intro eq
    have he : (d : Int) * (rangeStep axis).val = 0 := by rw [eq] at hx; omega
    rcases Int.mul_eq_zero.mp he with hz | hz
    · omega
    · exact False.elim (ctor7_stride_ne axis h hz)
  · rintro rfl
    exact Subtype.ext (by simpa only [Int.natCast_zero, Int.zero_mul, Int.add_zero] using hx)

private theorem add_digit {axis : OrdinalRange64} {x : I64} {d : Nat}
    (h : RangeConstructible axis) (hd : d + 1 < rangeCardinality axis)
    (hx : x.val = (rangeFirst axis).val + (d : Int) * (rangeStep axis).val) :
    (JuliaLean.base.int.addWrap x (rangeStep axis)).val =
      (rangeFirst axis).val + ((d + 1 : Nat) : Int) * (rangeStep axis).val := by
  have he : x.val + (rangeStep axis).val =
      (rangeFirst axis).val + ((d + 1 : Nat) : Int) * (rangeStep axis).val := by
    rw [hx, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_assoc]
  rw [JuliaLean.base.int.addWrap, JuliaLean.Proofs.base.int.add_int_val]
  rw [he, wrapInt_of_inRange _ _ (normalized_range_bound axis h (d + 1) hd)]

private theorem sub_digit {axis : OrdinalRange64} {x : I64} {d : Nat}
    (h : RangeConstructible axis) (hd : d < rangeCardinality axis) (positive : 0 < d)
    (hx : x.val = (rangeFirst axis).val + (d : Int) * (rangeStep axis).val) :
    (JuliaLean.base.int.subWrap x (rangeStep axis)).val =
      (rangeFirst axis).val + ((d - 1 : Nat) : Int) * (rangeStep axis).val := by
  have cast : ((d - 1 : Nat) : Int) = (d : Int) - 1 := by omega
  have he : x.val - (rangeStep axis).val =
      (rangeFirst axis).val + ((d - 1 : Nat) : Int) * (rangeStep axis).val := by
    rw [hx, cast, Int.sub_mul, Int.one_mul, Int.add_sub_assoc]
  rw [JuliaLean.base.int.subWrap, JuliaLean.Proofs.base.int.sub_int_val]
  rw [he, wrapInt_of_inRange _ _ (normalized_range_bound axis h (d - 1) (by omega))]

private def prependPair (x : I64) (pair : CI × CI) : CI × CI :=
  (x :: pair.1, x :: pair.2)

private theorem next_cons (axis : OrdinalRange64) (axes : Region64) (x : I64) (xs : CI)
    (rank : xs.length = axes.length) :
    iterateStoredNext (axis :: axes) (x :: xs) =
      if x = rangeLast axis then
        (iterateStoredNext axes xs).map (Option.map (prependPair (rangeFirst axis)))
      else .ok (some (prependPair (JuliaLean.base.int.addWrap x (rangeStep axis)) (xs, xs))) := by
  cases axes <;> cases xs <;> simp only [List.length_nil, List.length_cons] at rank
  · by_cases h : x = rangeLast axis <;>
      simp [iterateStoredNext, incrementStored, incEmpty, prependPair, h, bind, Except.bind,
        pure, Except.pure, Except.map]
  · omega
  · omega
  · by_cases h : x = rangeLast axis
    · have hn : ¬ x ≠ rangeLast axis := fun ne => ne h
      simp only [iterateStoredNext, incrementStored, bne_iff_ne, if_neg hn, if_pos h]
      generalize incrementStored (_ :: _) (_ :: _) = result
      cases result with
      | error err => rfl
      | ok pair =>
        obtain ⟨b, rest⟩ := pair
        cases b <;> rfl
    · simp [iterateStoredNext, incrementStored, prependPair, h, bind, Except.bind,
        pure, Except.pure, JuliaLean.base.int.add, JuliaLean.base.int.addWrap]

private theorem previous_cons (axis : OrdinalRange64) (axes : Region64) (x : I64) (xs : CI)
    (rank : xs.length = axes.length) :
    reverseStoredNext (axis :: axes) (x :: xs) =
      if x = rangeFirst axis then
        (reverseStoredNext axes xs).map (Option.map (prependPair (rangeLast axis)))
      else .ok (some (prependPair (JuliaLean.base.int.subWrap x (rangeStep axis)) (xs, xs))) := by
  cases axes <;> cases xs <;> simp only [List.length_nil, List.length_cons] at rank
  · by_cases h : x = rangeFirst axis <;>
      simp [reverseStoredNext, decrementStored, decEmpty, prependPair, h, bind, Except.bind,
        pure, Except.pure, Except.map]
  · omega
  · omega
  · by_cases h : x = rangeFirst axis
    · have hn : ¬ x ≠ rangeFirst axis := fun ne => ne h
      simp only [reverseStoredNext, decrementStored, bne_iff_ne, if_neg hn, if_pos h]
      generalize decrementStored (_ :: _) (_ :: _) = result
      cases result with
      | error err => rfl
      | ok pair =>
        obtain ⟨b, rest⟩ := pair
        cases b <;> rfl
    · simp [reverseStoredNext, decrementStored, prependPair, h, bind, Except.bind,
        pure, Except.pure]

private theorem next_position (axes : Region64) (xs : CI) (p : Nat)
    (valid : ∀ axis ∈ axes, RangeConstructible axis) (position : RegionPosition axes xs p) :
    match iterateStoredNext axes xs with
    | .ok none => p + 1 = RegionCardinality axes
    | .ok (some (index, state)) => state = index ∧ RegionPosition axes index (p + 1)
    | .error _ => False := by
  induction axes generalizing xs p with
  | nil =>
    cases xs with
    | nil => cases position; rfl
    | cons => exact False.elim position
  | cons axis axes ih =>
    cases xs with
    | nil => exact False.elim position
    | cons x xs =>
      obtain ⟨d, q, hd, hx, hq, rfl⟩ := position
      have axisValid := valid axis (List.mem_cons_self ..)
      rw [next_cons _ _ _ _ (position_rank hq)]
      by_cases last : x = rangeLast axis
      · rw [if_pos last]
        have boundary := (digit_is_last axisValid hd hx).mp last
        have carry := ih xs q (fun a h => valid a (List.mem_cons_of_mem _ h)) hq
        cases run : iterateStoredNext axes xs with
        | error err => rw [run] at carry; exact False.elim carry
        | ok out =>
          rw [run] at carry
          cases out with
          | none =>
            change d + rangeCardinality axis * q + 1 = RegionCardinality (axis :: axes)
            change q + 1 = RegionCardinality axes at carry
            rw [cardinality_cons, ← carry, Nat.mul_add, Nat.mul_one]
            omega
          | some pair =>
            obtain ⟨index, state⟩ := pair
            obtain ⟨rfl, tailPos⟩ := carry
            refine ⟨rfl, 0, q + 1, by omega, by simp, tailPos, ?_⟩
            rw [Nat.mul_add, Nat.mul_one]
            omega
      · rw [if_neg last]
        have notLast := mt (digit_is_last axisValid hd hx).mpr last
        have hd' : d + 1 < rangeCardinality axis := by omega
        exact ⟨rfl, d + 1, q, hd', add_digit axisValid hd' hx, hq, by omega⟩

private theorem previous_position (axes : Region64) (xs : CI) (p : Nat)
    (valid : ∀ axis ∈ axes, RangeConstructible axis) (position : RegionPosition axes xs p) :
    match reverseStoredNext axes xs with
    | .ok none => p = 0
    | .ok (some (index, state)) => state = index ∧ 0 < p ∧ RegionPosition axes index (p - 1)
    | .error _ => False := by
  induction axes generalizing xs p with
  | nil =>
    cases xs with
    | nil => exact position
    | cons => exact False.elim position
  | cons axis axes ih =>
    cases xs with
    | nil => exact False.elim position
    | cons x xs =>
      obtain ⟨d, q, hd, hx, hq, rfl⟩ := position
      have axisValid := valid axis (List.mem_cons_self ..)
      rw [previous_cons _ _ _ _ (position_rank hq)]
      by_cases first : x = rangeFirst axis
      · rw [if_pos first]
        have zero := (digit_is_first axisValid hx).mp first
        have borrow := ih xs q (fun a h => valid a (List.mem_cons_of_mem _ h)) hq
        cases run : reverseStoredNext axes xs with
        | error err => rw [run] at borrow; exact False.elim borrow
        | ok out =>
          rw [run] at borrow
          cases out with
          | none =>
            change q = 0 at borrow
            change d + rangeCardinality axis * q = 0
            simp [zero, borrow]
          | some pair =>
            obtain ⟨index, state⟩ := pair
            obtain ⟨rfl, hq0, tailPos⟩ := borrow
            have ha0 : 0 < rangeCardinality axis := by omega
            have positive := Nat.mul_pos ha0 hq0
            refine ⟨rfl, by omega, rangeCardinality axis - 1, q - 1, by omega,
              ctor7_nonempty_last axis axisValid ha0, tailPos, ?_⟩
            have expand : rangeCardinality axis * q =
                rangeCardinality axis * (q - 1) + rangeCardinality axis := by
              conv => lhs; rw [show q = q - 1 + 1 by omega, Nat.mul_add, Nat.mul_one]
            omega
      · rw [if_neg first]
        have hd0 : 0 < d := by have := mt (digit_is_first axisValid hx).mpr first; omega
        exact ⟨rfl, by omega, d - 1, q, by omega, sub_digit axisValid hd hd0 hx, hq, by omega⟩

theorem storedIterationNextCorrect_proven : StoredIterationNextCorrect := by
  intro axes xs p valid position
  exact next_position axes xs p valid.2 position

theorem storedReverseNextCorrect_proven : StoredReverseNextCorrect := by
  intro axes xs p valid position
  exact previous_position axes xs p valid.2 position

end JuliaLean.Proofs.base.multidimensional.Models1Group5
