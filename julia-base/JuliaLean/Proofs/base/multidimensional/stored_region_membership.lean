import JuliaLean.Proofs.base.multidimensional.stored_region_endpoints
import JuliaLean.Proofs.base.range

namespace JuliaLean.Proofs.base.multidimensional.Models1Group5
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.base.range
open Topic9

private def AxisDigit (a : OrdinalRange64) (x : I64) : Prop :=
  ∃ d : Nat, d < rangeCardinality a ∧
    x.val = (rangeFirst a).val + (d : Int) * (rangeStep a).val

private noncomputable local instance (a : OrdinalRange64) (x : I64) :
    Decidable (AxisDigit a x) := Classical.propDecidable _

private theorem digit_iff_lattice (a : OrdinalRange64) (x : I64)
    (valid : RangeConstructible a) (positive : 0 < rangeCardinality a) :
    AxisDigit a x ↔
      min (rangeFirst a).val (rangeLast a).val ≤ x.val ∧
      x.val ≤ max (rangeFirst a).val (rangeLast a).val ∧
      (rangeStep a).val ∣ x.val - (rangeFirst a).val := by
  have last := ctor7_nonempty_last a valid positive
  have stride := ctor7_stride_ne a valid
  let s := (rangeStep a).val
  let f := (rangeFirst a).val
  let l := (rangeLast a).val
  let n := rangeCardinality a
  have hn : 0 ≤ ((n - 1 : Nat) : Int) := Int.natCast_nonneg _
  change l = f + ((n - 1 : Nat) : Int) * s at last
  change s ≠ 0 at stride
  change (∃ d : Nat, d < n ∧ x.val = f + (d : Int) * s) ↔ _
  have bounds : ∀ k : Int, (0 ≤ k ∧ k ≤ ((n - 1 : Nat) : Int)) ↔
      min f l ≤ f + k * s ∧ f + k * s ≤ max f l := by
    intro k
    by_cases hs : 0 < s
    · have fl : f ≤ l := by have := Int.mul_nonneg hn (Int.le_of_lt hs); omega
      rw [Int.min_eq_left fl, Int.max_eq_right fl]
      have lo : 0 ≤ k ↔ f ≤ f + k * s := by
        rw [← Int.mul_le_mul_left (b := 0) (c := k) hs, Int.mul_zero, Int.mul_comm s k]
        omega
      have hi : k ≤ ((n - 1 : Nat) : Int) ↔ f + k * s ≤ l := by
        rw [← Int.mul_le_mul_left (b := k) (c := ((n - 1 : Nat) : Int)) hs,
          Int.mul_comm s k, Int.mul_comm s ((n - 1 : Nat) : Int)]
        omega
      exact and_congr lo hi
    · have hs' : s < 0 := by omega
      have lf : l ≤ f := by
        have := (Int.mul_le_mul_left_of_neg (b := ((n - 1 : Nat) : Int)) (c := 0) hs').2 hn
        rw [Int.mul_zero, Int.mul_comm] at this
        omega
      rw [Int.min_eq_right lf, Int.max_eq_left lf]
      have lo : 0 ≤ k ↔ f + k * s ≤ f := by
        rw [← Int.mul_le_mul_left_of_neg (b := k) (c := 0) hs', Int.mul_zero, Int.mul_comm s k]
        omega
      have hi : k ≤ ((n - 1 : Nat) : Int) ↔ l ≤ f + k * s := by
        rw [← Int.mul_le_mul_left_of_neg (b := ((n - 1 : Nat) : Int)) (c := k) hs',
          Int.mul_comm s k, Int.mul_comm s ((n - 1 : Nat) : Int)]
        omega
      exact (and_congr lo hi).trans and_comm
  change _ ↔ min f l ≤ x.val ∧ x.val ≤ max f l ∧ s ∣ x.val - f
  constructor
  · rintro ⟨d, hd, hx⟩
    have hb := (bounds d).mp ⟨Int.natCast_nonneg _, by omega⟩
    rw [← hx] at hb
    exact ⟨hb.1, hb.2, d, by rw [hx, Int.mul_comm]; omega⟩
  · rintro ⟨lo, hi, k, hk⟩
    have hx : x.val = f + k * s := by rw [Int.mul_comm k s]; omega
    rw [hx] at lo hi
    have hk' := (bounds k).mpr ⟨lo, hi⟩
    exact ⟨k.toNat, by omega, by rwa [Int.toNat_of_nonneg hk'.1]⟩

private theorem unit_digit (a : OrdinalRange64) (x : I64) (valid : RangeConstructible a)
    (step : (rangeStep a).val = 1) :
    AxisDigit a x ↔ (rangeFirst a).val ≤ x.val ∧ x.val ≤ (rangeLast a).val := by
  by_cases h : 0 < rangeCardinality a
  · have hl := ctor7_nonempty_last a valid h
    rw [step, Int.mul_one] at hl
    have hfl : (rangeFirst a).val ≤ (rangeLast a).val := by omega
    simp only [digit_iff_lattice a x valid h, Int.min_eq_left hfl, Int.max_eq_right hfl, step,
      Int.one_dvd, and_true]
  · have he := (ctor7_empty_iff a).mpr (show rangeCardinality a = 0 by omega)
    have fields := ctor7_empty_fields a valid
    rw [he, step] at fields
    have hlf := of_decide_eq_true fields.symm
    unfold AxisDigit
    constructor
    · rintro ⟨d, hd, _⟩; omega
    · rintro ⟨lo, hi⟩; omega

private theorem mod_outcome (x s : I64) (hs : s.val ≠ 0) :
    liftCore (JuliaLean.base.int.mod_BitSigned intFld x s) =
      .ok (⟨x.val.fmod s.val, JuliaLean.Proofs.base.int.fmod_fits x s hs⟩ : I64) := by
  have floor : JuliaLean.Proofs.base.int.FldSpec intFld := fun _ _ _ => rfl
  have run := ((JuliaLean.Proofs.base.int.modSigned_proven.1 .i64 rfl intFld floor x s).2
    (⟨x.val.fmod s.val, JuliaLean.Proofs.base.int.fmod_fits x s hs⟩ : I64)).mpr ⟨hs, rfl⟩
  rw [run]
  rfl

private theorem range_membership_outcome (a : OrdinalRange64) (x : I64)
    (valid : RangeConstructible a) :
    rangeMembership x a = .ok (decide (AxisDigit a x)) := by
  classical
  cases a with
  | oneTo r =>
    change Except.ok (JuliaLean.base.int.leSame (rangeFirst (.oneTo r)) x &&
      JuliaLean.base.int.leSame x r.stop) = _
    simp only [scalar7_leSame, unit_digit (.oneTo r) x valid (by rw [ctor7_oneTo_step]; decide),
      rangeLast, Bool.decide_and]
  | unit r =>
    change Except.ok (JuliaLean.base.int.leSame r.start x && JuliaLean.base.int.leSame x r.stop) = _
    simp only [scalar7_leSame, unit_digit (.unit r) x valid (by rw [ctor7_unit_step]; decide),
      rangeFirst, rangeLast, Bool.decide_and]
  | stepped r =>
    let axis := OrdinalRange64.stepped r
    have hr : r.step.val ≠ 0 := valid.1
    have hz : JuliaLean.base.int.eqSame r.step (int 0) = false := by
      rw [scalar7_eqSame, ctor7_int_zero, decide_eq_false_iff_not.mpr hr]
    change ((do
      if rangeIsEmpty axis then return false
      if JuliaLean.base.int.eqSame r.step (int 0) then
        return JuliaLean.base.int.eqSame x r.start
      else
        if !JuliaLean.base.int.leSame (← (if rangeIsEmpty axis then .error (.jl (.argumentError "range must be non-empty"))
            else .ok (if JuliaLean.base.int.ltSame r.stop r.start then r.stop else r.start) : RangeResult I64)) x then return false
        if !JuliaLean.base.int.leSame x (← (if rangeIsEmpty axis then .error (.jl (.argumentError "range must be non-empty"))
            else .ok (if JuliaLean.base.int.ltSame r.start r.stop then r.stop else r.start) : RangeResult I64)) then return false
        let m ← liftCore (JuliaLean.base.int.mod_BitSigned intFld x r.step)
        let n ← liftCore (JuliaLean.base.int.mod_BitSigned intFld r.start r.step)
        return JuliaLean.base.int.eqSame (m - n) (JuliaLean.base.range.jint 0)) : RangeResult Bool) = _
    cases empty : rangeIsEmpty axis with
    | true =>
      have noDigit : ¬ AxisDigit axis x := by
        rintro ⟨d, hd, _⟩
        have hz := (ctor7_empty_iff axis).mp empty
        omega
      simp [empty, noDigit, show ¬ AxisDigit (.stepped r) x from noDigit]
    | false =>
      have hp : 0 < rangeCardinality axis := by
        have := (ctor7_empty_iff axis).mpr
        exact Nat.pos_of_ne_zero (fun h => by have := this h; simp [empty] at this)
      let lo : I64 := if JuliaLean.base.int.ltSame r.stop r.start then r.stop else r.start
      let hi : I64 := if JuliaLean.base.int.ltSame r.start r.stop then r.stop else r.start
      have hlo : lo.val = min r.start.val r.stop.val := by
        dsimp [lo]
        rw [scalar7_ltSame]
        split <;> simp_all [Int.min_def] <;> omega
      have hhi : hi.val = max r.start.val r.stop.val := by
        dsimp [hi]
        rw [scalar7_ltSame]
        split <;> simp_all [Int.max_def] <;> omega
      have hmin : JuliaLean.base.int.leSame lo x = decide (min r.start.val r.stop.val ≤ x.val) := by
        rw [scalar7_leSame, hlo]
      have hmax : JuliaLean.base.int.leSame x hi = decide (x.val ≤ max r.start.val r.stop.val) := by
        rw [scalar7_leSame, hhi]
      simp only [empty, hz, Bool.false_eq_true, if_false, bind, Except.bind]
      change (if !JuliaLean.base.int.leSame lo x then _ else _) = _
      simp only [hmin, hmax, mod_outcome _ _ hr, bind, Except.bind]
      have hd := digit_iff_lattice axis x valid hp
      change AxisDigit (.stepped r) x ↔ _ at hd
      change AxisDigit (.stepped r) x ↔ min r.start.val r.stop.val ≤ x.val ∧
        x.val ≤ max r.start.val r.stop.val ∧ r.step.val ∣ x.val - r.start.val at hd
      change (if !decide (min r.start.val r.stop.val ≤ x.val) then _ else
        if !JuliaLean.base.int.leSame x hi then _ else _) = _
      simp only [hmax, hd]
      by_cases low : min r.start.val r.stop.val ≤ x.val
      · by_cases high : x.val ≤ max r.start.val r.stop.val
        · simp only [low, high, decide_true, Bool.not_true, Bool.false_eq_true, if_false,
            true_and, pure, Except.pure, Except.ok.injEq, scalar7_eqSame]
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq]
          change wrapInt .i64 (x.val.fmod r.step.val - r.start.val.fmod r.step.val) = 0 ↔ _
          have hx : JuliaLean.Proofs.base.int.fits .i64 (x.val.fmod r.step.val) :=
            JuliaLean.Proofs.base.int.fmod_fits x r.step hr
          have hf : JuliaLean.Proofs.base.int.fits .i64 (r.start.val.fmod r.step.val) :=
            JuliaLean.Proofs.base.int.fmod_fits r.start r.step hr
          rcases hx with ⟨hxlo, hxhi⟩
          rcases hf with ⟨hflo, hfhi⟩
          rw [JuliaLean.Proofs.base.range.wrap_eq_zero_iff .i64 _ (by omega) (by omega),
            Int.sub_eq_zero, Int.fmod_eq_fmod_iff_fmod_sub_eq_zero, Int.dvd_iff_fmod_eq_zero]
        · simp [low, high, pure, Except.pure]
      · simp [low, pure, Except.pure]

private theorem membership_map (axes : Region64) (xs : CI)
    (valid : ∀ a ∈ axes, RangeConstructible a) (rank : xs.length = axes.length) :
    ∃ bs : List Bool,
      ((xs.zip axes).mapM fun (x, a) => rangeMembership x a) = .ok bs ∧
      (bs.all id = true ↔ ∃ p, RegionPosition axes xs p) := by
  induction axes generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨[], rfl, ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩⟩
    | cons => simp at rank
  | cons a axes ih =>
    cases xs with
    | nil => simp at rank
    | cons x xs =>
      have hr : xs.length = axes.length := by simpa using rank
      obtain ⟨bs, run, geom⟩ := ih xs (fun r h => valid r (List.mem_cons_of_mem _ h)) hr
      classical
      refine ⟨decide (AxisDigit a x) :: bs, ?_, ?_⟩
      · simp only [List.zip_cons_cons, List.mapM_cons, range_membership_outcome a x (valid a (List.mem_cons_self ..)),
          run, bind, Except.bind, pure, Except.pure]
      · simp only [List.all_cons, id_eq, Bool.and_eq_true, decide_eq_true_eq, geom]
        constructor
        · rintro ⟨⟨d, hd, hx⟩, ⟨p, hp⟩⟩
          exact ⟨_, d, p, hd, hx, hp, rfl⟩
        · rintro ⟨_, d, p, hd, hx, hp, _⟩
          exact ⟨⟨d, hd, hx⟩, p, hp⟩

private theorem position_rank {axes : Region64} {xs : CI} {p : Nat}
    (h : RegionPosition axes xs p) : xs.length = axes.length := by
  induction axes generalizing xs p with
  | nil => cases xs <;> exact (by first | rfl | exact False.elim h)
  | cons a axes ih =>
    cases xs with
    | nil => exact False.elim h
    | cons x xs => obtain ⟨_, q, _, _, hq, _⟩ := h; exact congrArg Nat.succ (ih hq)

private theorem position_nonempty {axes : Region64} {xs : CI} {p : Nat}
    (h : RegionPosition axes xs p) : 0 < RegionCardinality axes := by
  induction axes generalizing xs p with
  | nil => decide
  | cons a axes ih =>
    cases xs with
    | nil => exact False.elim h
    | cons x xs =>
      obtain ⟨d, q, hd, _, hq, _⟩ := h
      exact Nat.mul_pos (by omega) (ih hq)

theorem regionMembershipCorrect_proven : RegionMembershipCorrect := by
  intro axes xs valid _
  by_cases rank : xs.length = axes.length
  · obtain ⟨bs, run, geom⟩ := membership_map axes xs valid.2 rank
    exact ⟨bs.all id, by simp [regionContains, rank, run, bind, Except.bind, pure, Except.pure], geom⟩
  · refine ⟨false, by simp [regionContains, rank, pure, Except.pure], ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨_, h⟩
    exact rank (position_rank h)

theorem storedIterationFirstCorrect_proven : StoredIterationFirstCorrect := by
  intro axes valid
  obtain ⟨bs, run, geom⟩ := membership_map axes (regionFirst axes) valid.2 (List.length_map _)
  unfold iterateStoredFirst
  simp only [run, bind, Except.bind]
  cases h : bs.all id with
  | false =>
    change RegionCardinality axes = 0
    exact Nat.eq_zero_of_not_pos (fun pos => by
      have he := geom.mpr ⟨0, region_first_position axes pos⟩
      rw [h] at he; cases he)
  | true =>
    change regionFirst axes = regionFirst axes ∧ RegionPosition axes (regionFirst axes) 0
    obtain ⟨_, hp⟩ := geom.mp h
    exact ⟨rfl, region_first_position axes (position_nonempty hp)⟩

theorem storedReverseFirstCorrect_proven : StoredReverseFirstCorrect := by
  intro axes valid
  obtain ⟨bs, run, geom⟩ := membership_map axes (regionLast axes) valid.2 (List.length_map _)
  unfold reverseStoredFirst
  simp only [run, bind, Except.bind]
  cases h : bs.all id with
  | false =>
    change RegionCardinality axes = 0
    exact Nat.eq_zero_of_not_pos (fun pos => by
      have he := geom.mpr ⟨_, region_last_position axes valid.2 pos⟩
      rw [h] at he; cases he)
  | true =>
    obtain ⟨_, hp⟩ := geom.mp h
    have positive := position_nonempty hp
    exact ⟨rfl, positive, region_last_position axes valid.2 positive⟩

end JuliaLean.Proofs.base.multidimensional.Models1Group5
