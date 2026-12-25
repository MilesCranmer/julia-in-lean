import JuliaLean.stdlib.Dates.src.ranges
import JuliaLean.Registry.Types
import JuliaLean.Proofs.Search.dates.Helpers
import JuliaLean.Proofs.Search.dates.CalendarConstruct
import JuliaLean.Proofs.Search.dates.Constructors
import JuliaLean.Proofs.base.complex.ieee.binary64_reciprocal
import JuliaLean.Proofs.base.complex.ieee.integer_conversions

/-!
Calendar ranges: requested endpoint bounds, iteration length, and membership.
The supplied model's `none` denotes an unfinished observation; it never counts
as an error or a counterexample. All semantic properties quantify over fuel.
-/

namespace JuliaLean.Proofs.Search.dates.Ranges
open JuliaLean JuliaLean.Dates JuliaLean.Registry
open JuliaLean.Reasonable

set_option maxHeartbeats 4000000

/-- A successfully constructed range does not pass its requested stop in either direction. -/
def RequestedStopBound : Prop :=
  ∀ (a step b : I) (years : Bool) (fuel : Nat) (r : DateRange),
    calendarRange a step b years fuel = some (.ok r) →
    (0 < step.val → a ≤ b → r.stop ≤ b) ∧
    (step.val < 0 → b ≤ a → b ≤ r.stop)

/-- Membership and materialized iteration describe the same elements. -/
def MembershipMatchesIteration : Prop :=
  ∀ (a step b : I) (years : Bool) (fuel : Nat) (r : DateRange)
      (n x : I) (xs : List I) (answer : Bool),
    calendarRange a step b years fuel = some (.ok r) →
    rangeLength r fuel = some (.ok n) →
    collectRange r n = .ok xs →
    rangeContains r x fuel = some (.ok answer) →
    (answer = true ↔ x ∈ xs)

/-- The stored last element agrees with the last element actually iterated. -/
def LastMatchesIteration : Prop :=
  ∀ (a step b : I) (years : Bool) (fuel : Nat) (r : DateRange)
      (n : I) (xs : List I),
    calendarRange a step b years fuel = some (.ok r) →
    rangeLength r fuel = some (.ok n) → 0 < n.val →
    collectRange r n = .ok xs → xs.getLast? = some r.stop

def MembershipMatchesIterationReasonable : Prop :=
  ∀ (a step b : I) (years : Bool) (fuel : Nat) (r : DateRange)
      (n x : I) (xs : List I) (answer : Bool),
    ReasonableJInt a → ReasonableJInt step → ReasonableJInt b →
    ReasonableInt (fuel : Int) → ReasonableJInt x →
    calendarRange a step b years fuel = some (.ok r) →
    rangeLength r fuel = some (.ok n) →
    collectRange r n = .ok xs →
    rangeContains r x fuel = some (.ok answer) →
    (answer = true ↔ x ∈ xs)

theorem MembershipMatchesIterationReasonable_weaken :
    MembershipMatchesIteration → MembershipMatchesIterationReasonable :=
  fun h a step b years fuel r n x xs answer _ _ _ _ _ =>
    h a step b years fuel r n x xs answer

def LastMatchesIterationReasonable : Prop :=
  ∀ (a step b : I) (years : Bool) (fuel : Nat) (r : DateRange)
      (n : I) (xs : List I),
    ReasonableJInt a → ReasonableJInt step → ReasonableJInt b →
    ReasonableInt (fuel : Int) →
    calendarRange a step b years fuel = some (.ok r) →
    rangeLength r fuel = some (.ok n) → 0 < n.val →
    collectRange r n = .ok xs → xs.getLast? = some r.stop

theorem LastMatchesIterationReasonable_weaken :
    LastMatchesIteration → LastMatchesIterationReasonable :=
  fun h a step b years fuel r n xs _ _ _ _ => h a step b years fuel r n xs

/-- Successful materialization has exactly the reported nonnegative length. -/
def IterationLength : Prop :=
  ∀ (r : DateRange) (n : I) (xs : List I),
    collectRange r n = .ok xs → xs.length = n.val.toNat

theorem collectTail_length (r : DateRange) (count index : Nat) (xs : List I)
    (h : collectTail r count index = .ok xs) : xs.length = count := by
  induction count generalizing index xs with
  | zero =>
    have he : ([] : List I) = xs := by simpa [collectTail] using h
    subst xs
    rfl
  | succ count ih =>
    simp only [collectTail] at h
    cases hv : rangeElement r (i index) with
    | error e => simp [hv] at h
    | ok v =>
      cases ht : collectTail r count (index + 1) with
      | error e => simp [hv, ht] at h
      | ok tail =>
        have he : v :: tail = xs := by simpa [hv, ht] using h
        subst xs
        simp [ih (index + 1) tail ht]

theorem iterationLength : IterationLength := by
  intro r n xs h
  unfold collectRange at h
  split at h
  next hn =>
    have he : ([] : List I) = xs := by simpa using h
    subst xs
    have hz : n.val.toNat = 0 := Int.toNat_eq_zero.mpr hn
    simp [hz]
  next hn =>
    cases ht : collectTail r (n.val.toNat - 1) 1 with
    | error e => simp [ht] at h
    | ok tail =>
      have he : r.start :: tail = xs := by simpa [ht] using h
      subst xs
      have hl := collectTail_length r (n.val.toNat - 1) 1 tail ht
      have hp : 0 < n.val.toNat := by omega
      simp only [List.length_cons, hl]
      omega

/-- 2023-01-31:Month(1):2023-03-28 stores 2023-03-31. -/
def monthlyWitness : DateRange := ⟨i 738551, i 1, i 738610, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem monthlyWitness_constructed :
    calendarRange (i 738551) (i 1) (i 738607) false 8 =
      some (.ok monthlyWitness) := by decide

theorem requestedStopBound_refuted : ¬ RequestedStopBound := by
  intro h
  have hb := (h (i 738551) (i 1) (i 738607) false 8 monthlyWitness
    monthlyWitness_constructed).1 (by decide) (by decide)
  exact (by decide : ¬ monthlyWitness.stop ≤ i 738607) hb

private def rangeWitnessStart : I := i 92233720368547393
private def rangeWitnessStep : I := i (-1000000000000000)
private def rangeWitnessStop : I := i 92233720368547392
private def rangeWitness : DateRange :=
  ⟨rangeWitnessStart, rangeWitnessStep, i 91254133976488456, false⟩

private theorem rangeWitness_constructed :
    calendarRange rangeWitnessStart rangeWitnessStep rangeWitnessStop false 5 =
      some (.ok rangeWitness) := by decide +kernel

private theorem rangeWitness_length : rangeLength rangeWitness 5 = some (.ok (i 1)) := by
  decide +kernel

private theorem rangeWitness_collect : collectRange rangeWitness (i 1) = .ok [rangeWitnessStart] := by
  decide +kernel

private theorem rangeWitness_membership :
    rangeContains rangeWitness rangeWitnessStart 5 = some (.ok false) := by
  decide +kernel

theorem membershipMatchesIteration_refuted : ¬ MembershipMatchesIteration := by
  intro h
  have he := h rangeWitnessStart rangeWitnessStep rangeWitnessStop false 5
    rangeWitness (i 1) rangeWitnessStart [rangeWitnessStart] false
    rangeWitness_constructed rangeWitness_length rangeWitness_collect rangeWitness_membership
  have bad := he.mpr (by simp)
  cases bad

theorem lastMatchesIteration_refuted : ¬ LastMatchesIteration := by
  intro h
  have he := h rangeWitnessStart rangeWitnessStep rangeWitnessStop false 5
    rangeWitness (i 1) [rangeWitnessStart] rangeWitness_constructed
    rangeWitness_length (by decide) rangeWitness_collect
  exact (by decide : [rangeWitnessStart].getLast? ≠ some rangeWitness.stop) he

def RequestedStopBoundReasonable : Prop :=
  ∀ (a step b : I) (years : Bool) (fuel : Nat) (r : DateRange),
    ReasonableJInt a → ReasonableJInt step → ReasonableJInt b → ReasonableInt (fuel : Int) →
    calendarRange a step b years fuel = some (.ok r) →
    (0 < step.val → a ≤ b → r.stop ≤ b) ∧
    (step.val < 0 → b ≤ a → b ≤ r.stop)

theorem RequestedStopBoundReasonable_weaken : RequestedStopBound → RequestedStopBoundReasonable :=
  fun h a step b years fuel r _ _ _ _ => h a step b years fuel r

theorem RequestedStopBoundReasonable_refuted : ¬ RequestedStopBoundReasonable := by
  intro h
  have hb := (h (i 738551) (i 1) (i 738607) false 8 monthlyWitness
    (by decide) (by decide) (by decide) (by decide)
    monthlyWitness_constructed).1 (by decide) (by decide)
  exact (by decide : ¬ monthlyWitness.stop ≤ i 738607) hb

-- Executable grids live in RangesSearch.lean, which imports only supplied models.

section ReasonableCalendarRanges

open JuliaLean.Float
open JuliaLean.Proofs.Search.dates
open CalendarMath CalendarInverse CalendarBridge CalendarConstruct
open JuliaLean.Derived.Topic10.Group1
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofMisc
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits
open JuliaLean.Derived.Topic10.Group1.Scalar.RoundMono
open scoped Rat

set_option maxHeartbeats 400000

/-! ### Part 1: Safe Gregorian day arithmetic and linear drift -/

def SafeDay (d : I) : Prop :=
  -2000000000000 ≤ d.val ∧ d.val ≤ 2000000000000

private theorem safeDay_of_drift (d e δ : Int)
    (hd : -20000000000 ≤ d ∧ d ≤ 20000000000)
    (hδ : -36000000000 ≤ δ ∧ δ ≤ 36000000000)
    (h1 : -11827 ≤ 1600 * (e - d) - 48699 * δ)
    (h2 : 1600 * (e - d) - 48699 * δ ≤ 7027) :
    -2000000000000 ≤ e ∧ e ≤ 2000000000000 := by omega

private theorem bound10B_of_drift (d e δ : Int)
    (hd : -2147483648 ≤ d ∧ d ≤ 2147483648)
    (hδ : -142000000 ≤ δ ∧ δ ≤ 142000000)
    (h1 : -11827 ≤ 1600 * (e - d) - 48699 * δ)
    (h2 : 1600 * (e - d) - 48699 * δ ≤ 7027) :
    -10000000000 ≤ e ∧ e ≤ 10000000000 := by omega

private theorem lo20B_of_drift_nonneg (d e δ : Int)
    (hd : -10000000000 ≤ d) (hδ : 0 ≤ δ)
    (h1 : -11827 ≤ 1600 * (e - d) - 48699 * δ) :
    -20000000000 ≤ e := by omega

private theorem drift_pos_gt (d e δ : Int)
    (hδ : 1 ≤ δ)
    (h1 : -11827 ≤ 1600 * (e - d) - 48699 * δ) : d < e := by omega

private theorem drift_neg_lt (d e δ : Int)
    (hδ : δ ≤ -1)
    (h2 : 1600 * (e - d) - 48699 * δ ≤ 7027) : e < d := by omega

private theorem marchDays_decompose_wide (n : Int)
    (hn : -2000000000500 ≤ n ∧ n ≤ 2000000000500) :
    ∃ z c, marchDays z c = n ∧ MarchDayValid z c ∧
      -6000000000 ≤ z ∧ z ≤ 6000000000 := by
  obtain ⟨a, ha'⟩ : ∃ a : Int, a = (100 * n - 25) / 3652425 := ⟨_, rfl⟩
  let b := a - a / 4
  obtain ⟨z, hz'⟩ : ∃ z : Int, z = (100 * b + 100 * n - 25) / 36525 := ⟨_, rfl⟩
  obtain ⟨c, hc'⟩ : ∃ c : Int, c = b + n - 365 * z - z / 4 := ⟨_, rfl⟩
  have ha : z / 100 = a := by dsimp [b] at hz'; omega
  have hb : z / 100 - z / 400 = b := by
    have h : z / 400 = (z / 100) / 4 := by omega
    simp [h, ha, b]
  have hc : marchDays z c = n := by unfold marchDays; rw [hc']; omega
  have hrem : 0 ≤ 100 * c - 25 - 25 * (z % 4) ∧
      100 * c - 25 - 25 * (z % 4) < 36525 := by
    rw [hc']
    have hz : 0 ≤ 100 * b + 100 * n - 25 - 36525 * z ∧
      100 * b + 100 * n - 25 - 36525 * z < 36525 := by rw [hz']; omega
    omega
  refine ⟨z, c, hc, ⟨by omega, ?_⟩, ?_, ?_⟩
  · by_cases hl : GregorianLeap (z + 1)
    · simp only [hl, ↓reduceIte]; omega
    · simp only [hl, ↓reduceIte]
      apply Classical.byContradiction
      intro hlarge
      have hmod (z c : Int) (hc : 366 ≤ c)
          (hr : 100 * c - 25 - 25 * (z % 4) < 36525) : (z + 1) % 4 = 0 := by omega
      have h4 := hmod z c (by omega) hrem.2
      have he : (z + 1) % 100 = 0 ∧ (z + 1) % 400 ≠ 0 := by
        unfold GregorianLeap at hl
        simp only [Int.dvd_iff_emod_eq_zero] at hl
        omega
      have hcentury := Int.emod_nonneg (100 * n - 25) (by decide : (3652425 : Int) ≠ 0)
      dsimp only [b] at *
      unfold marchDays at hc
      clear hn
      omega
  · dsimp only [b] at hz'; omega
  · dsimp only [b] at hz'; omega

private theorem marchCalendar_bounds_wide (z c : Int) (hc : MarchDayValid z c) :
    let k := (5 * c + 456) / 153
    let y := if k > 12 then z + 1 else z
    let m := if k > 12 then k - 12 else k
    let d := c - (153 * k - 457) / 5
    1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ specMonthDays y m ∧
      shiftedYear y m = z ∧ monthOffset m + d = c := by
  dsimp only
  have hc' : 1 ≤ c ∧ c ≤ 366 := by unfold MarchDayValid at hc; split at hc <;> omega
  have hks : (5 * c + 456) / 153 = 3 ∨ (5 * c + 456) / 153 = 4 ∨
      (5 * c + 456) / 153 = 5 ∨ (5 * c + 456) / 153 = 6 ∨
      (5 * c + 456) / 153 = 7 ∨ (5 * c + 456) / 153 = 8 ∨
      (5 * c + 456) / 153 = 9 ∨ (5 * c + 456) / 153 = 10 ∨
      (5 * c + 456) / 153 = 11 ∨ (5 * c + 456) / 153 = 12 ∨
      (5 * c + 456) / 153 = 13 ∨ (5 * c + 456) / 153 = 14 := by omega
  unfold MarchDayValid at hc
  by_cases hl : GregorianLeap (z + 1) <;>
    simp only [hl, ↓reduceIte] at hc <;>
    rcases hks with h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h] <;> simp [specMonthDays, shiftedYear, monthOffset, hl] <;> omega

private theorem safeDay_spec (d : I) (hd : SafeDay d) :
    let c := yearmonthday d
    ValidCivil c ∧ -6000000001 ≤ c.y.val ∧ c.y.val ≤ 6000000001 ∧
      d.val = marchDays (shiftedYear c.y.val c.m.val) (monthOffset c.m.val + c.d.val) - 306 := by
  obtain ⟨z, c, hn, hc, hzlo, hzhi⟩ := marchDays_decompose_wide (d.val + 306) (by unfold SafeDay at hd; omega)
  have hm := marchCalendar_bounds_wide z c hc
  let k := (5 * c + 456) / 153
  let y := if k > 12 then z + 1 else z
  let m := if k > 12 then k - 12 else k
  let day := c - (153 * k - 457) / 5
  have hfields : yearmonthday d = ⟨i y, i m, i day⟩ := by
    have hd' : i (marchDays z c - 306) = d := by
      rw [hn, Int.add_sub_cancel, int64_lit_self]
    rw [← hd', model_march_inverse z c (by omega) hc (by omega)]
    dsimp only [y, m, day, k]
    split <;> rfl
  change 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ day ∧ day ≤ specMonthDays y m ∧
    shiftedYear y m = z ∧ monthOffset m + day = c at hm
  have hy : -6000000001 ≤ y ∧ y ≤ 6000000001 := by dsimp only [y]; split <;> omega
  have hday : day ≤ 31 := by have := specMonthDays_bounds y m; omega
  have hyv := int64_lit_val y (by omega)
  have hmv := int64_lit_val m (by omega)
  have hdv := int64_lit_val day (by omega)
  dsimp only
  rw [hfields]
  refine ⟨?_, by rw [hyv]; omega, by rw [hyv]; omega, ?_⟩
  · change 1 ≤ (i m).val ∧ (i m).val ≤ 12 ∧ 1 ≤ (i day).val ∧ (i day).val ≤ specMonthDays (i y).val (i m).val
    rw [hyv, hmv, hdv]; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
  · change d.val = marchDays (shiftedYear (i y).val (i m).val) (monthOffset (i m).val + (i day).val) - 306
    rw [hyv, hmv, hdv, hm.2.2.2.2.1, hm.2.2.2.2.2, hn]; omega

private theorem gregorian_linear_drift (y m d : Int) (hm : 1 ≤ m ∧ m ≤ 12) :
    -589362 ≤ 1600 * (marchDays (shiftedYear y m) (monthOffset m + d) - 306) -
        (48699 * (12 * y + (m - 1)) + 1600 * d) ∧
    1600 * (marchDays (shiftedYear y m) (monthOffset m + d) - 306) -
        (48699 * (12 * y + (m - 1)) + 1600 * d) ≤ -582335 := by
  have hc := month_cases m hm
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [marchDays, shiftedYear, monthOffset, show ¬ (12 < 3) by decide,
      show ¬ (11 < 3) by decide, show ¬ (10 < 3) by decide, show ¬ (9 < 3) by decide,
      show ¬ (8 < 3) by decide, show ¬ (7 < 3) by decide, show ¬ (6 < 3) by decide,
      show ¬ (5 < 3) by decide, show ¬ (4 < 3) by decide, show ¬ (3 < 3) by decide,
      show (2 < 3) by decide, show (1 < 3) by decide, ↓reduceIte] <;> omega

private theorem gregorian_order (y1 m1 d1 y2 m2 d2 : Int)
    (hm1 : 1 ≤ m1 ∧ m1 ≤ 12) (hm2 : 1 ≤ m2 ∧ m2 ≤ 12)
    (hd1 : 1 ≤ d1 ∧ d1 ≤ specMonthDays y1 m1) (hd2 : 1 ≤ d2 ∧ d2 ≤ specMonthDays y2 m2) :
    (12 * y1 + (m1 - 1) < 12 * y2 + (m2 - 1) →
      marchDays (shiftedYear y1 m1) (monthOffset m1 + d1) <
      marchDays (shiftedYear y2 m2) (monthOffset m2 + d2)) ∧
    (12 * y1 + (m1 - 1) = 12 * y2 + (m2 - 1) →
      (marchDays (shiftedYear y1 m1) (monthOffset m1 + d1) ≤
       marchDays (shiftedYear y2 m2) (monthOffset m2 + d2) ↔ d1 ≤ d2)) := by
  constructor
  · intro hlt
    by_cases hgap : 12 * y1 + (m1 - 1) + 2 ≤ 12 * y2 + (m2 - 1)
    · have h1 := gregorian_linear_drift y1 m1 d1 hm1
      have h2 := gregorian_linear_drift y2 m2 d2 hm2
      have hb1 := specMonthDays_bounds y1 m1
      have hb2 := specMonthDays_bounds y2 m2
      omega
    · have hadj : 12 * y2 + (m2 - 1) = 12 * y1 + (m1 - 1) + 1 := by omega
      by_cases h12 : m1 = 12
      · have hym : y2 = y1 + 1 ∧ m2 = 1 := by omega
        rcases hym with ⟨rfl, rfl⟩
        subst h12
        unfold marchDays shiftedYear monthOffset specMonthDays at *
        omega
      · have hy2 : y2 = y1 := by omega
        have hm2 : m2 = m1 + 1 := by omega
        rw [hy2, hm2] at *
        have hc1 := month_cases m1 hm1
        rcases hc1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          first
          | contradiction
          | (unfold marchDays shiftedYear monthOffset specMonthDays at *
             first
             | omega
             | (by_cases hl : GregorianLeap y1 <;>
                  (try simp only [hl, ↓reduceIte] at hd1 ⊢) <;>
                  (try (unfold GregorianLeap at hl; simp only [Int.dvd_iff_emod_eq_zero] at hl)) <;>
                  omega))
  · intro heq
    have hyeq : y1 = y2 ∧ m1 = m2 := by omega
    rcases hyeq with ⟨rfl, rfl⟩
    unfold marchDays
    omega

private theorem calendarAdd_safe_spec (years : Bool) (d n : I)
    (hd : SafeDay d) (hn : -3000000000 ≤ n.val ∧ n.val ≤ 3000000000) :
    let c := yearmonthday d
    let Δ : Int := if years then 12 * n.val else n.val
    let tot : Int := 12 * c.y.val + (c.m.val - 1) + Δ
    let y' : Int := tot / 12
    let m' : Int := tot % 12 + 1
    let d' : Int := min c.d.val (specMonthDays y' m')
    let res : I := i (marchDays (shiftedYear y' m') (monthOffset m' + d') - 306)
    calendarAdd years d n = .ok res ∧
    yearmonthday res = ⟨i y', i m', i d'⟩ ∧
    res.val = marchDays (shiftedYear y' m') (monthOffset m' + d') - 306 ∧
    -11827 ≤ 1600 * (res.val - d.val) - 48699 * Δ ∧
    1600 * (res.val - d.val) - 48699 * Δ ≤ 7027 := by
  have hs := safeDay_spec d hd
  dsimp only at hs
  obtain ⟨c, hc⟩ : ∃ c, yearmonthday d = c := ⟨_, rfl⟩
  dsimp only
  rw [hc] at hs ⊢
  obtain ⟨hvc, hylo, hyhi, hdval⟩ := hs
  rcases hvc with ⟨hm1, hm2, hd1, hd2⟩
  have hdb := specMonthDays_bounds c.y.val c.m.val
  let Δ : Int := if years then 12 * n.val else n.val
  let tot : Int := 12 * c.y.val + (c.m.val - 1) + Δ
  let y' : Int := tot / 12
  let m' : Int := tot % 12 + 1
  let d' : Int := min c.d.val (specMonthDays y' m')
  have hm' : 1 ≤ m' ∧ m' ≤ 12 := by dsimp only [m']; omega
  have hy' : -10000000000 ≤ y' ∧ y' ≤ 10000000000 := by
    dsimp only [y', tot, Δ]; split <;> omega
  have hdb' := specMonthDays_bounds y' m'
  have hd' : 1 ≤ d' ∧ d' ≤ specMonthDays y' m' := by dsimp only [d']; omega
  have hres_drift_d := gregorian_linear_drift c.y.val c.m.val c.d.val ⟨hm1, hm2⟩
  have hres_drift_r := gregorian_linear_drift y' m' d' hm'
  have htot_eq : 12 * y' + (m' - 1) = 12 * c.y.val + (c.m.val - 1) + Δ := by
    dsimp only [y', m', tot]; omega
  have hdrift : -11827 ≤ 1600 * ((marchDays (shiftedYear y' m') (monthOffset m' + d') - 306) - d.val) - 48699 * Δ ∧
      1600 * ((marchDays (shiftedYear y' m') (monthOffset m' + d') - 306) - d.val) - 48699 * Δ ≤ 7027 := by
    rw [hdval]
    have hdd : c.d.val - 3 ≤ d' ∧ d' ≤ c.d.val := by dsimp only [d']; omega
    rw [htot_eq] at hres_drift_r
    omega
  have hres_in64 : -9223372036854775808 ≤ marchDays (shiftedYear y' m') (monthOffset m' + d') - 306 ∧
      marchDays (shiftedYear y' m') (monthOffset m' + d') - 306 ≤ 9223372036854775807 := by
    have : -36000000000 ≤ Δ ∧ Δ ≤ 36000000000 := by dsimp only [Δ]; split <;> omega
    unfold SafeDay at hd
    omega
  have hres_val : (i (marchDays (shiftedYear y' m') (monthOffset m' + d') - 306)).val =
      marchDays (shiftedYear y' m') (monthOffset m' + d') - 306 :=
    int64_lit_val _ hres_in64
  have hciv : ValidCivil ⟨i y', i m', i d'⟩ := by
    change 1 ≤ (i m').val ∧ (i m').val ≤ 12 ∧ 1 ≤ (i d').val ∧ (i d').val ≤ specMonthDays (i y').val (i m').val
    rw [int64_lit_val y' (by omega), int64_lit_val m' (by omega), int64_lit_val d' (by omega)]
    exact ⟨hm'.1, hm'.2, hd'.1, hd'.2⟩
  have hdate_eq : date ⟨i y', i m', i d'⟩ = .ok (i (marchDays (shiftedYear y' m') (monthOffset m' + d') - 306)) := by
    unfold date
    rw [(DateValidation_proven ⟨i y', i m', i d'⟩).mpr hciv]
    change totaldays ⟨i y', i m', i d'⟩ = _
    rw [totaldays_formula ⟨i y', i m', i d'⟩
      (by change -252522163911150 ≤ (i y').val ∧ (i y').val ≤ 252522163911149; rw [int64_lit_val y' (by omega)]; omega)
      (by change 1 ≤ (i m').val ∧ (i m').val ≤ 12; rw [int64_lit_val m' (by omega)]; exact hm')]
    dsimp only
    rw [int64_lit_val y' (by omega), int64_lit_val m' (by omega), int64_lit_val d' (by omega)]
  have hymd : yearmonthday (i (marchDays (shiftedYear y' m') (monthOffset m' + d') - 306)) = ⟨i y', i m', i d'⟩ := by
    have h := civil_formula_inverse ⟨i y', i m', i d'⟩
      (by change -252522163911150 ≤ (i y').val ∧ (i y').val ≤ 252522163911149; rw [int64_lit_val y' (by omega)]; omega)
      (by change 1 ≤ (i m').val ∧ (i m').val ≤ 12; rw [int64_lit_val m' (by omega)]; exact hm')
      (by change 1 ≤ (i d').val ∧ (i d').val ≤ specMonthDays (i y').val (i m').val;
          rw [int64_lit_val y' (by omega), int64_lit_val m' (by omega), int64_lit_val d' (by omega)]; exact hd')
    dsimp only at h
    rw [int64_lit_val y' (by omega), int64_lit_val m' (by omega), int64_lit_val d' (by omega)] at h
    exact h
  have hadd_eq : calendarAdd years d n = .ok (i (marchDays (shiftedYear y' m') (monthOffset m' + d') - 306)) := by
    cases years
    · change addMonth d n = _
      unfold addMonth monthParts
      rw [hc]
      have hny : yearwrap c.y c.m n = i y' := by
        unfold yearwrap
        apply Subtype.ext
        have h1 : (c.m + n).val = c.m.val + n.val := int64_add_val c.m n (by omega)
        have h2 : (c.m + n - i 1).val = c.m.val + n.val - 1 := by
          rw [int64_sub_val _ _ (by rw [h1, int64_lit_val 1 (by omega)]; omega), h1, int64_lit_val 1 (by omega)]
        have h3 : (qfld (c.m + n - i 1) 12).val = (c.m.val + n.val - 1) / 12 := by
          unfold qfld; rw [h2]; exact int64_lit_val _ (by omega)
        rw [int64_add_val _ _ (by rw [h3]; omega), h3, int64_lit_val y' (by omega)]
        simp only [y', tot, Δ, Bool.false_eq_true, ↓reduceIte]; omega
      have hmm : monthwrap c.m n = i m' := by
        unfold monthwrap mod1
        have h1 : (c.m + n).val = c.m.val + n.val := int64_add_val c.m n (by omega)
        have hq : (qmod (c.m + n) 12).val = (c.m.val + n.val) % 12 := by
          rw [qmod_val_of_pos _ 12 (by decide) (by decide), h1]
        have hmod : (if (qmod (c.m + n) 12).val = 0 then i 12 else qmod (c.m + n) 12).val = m' := by
          by_cases hz : (qmod (c.m + n) 12).val = 0
          · simp only [hz, ↓reduceIte, int64_lit_val 12 (by omega)]
            simp only [m', tot, Δ, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [hz, ↓reduceIte]; rw [hq]
            simp only [m', tot, Δ, Bool.false_eq_true, ↓reduceIte]; omega
        have hpos : ¬ ((if (qmod (c.m + n) 12).val = 0 then i 12 else qmod (c.m + n) 12).val < 0) := by omega
        simp only [hpos, ↓reduceIte]
        apply Subtype.ext
        rw [hmod, int64_lit_val m' (by omega)]
      have hdim : daysinmonth (i y') (i m') = .ok (i (specMonthDays y' m')) := by
        have h := month_table_correct (i y') (i m') (by rw [int64_lit_val m' (by omega)]; exact hm')
        rw [int64_lit_val y' (by omega), int64_lit_val m' (by omega)] at h
        exact h
      have hclamp : (if c.d ≤ i (specMonthDays y' m') then c.d else i (specMonthDays y' m')) = i d' := by
        apply Subtype.ext
        have hle : (c.d ≤ i (specMonthDays y' m')) ↔ c.d.val ≤ specMonthDays y' m' := by
          change c.d.val ≤ (i (specMonthDays y' m')).val ↔ _
          rw [int64_lit_val _ (by omega)]
        by_cases h : c.d ≤ i (specMonthDays y' m')
        · simp only [h, ↓reduceIte]
          have := hle.mp h
          rw [int64_lit_val d' (by omega)]; dsimp only [d']; omega
        · simp only [h, ↓reduceIte]
          have := mt hle.mpr h
          rw [int64_lit_val (specMonthDays y' m') (by omega), int64_lit_val d' (by omega)]
          dsimp only [d']; omega
      simp only [hny, hmm, hdim, jl_bind_ok, jl_pure, hclamp]
      exact hdate_eq
    · change addYear d n = _
      unfold addYear yearParts
      rw [hc]
      have hny : c.y + n = i y' := by
        apply Subtype.ext
        rw [int64_add_val c.y n (by omega), int64_lit_val y' (by omega)]
        simp only [y', tot, Δ, ↓reduceIte]; omega
      have hmeq : c.m = i m' := by
        apply Subtype.ext
        rw [int64_lit_val m' (by omega)]
        simp only [m', tot, Δ, ↓reduceIte]; omega
      have hdim : daysinmonth (i y') (i m') = .ok (i (specMonthDays y' m')) := by
        have h := month_table_correct (i y') (i m') (by rw [int64_lit_val m' (by omega)]; exact hm')
        rw [int64_lit_val y' (by omega), int64_lit_val m' (by omega)] at h
        exact h
      have hclamp : (if c.d ≤ i (specMonthDays y' m') then c.d else i (specMonthDays y' m')) = i d' := by
        apply Subtype.ext
        have hle : (c.d ≤ i (specMonthDays y' m')) ↔ c.d.val ≤ specMonthDays y' m' := by
          change c.d.val ≤ (i (specMonthDays y' m')).val ↔ _
          rw [int64_lit_val _ (by omega)]
        by_cases h : c.d ≤ i (specMonthDays y' m')
        · simp only [h, ↓reduceIte]
          have := hle.mp h
          rw [int64_lit_val d' (by omega)]; dsimp only [d']; omega
        · simp only [h, ↓reduceIte]
          have := mt hle.mpr h
          rw [int64_lit_val (specMonthDays y' m') (by omega), int64_lit_val d' (by omega)]
          dsimp only [d']; omega
      simp only [hny, hmeq, hdim, jl_bind_ok, jl_pure, hclamp]
      exact hdate_eq
  refine ⟨hadd_eq, hymd, hres_val, ?_, ?_⟩
  · rw [hres_val]; exact hdrift.1
  · rw [hres_val]; exact hdrift.2

private theorem calendarAdd_safe_exists (years : Bool) (d n : I)
    (hd : SafeDay d) (hn : -3000000000 ≤ n.val ∧ n.val ≤ 3000000000) :
    let c := yearmonthday d
    let Δ : Int := if years then 12 * n.val else n.val
    let tot : Int := 12 * c.y.val + (c.m.val - 1) + Δ
    ∃ res : I,
      calendarAdd years d n = .ok res ∧
      (yearmonthday res).y.val = tot / 12 ∧
      (yearmonthday res).m.val = tot % 12 + 1 ∧
      (yearmonthday res).d.val = min c.d.val (specMonthDays (tot / 12) (tot % 12 + 1)) ∧
      12 * (yearmonthday res).y.val + ((yearmonthday res).m.val - 1) = tot ∧
      -11827 ≤ 1600 * (res.val - d.val) - 48699 * Δ ∧
      1600 * (res.val - d.val) - 48699 * Δ ≤ 7027 := by
  have hs := safeDay_spec d hd
  dsimp only at hs
  have h := calendarAdd_safe_spec years d n hd hn
  dsimp only at h
  obtain ⟨hadd, hymd, _, hdr1, hdr2⟩ := h
  let c := yearmonthday d
  let Δ : Int := if years then 12 * n.val else n.val
  let tot : Int := 12 * c.y.val + (c.m.val - 1) + Δ
  let y' : Int := tot / 12
  let m' : Int := tot % 12 + 1
  let d' : Int := min c.d.val (specMonthDays y' m')
  have hΔ_bd : -36000000000 ≤ Δ ∧ Δ ≤ 36000000000 := by
    dsimp only [Δ]; cases years <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hy'_bd : -10000000000 ≤ y' ∧ y' ≤ 10000000000 := by
    have := hs.2.1; have := hs.2.2.1; have := hs.1.1; have := hs.1.2.1
    dsimp only [c, y', tot]; omega
  have hm'_bd : 1 ≤ m' ∧ m' ≤ 12 := by dsimp only [m']; omega
  have hd'_bd : 1 ≤ d' ∧ d' ≤ 31 := by
    have := hs.1.2.2.1; have := hs.1.2.2.2
    have := specMonthDays_bounds c.y.val c.m.val
    have := specMonthDays_bounds y' m'
    dsimp only [c, d']; omega
  refine ⟨_, hadd, ?_, ?_, ?_, ?_, hdr1, hdr2⟩
  · rw [hymd]; exact int64_lit_val y' (by omega)
  · rw [hymd]; exact int64_lit_val m' (by omega)
  · rw [hymd]; exact int64_lit_val d' (by omega)
  · rw [hymd, int64_lit_val y' (by omega), int64_lit_val m' (by omega)]
    dsimp only [c, y', m', tot]; omega

private theorem calendarAdd_zero (years : Bool) (d : I) (hd : SafeDay d) :
    calendarAdd years d (i 0) = .ok d := by
  have h0 : (i 0).val = 0 := int64_lit_val 0 (by omega)
  have h := calendarAdd_safe_spec years d (i 0) hd (by rw [h0]; omega)
  dsimp only at h
  have hs := safeDay_spec d hd
  dsimp only at hs
  rcases h with ⟨hadd, _, _, _, _⟩
  rw [hadd]
  apply congrArg Except.ok
  have hΔ : (if years = true then 12 * (i 0).val else (i 0).val) = 0 := by rw [h0]; cases years <;> rfl
  rw [hΔ, Int.add_zero]
  have hy : (12 * (yearmonthday d).y.val + ((yearmonthday d).m.val - 1)) / 12 = (yearmonthday d).y.val := by
    have := hs.1.1; have := hs.1.2.1; omega
  have hm : (12 * (yearmonthday d).y.val + ((yearmonthday d).m.val - 1)) % 12 + 1 = (yearmonthday d).m.val := by
    have := hs.1.1; have := hs.1.2.1; omega
  have hd' : min (yearmonthday d).d.val (specMonthDays (yearmonthday d).y.val (yearmonthday d).m.val) =
      (yearmonthday d).d.val := by have := hs.1.2.2.2; omega
  rw [hy, hm, hd', ← hs.2.2.2, int64_lit_self]

/-! ### Part 2: F64.rem magnitude and sign bounds -/

macro "f64Priv% " id:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `JuliaLean.Runtime.Float id.getId))

local macro "unfoldExtraRemLoop" : tactic => do
  let name := Lean.mkIdent (Lean.mkPrivateNameCore `JuliaLean.Runtime.Float `JuliaLean.Float.F64.extraRemLoop)
  `(tactic| unfold $name:ident)

private abbrev pExtraSign : Nat := f64Priv% JuliaLean.Float.F64.extraSign
private abbrev pExtraFrac : Nat := f64Priv% JuliaLean.Float.F64.extraFrac
private abbrev pExtraExp : Nat := f64Priv% JuliaLean.Float.F64.extraExp
private abbrev pExtraU : Nat → JInt .u64 := f64Priv% JuliaLean.Float.F64.extraU
private abbrev pExtraN : JInt .u64 → Nat := f64Priv% JuliaLean.Float.F64.extraN
private abbrev pExtraShl : JInt .u64 → Nat → JInt .u64 := f64Priv% JuliaLean.Float.F64.extraShl
private abbrev pExtraShr : JInt .u64 → Nat → JInt .u64 := f64Priv% JuliaLean.Float.F64.extraShr
private abbrev pExtraShift : JInt .u64 → Int → JInt .u64 := f64Priv% JuliaLean.Float.F64.extraShift
private abbrev pExtraLz : JInt .u64 → Nat := f64Priv% JuliaLean.Float.F64.extraLz
private abbrev pExtraCountTz : Nat → Nat → Nat := f64Priv% JuliaLean.Float.F64.extraCountTz
private abbrev pExtraTz : JInt .u64 → Nat := f64Priv% JuliaLean.Float.F64.extraTz
private abbrev pExtraCopySign : F64 → F64 → F64 := f64Priv% JuliaLean.Float.F64.extraCopySign
private abbrev pExtraMantissa : F64 → JInt .u64 := f64Priv% JuliaLean.Float.F64.extraMantissa
private abbrev pExtraToFloat : JInt .u64 → JInt .u64 → F64 := f64Priv% JuliaLean.Float.F64.extraToFloat
private abbrev pExtraRemLoop : Nat → Nat → JInt .u64 → JInt .u64 → JInt .u64 :=
  f64Priv% JuliaLean.Float.F64.extraRemLoop
private abbrev pExtraRemInternal : F64 → F64 → F64 := f64Priv% JuliaLean.Float.F64.extraRemInternal

private theorem pExtraU_val (n : Nat) (hn : n < 2 ^ 64) : (pExtraU n).val = n := by
  change wrapInt .u64 (Int.ofNat n) = n
  exact decU64_wrap n (by omega) (by omega)

private theorem pExtraN_u (n : Nat) (hn : n < 2 ^ 64) : pExtraN (pExtraU n) = n := by
  change (pExtraU n).val.toNat = n
  rw [pExtraU_val n hn]; omega

private theorem pExtraN_lt (x : JInt .u64) : pExtraN x < 2 ^ 64 := by
  have hb := decU64_bounds x
  change x.val.toNat < 2 ^ 64
  omega

private theorem pExtraN_eq_val (x : JInt .u64) : ((pExtraN x : Nat) : Int) = x.val := by
  have hb := decU64_bounds x
  change (x.val.toNat : Int) = x.val
  omega

private theorem pExtraCountTz_dvd (n u : Nat) (hu : 0 < u) :
    2 ^ pExtraCountTz n u ∣ u ∧ pExtraCountTz n u ≤ u.log2 := by
  induction n generalizing u with
  | zero =>
    change 2 ^ 0 ∣ u ∧ 0 ≤ u.log2
    exact ⟨Nat.one_dvd u, Nat.zero_le _⟩
  | succ n ih =>
    change (if u % 2 == 1 then 0 else 1 + pExtraCountTz n (u >>> 1)) |> fun k => 2 ^ k ∣ u ∧ k ≤ u.log2
    by_cases hodd : u % 2 = 1
    · simp only [hodd, beq_self_eq_true, ↓reduceIte, Nat.pow_zero]
      exact ⟨Nat.one_dvd u, Nat.zero_le _⟩
    · have hev : (u % 2 == 1) = false := beq_eq_false_iff_ne.mpr hodd
      simp only [hev, Bool.false_eq_true, ↓reduceIte]
      have hdiv_pos : 0 < u >>> 1 := by simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
      obtain ⟨hdvd, hlog⟩ := ih (u >>> 1) hdiv_pos
      have hshift : u >>> 1 = u / 2 := by simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      rw [hshift] at hdvd hlog ⊢
      have hlog_eq : u.log2 = (u / 2).log2 + 1 := by
        rw [Nat.log2_def]; simp only [show 2 ≤ u by omega, ↓reduceIte]
      constructor
      · rcases hdvd with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        rw [Nat.add_comm 1, Nat.pow_succ', Nat.mul_assoc, ← hq]; omega
      · omega

private theorem pExtraRemLoop_lt (n s : Nat) (mx my : JInt .u64) (hmy : 0 < pExtraN my) :
    pExtraN (pExtraRemLoop n s mx my) < pExtraN my := by
  induction n using Nat.strongRecOn generalizing mx with
  | ind n ih =>
    unfold pExtraRemLoop
    unfoldExtraRemLoop
    dsimp only
    split
    · rename_i hlt
      exact ih (n - (s + 1)) (by omega) _
    · have hmod := Nat.mod_lt (pExtraN (pExtraShl mx n)) hmy
      have hlt64 : pExtraN (pExtraShl mx n) % pExtraN my < 2 ^ 64 := Nat.lt_trans hmod (pExtraN_lt my)
      rw [pExtraN_u _ hlt64]
      exact hmod

private theorem nat_land_eq_and (a b : Nat) : Nat.land a b = a &&& b := rfl
private theorem nat_lor_eq_or (a b : Nat) : Nat.lor a b = a ||| b := rfl

private theorem nat_land_mask_pow2 (x k : Nat) : Nat.land x (2 ^ k - 1) = x % 2 ^ k := by
  rw [nat_land_eq_and]; exact Nat.and_two_pow_sub_one_eq_mod x k

private theorem nat_lor_disjoint_52 (a b : Nat) (ha : a < 2 ^ 52) :
    Nat.lor a (b * 2 ^ 52) = b * 2 ^ 52 + a := by
  rw [nat_lor_eq_or, Nat.or_comm]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, show b * 2 ^ 52 = 2 ^ 52 * b from Nat.mul_comm b (2 ^ 52),
    Nat.testBit_two_pow_mul_add b ha j,
    show 2 ^ 52 * b = b <<< 52 by rw [Nat.shiftLeft_eq, Nat.mul_comm],
    Nat.testBit_shiftLeft]
  by_cases hj : j < 52
  · have hlt : ¬ (52 ≤ j) := by omega
    simp only [hj, hlt, decide_false, Bool.false_and, Bool.false_or, ↓reduceIte]
  · have hge : 52 ≤ j := by omega
    have ha0 : a.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hge))
    simp only [hj, hge, decide_true, Bool.true_and, ha0, Bool.or_false, ↓reduceIte]

private theorem pExtraToFloat_lt (num ep : JInt .u64) (ay_exp ay_frac right : Nat)
    (hright : right ≤ 52) (hay_exp : 100 ≤ ay_exp ∧ ay_exp < 2047) (hay_frac : ay_frac < 2 ^ 52)
    (hep : pExtraN ep = ay_exp - 1 + right)
    (hnum : pExtraN num * 2 ^ right < 2 ^ 52 + ay_frac) :
    F64.toBits (pExtraToFloat num ep) < ay_exp * 2 ^ 52 + ay_frac := by
  have hnum_lt53 : pExtraN num < 2 ^ 53 := by
    have h1 : 1 ≤ 2 ^ right := Nat.two_pow_pos right
    have h2 : pExtraN num ≤ pExtraN num * 2 ^ right := Nat.le_mul_of_pos_right _ h1
    omega
  have hepi : (JInt.wrap .i64 ep.val).val = ay_exp - 1 + right := by
    have heqv := pExtraN_eq_val ep
    rw [hep] at heqv
    rw [← heqv]
    have hval : (JInt.wrap .i64 ((ay_exp - 1 + right : Nat) : Int)).val = ((ay_exp - 1 + right : Nat) : Int) :=
      int64_lit_val ((ay_exp - 1 + right : Nat) : Int) (by omega)
    rw [hval, Int.natCast_add, Int.natCast_sub (by omega : 1 ≤ ay_exp), Int.natCast_one]
  change F64.toBits (
    let epint := JInt.wrap .i64 ep.val
    let lz := JInt.wrap .i64 (Int.ofNat (pExtraLz num) - 11)
    let number := pExtraShift num lz.val
    let epint := epint - lz
    if epint.val ≥ 0 then
      F64.ofBits (Nat.lor (Nat.land (pExtraN number) pExtraFrac)
        (Nat.land (pExtraN (pExtraShl (JInt.wrap .u64 (epint + JInt.wrap .i64 1).val) 52)) pExtraExp))
    else F64.ofBits (Nat.land (pExtraN (pExtraShift number epint.val)) pExtraFrac)) < _
  dsimp only
  have hlz_def : pExtraLz num = if pExtraN num == 0 then 64 else 63 - (pExtraN num).log2 := rfl
  have hlz_bounds : 11 ≤ pExtraLz num ∧ pExtraLz num ≤ 64 ∧
      (pExtraN num = 0 → pExtraLz num = 64) ∧
      (0 < pExtraN num → pExtraLz num = 63 - (pExtraN num).log2 ∧ 11 + right ≤ pExtraLz num) := by
    rw [hlz_def]
    by_cases hz : pExtraN num = 0
    · simp only [hz, beq_self_eq_true, ↓reduceIte]
      exact ⟨by decide, by decide, fun _ => trivial, fun h => by omega⟩
    · have hnz : (pExtraN num == 0) = false := beq_eq_false_iff_ne.mpr hz
      simp only [hnz, Bool.false_eq_true, ↓reduceIte]
      have hlt_pow : pExtraN num < 2 ^ (53 - right) := by
        have hmul : pExtraN num * 2 ^ right < 2 ^ (53 - right) * 2 ^ right := by
          rw [← Nat.pow_add, show 53 - right + right = 53 by omega]; omega
        exact Nat.lt_of_mul_lt_mul_right hmul
      have hlog_le : (pExtraN num).log2 ≤ 52 - right := by
        have h1 : 2 ^ (pExtraN num).log2 ≤ pExtraN num := Nat.log2_self_le hz
        have h2 : 2 ^ (pExtraN num).log2 < 2 ^ (53 - right) := Nat.lt_of_le_of_lt h1 hlt_pow
        have h3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
        omega
      refine ⟨by omega, by omega, fun h => absurd h hz, fun _ => ⟨trivial, by omega⟩⟩
  have hlzv : (JInt.wrap .i64 (Int.ofNat (pExtraLz num) - 11)).val = (pExtraLz num : Int) - 11 := by
    have h1 : Int.ofNat (pExtraLz num) = (pExtraLz num : Int) := rfl
    rw [h1]
    exact int64_lit_val ((pExtraLz num : Int) - 11) (by omega)
  have hep2v : (JInt.wrap .i64 ep.val - JInt.wrap .i64 (Int.ofNat (pExtraLz num) - 11)).val =
      (ay_exp : Int) - 1 + right - ((pExtraLz num : Int) - 11) := by
    rw [int64_sub_val _ _ (by rw [hepi, hlzv]; omega), hepi, hlzv]
  have hge0 : (JInt.wrap .i64 ep.val - JInt.wrap .i64 (Int.ofNat (pExtraLz num) - 11)).val ≥ 0 := by
    rw [hep2v]; omega
  simp only [hge0, ↓reduceIte]
  let e_out : Nat := ay_exp + right - (pExtraLz num - 11)
  have h1v : (JInt.wrap .i64 1).val = 1 := int64_lit_val 1 (by omega)
  have he_out_val : ((JInt.wrap .i64 ep.val - JInt.wrap .i64 (Int.ofNat (pExtraLz num) - 11)) + JInt.wrap .i64 1).val =
      (e_out : Int) := by
    rw [int64_add_val _ _ (by rw [hep2v, h1v]; omega), hep2v, h1v]
    dsimp only [e_out]; omega
  have he_out_lt : e_out < 2047 := by dsimp only [e_out]; omega
  have hexp_bits : Nat.land (pExtraN (pExtraShl (JInt.wrap .u64
      ((JInt.wrap .i64 ep.val - JInt.wrap .i64 (Int.ofNat (pExtraLz num) - 11)) + JInt.wrap .i64 1).val) 52)) pExtraExp =
      e_out * 2 ^ 52 := by
    rw [he_out_val]
    have hu : pExtraN (JInt.wrap .u64 (e_out : Int)) = e_out := pExtraN_u e_out (by omega)
    change Nat.land (pExtraN (if 52 ≥ 64 then pExtraU 0 else pExtraU (pExtraN (JInt.wrap .u64 (e_out : Int)) <<< 52))) 0x7ff0000000000000 = _
    simp only [show ¬ (52 ≥ 64) by decide, ↓reduceIte, hu, Nat.shiftLeft_eq]
    rw [pExtraN_u _ (by omega)]
    have hmask : 0x7ff0000000000000 = 2047 * 2 ^ 52 := by decide
    rw [hmask, nat_land_eq_and]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    by_cases hj : j < 52
    · have h0 : (e_out * 2 ^ 52).testBit j = false := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [show ¬ (52 ≤ j) by omega]
      rw [h0, Bool.false_and]
    · have h1 : (e_out * 2 ^ 52).testBit j = e_out.testBit (j - 52) := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [show 52 ≤ j by omega]
      have h2 : (2047 * 2 ^ 52).testBit j = (2047 : Nat).testBit (j - 52) := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [show 52 ≤ j by omega]
      rw [h1, h2]
      by_cases hj2 : j - 52 < 11
      · have : (2047 : Nat).testBit (j - 52) = true := by
          rw [show (2047 : Nat) = 2 ^ 11 - 1 by decide, Nat.testBit_two_pow_sub_one]; simp [hj2]
        rw [this, Bool.and_true]
      · have h0 : e_out.testBit (j - 52) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : e_out < 2 ^ 11)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [h0, Bool.false_and]
  rw [hexp_bits]
  let frac_out := Nat.land (pExtraN (pExtraShift num (JInt.wrap .i64 (Int.ofNat (pExtraLz num) - 11)).val)) pExtraFrac
  have hfrac_eq : frac_out = pExtraN (pExtraShift num ((pExtraLz num : Int) - 11)) % 2 ^ 52 := by
    dsimp only [frac_out]; rw [hlzv]; exact nat_land_mask_pow2 _ 52
  have hfrac_lt : frac_out < 2 ^ 52 := by rw [hfrac_eq]; exact Nat.mod_lt _ (by decide)
  rw [nat_lor_disjoint_52 _ _ hfrac_lt, tb_ofBits, Nat.mod_eq_of_lt (by omega)]
  by_cases hz : pExtraN num = 0
  · have hlz64 := hlz_bounds.2.2.1 hz
    have he_lt : e_out < ay_exp := by dsimp only [e_out]; omega
    omega
  · obtain ⟨hlz_eq, hlz_ge⟩ := hlz_bounds.2.2.2 (by omega)
    by_cases hstrict : 11 + right < pExtraLz num
    · have he_lt : e_out < ay_exp := by dsimp only [e_out]; omega
      omega
    · have hlz_r : pExtraLz num = 11 + right := by omega
      have he_eq : e_out = ay_exp := by dsimp only [e_out]; omega
      have hlog_eq : (pExtraN num).log2 = 52 - right := by omega
      have hge_pow : 2 ^ (52 - right) ≤ pExtraN num := by
        rw [← hlog_eq]; exact Nat.log2_self_le hz
      have hmul_ge : 2 ^ 52 ≤ pExtraN num * 2 ^ right := by
        calc 2 ^ 52 = 2 ^ (52 - right) * 2 ^ right := by rw [← Nat.pow_add]; congr 1; omega
          _ ≤ pExtraN num * 2 ^ right := Nat.mul_le_mul_right _ hge_pow
      have hsh : pExtraN (pExtraShift num ((pExtraLz num : Int) - 11)) = pExtraN num * 2 ^ right := by
        change pExtraN (if ((pExtraLz num : Int) - 11) < 0 then _ else pExtraShl num ((pExtraLz num : Int) - 11).toNat) = _
        have hnn : ¬ (((pExtraLz num : Int) - 11) < 0) := by omega
        have htn : ((pExtraLz num : Int) - 11).toNat = right := by omega
        simp only [hnn, ↓reduceIte, htn]
        change pExtraN (if right ≥ 64 then pExtraU 0 else pExtraU (pExtraN num <<< right)) = _
        simp only [show ¬ (right ≥ 64) by omega, ↓reduceIte, Nat.shiftLeft_eq]
        exact pExtraN_u _ (by omega)
      rw [he_eq, hfrac_eq, hsh]
      have hmod : (pExtraN num * 2 ^ right) % 2 ^ 52 = pExtraN num * 2 ^ right - 2 ^ 52 := by omega
      omega

private theorem pExtraRemInternal_unfold (x y : F64) :
    pExtraRemInternal x y = (Id.run do
      let xuint := pExtraU (F64.toBits x)
      let yuint := pExtraU (F64.toBits y)
      if xuint.val ≤ yuint.val then
        if xuint.val < yuint.val then return x
        return F64.zero
      let ex := pExtraU (F64.toBits x >>> 52)
      let ey := pExtraU (F64.toBits y >>> 52)
      if ey.val > 52 && (ex - ey).val ≤ 11 then
        let mx := pExtraMantissa x
        let my := pExtraMantissa y
        let d := pExtraU (pExtraN (pExtraShl mx (pExtraN (ex - ey))) % pExtraN my)
        if d.val == 0 then return F64.zero
        return pExtraToFloat d (ey - pExtraU 1)
      if ex.val == 0 && ey.val == 0 then
        return F64.ofBits (Nat.land (pExtraN xuint % pExtraN yuint) pExtraFrac)
      let mut mx := pExtraMantissa x
      let ex := ex - pExtraU 1
      let mut my := pExtraMantissa y
      let mut ey := ey
      let mut lzmy := 11
      if ey.val > 0 then ey := ey - pExtraU 1
      else
        my := pExtraU (Nat.land (F64.toBits y) pExtraFrac)
        lzmy := pExtraLz my
      let tzmy := pExtraTz my
      let side := lzmy + tzmy
      let mut diff := ex - ey
      let right := min (pExtraN diff) tzmy
      my := pExtraShr my right
      diff := diff - pExtraU right
      ey := ey + pExtraU right
      let left := min (pExtraN diff) 11
      mx := pExtraShl mx left
      diff := diff - pExtraU left
      mx := pExtraU (pExtraN mx % pExtraN my)
      if mx.val == 0 then return F64.zero
      if diff.val == 0 then return pExtraToFloat mx ey
      return pExtraToFloat (pExtraRemLoop (pExtraN diff) (side - 1) mx my) ey) := rfl

private theorem pExtraRemInternal_spec (ax ay : F64)
    (hax_pos : F64.toBits ax < 2 ^ 63) (hay_pos : F64.toBits ay < 2 ^ 63)
    (hax_fin : F64.isfinite ax = true) (hay_fin : F64.isfinite ay = true)
    (hey : 100 ≤ F64.exponentField ay) :
    F64.toBits (pExtraRemInternal ax ay) < F64.toBits ay ∧
    (F64.toBits ax < F64.toBits ay → pExtraRemInternal ax ay = ax) := by
  have hay_exp_lt : F64.exponentField ay < 2047 := by
    have := Nat.mod_lt (F64.toBits ay / 2 ^ 52) (by decide : 0 < 2048)
    simp only [F64.isfinite, bne_iff_ne] at hay_fin
    unfold F64.exponentField at *; omega
  have hax_exp_lt : F64.exponentField ax < 2047 := by
    have := Nat.mod_lt (F64.toBits ax / 2 ^ 52) (by decide : 0 < 2048)
    simp only [F64.isfinite, bne_iff_ne] at hax_fin
    unfold F64.exponentField at *; omega
  have hay_exp_eq : F64.toBits ay >>> 52 = F64.exponentField ay := by
    rw [Nat.shiftRight_eq_div_pow]; unfold F64.exponentField; omega
  have hax_exp_eq : F64.toBits ax >>> 52 = F64.exponentField ax := by
    rw [Nat.shiftRight_eq_div_pow]; unfold F64.exponentField; omega
  have hay_frac_lt : F64.fraction ay < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hay_decomp : F64.toBits ay = F64.exponentField ay * 2 ^ 52 + F64.fraction ay := by
    unfold F64.exponentField F64.fraction; omega
  have hxu : (pExtraU (F64.toBits ax)).val = F64.toBits ax := pExtraU_val _ (by omega)
  have hyu : (pExtraU (F64.toBits ay)).val = F64.toBits ay := pExtraU_val _ (by omega)
  have hmy_val : pExtraN (pExtraMantissa ay) = 2 ^ 52 + F64.fraction ay := by
    change pExtraN (pExtraU (Nat.land (F64.toBits ay) pExtraFrac +
      if F64.toBits ay >>> 52 == 0 then 0 else 2 ^ 52)) = _
    rw [show pExtraFrac = 2 ^ 52 - 1 by decide, nat_land_mask_pow2, hay_exp_eq,
      show (F64.exponentField ay == 0) = false by exact beq_eq_false_iff_ne.mpr (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [pExtraN_u _ (by unfold F64.fraction at hay_frac_lt; omega)]
    unfold F64.fraction; omega
  rw [pExtraRemInternal_unfold]
  simp only [Id.run, pure, hxu, hyu]
  by_cases hle : F64.toBits ax ≤ F64.toBits ay
  · have hle' : (F64.toBits ax : Int) ≤ (F64.toBits ay : Int) := Int.ofNat_le.mpr hle
    simp only [hle', ↓reduceIte]
    by_cases hlt : F64.toBits ax < F64.toBits ay
    · have hlt' : (F64.toBits ax : Int) < (F64.toBits ay : Int) := Int.ofNat_lt.mpr hlt
      simp only [hlt', ↓reduceIte]
      exact ⟨hlt, fun _ => trivial⟩
    · have hlt' : ¬ ((F64.toBits ax : Int) < (F64.toBits ay : Int)) := by omega
      simp only [hlt', ↓reduceIte]
      refine ⟨?_, fun h => absurd h hlt⟩
      change 0 < F64.toBits ay; omega
  · have hle' : ¬ ((F64.toBits ax : Int) ≤ (F64.toBits ay : Int)) := by omega
    simp only [hle', ↓reduceIte]
    refine ⟨?_, fun h => absurd (Nat.le_of_lt h) hle⟩
    have hgt : F64.toBits ay < F64.toBits ax := by omega
    have hex_ge : F64.exponentField ay ≤ F64.exponentField ax := by
      unfold F64.exponentField at *; omega
    have hexv : (pExtraU (F64.toBits ax >>> 52)).val = F64.exponentField ax := by
      rw [hax_exp_eq]; exact pExtraU_val _ (by omega)
    have heyv : (pExtraU (F64.toBits ay >>> 52)).val = F64.exponentField ay := by
      rw [hay_exp_eq]; exact pExtraU_val _ (by omega)
    have hdiff0 : (pExtraU (F64.toBits ax >>> 52) - pExtraU (F64.toBits ay >>> 52)).val =
        (F64.exponentField ax : Int) - F64.exponentField ay := by
      change wrapInt .u64 ((pExtraU (F64.toBits ax >>> 52)).val - (pExtraU (F64.toBits ay >>> 52)).val) = _
      rw [hexv, heyv]; exact decU64_wrap _ (by omega) (by omega)
    by_cases hbr2 : F64.exponentField ax - F64.exponentField ay ≤ 11
    · have hcond2 : (decide ((pExtraU (F64.toBits ay >>> 52)).val > 52) &&
          decide ((pExtraU (F64.toBits ax >>> 52) - pExtraU (F64.toBits ay >>> 52)).val ≤ 11)) = true := by
        rw [heyv, hdiff0]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      simp only [hcond2, ↓reduceIte]
      let d := pExtraU (pExtraN (pExtraShl (pExtraMantissa ax)
        (pExtraN (pExtraU (F64.toBits ax >>> 52) - pExtraU (F64.toBits ay >>> 52)))) %
        pExtraN (pExtraMantissa ay))
      change F64.toBits (if d.val == 0 then F64.zero else pExtraToFloat d (pExtraU (F64.toBits ay >>> 52) - pExtraU 1)) < F64.toBits ay
      by_cases hd0 : d.val = 0
      · simp only [hd0, beq_self_eq_true, ↓reduceIte]
        change 0 < F64.toBits ay; omega
      · simp only [beq_eq_false_iff_ne.mpr hd0, Bool.false_eq_true, ↓reduceIte]
        have hd_lt : pExtraN d < 2 ^ 52 + F64.fraction ay := by
          dsimp only [d]
          have hmy_pos : 0 < pExtraN (pExtraMantissa ay) := by rw [hmy_val]; omega
          have hmod := Nat.mod_lt (pExtraN (pExtraShl (pExtraMantissa ax)
            (pExtraN (pExtraU (F64.toBits ax >>> 52) - pExtraU (F64.toBits ay >>> 52))))) hmy_pos
          have hmod_lt64 := Nat.lt_trans hmod (pExtraN_lt _)
          rw [pExtraN_u _ hmod_lt64, ← hmy_val]
          exact hmod
        have hep : pExtraN (pExtraU (F64.toBits ay >>> 52) - pExtraU 1) = F64.exponentField ay - 1 + 0 := by
          change (wrapInt .u64 ((pExtraU (F64.toBits ay >>> 52)).val - (pExtraU 1).val)).toNat = _
          rw [heyv, pExtraU_val 1 (by decide), decU64_wrap _ (by omega) (by omega)]; omega
        have hres := pExtraToFloat_lt d (pExtraU (F64.toBits ay >>> 52) - pExtraU 1)
          (F64.exponentField ay) (F64.fraction ay) 0
          (by decide) ⟨hey, hay_exp_lt⟩ hay_frac_lt hep
          (by rw [Nat.pow_zero, Nat.mul_one]; exact hd_lt)
        rw [← hay_decomp] at hres
        exact hres
    · have hcond2 : (decide ((pExtraU (F64.toBits ay >>> 52)).val > 52) &&
          decide ((pExtraU (F64.toBits ax >>> 52) - pExtraU (F64.toBits ay >>> 52)).val ≤ 11)) = false := by
        rw [heyv, hdiff0]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
      have hcond3 : ((pExtraU (F64.toBits ax >>> 52)).val == 0 && (pExtraU (F64.toBits ay >>> 52)).val == 0) = false := by
        rw [heyv]; simp only [beq_eq_false_iff_ne.mpr (by omega : (F64.exponentField ay : Int) ≠ 0), Bool.and_false]
      have hey_pos : (pExtraU (F64.toBits ay >>> 52)).val > 0 := by rw [heyv]; omega
      simp only [hcond2, hcond3, hey_pos, Bool.false_eq_true, ↓reduceIte]
      have htz_spec := pExtraCountTz_dvd 64 (pExtraN (pExtraMantissa ay)) (by rw [hmy_val]; omega)
      have hmy_log : (pExtraN (pExtraMantissa ay)).log2 = 52 := by
        have hlo : 2 ^ 52 ≤ pExtraN (pExtraMantissa ay) := by rw [hmy_val]; omega
        have hhi : pExtraN (pExtraMantissa ay) < 2 ^ 53 := by rw [hmy_val]; omega
        have ha : 52 ≤ (pExtraN (pExtraMantissa ay)).log2 :=
          (Nat.le_log2 (by rw [hmy_val]; omega)).mpr hlo
        have hb : (pExtraN (pExtraMantissa ay)).log2 < 53 :=
          (Nat.log2_lt (by rw [hmy_val]; omega)).mpr hhi
        omega
      let tzmy := pExtraTz (pExtraMantissa ay)
      have htz_le : tzmy ≤ 52 := by
        change pExtraCountTz 64 (pExtraN (pExtraMantissa ay)) ≤ 52
        omega
      let ex1 := pExtraU (F64.toBits ax >>> 52) - pExtraU 1
      let ey1 := pExtraU (F64.toBits ay >>> 52) - pExtraU 1
      have hex1v : ex1.val = (F64.exponentField ax : Int) - 1 := by
        change wrapInt .u64 ((pExtraU (F64.toBits ax >>> 52)).val - (pExtraU 1).val) = _
        rw [hexv, pExtraU_val 1 (by decide)]; exact decU64_wrap _ (by omega) (by omega)
      have hey1v : ey1.val = (F64.exponentField ay : Int) - 1 := by
        change wrapInt .u64 ((pExtraU (F64.toBits ay >>> 52)).val - (pExtraU 1).val) = _
        rw [heyv, pExtraU_val 1 (by decide)]; exact decU64_wrap _ (by omega) (by omega)
      let diff0 := ex1 - ey1
      have hdiff0v : diff0.val = (F64.exponentField ax : Int) - F64.exponentField ay := by
        change wrapInt .u64 (ex1.val - ey1.val) = _
        rw [hex1v, hey1v, decU64_wrap _ (by omega) (by omega)]; omega
      let right := min (pExtraN diff0) tzmy
      have hright_le : right ≤ 52 := Nat.le_trans (Nat.min_le_right _ _) htz_le
      have hright_dvd : 2 ^ right ∣ pExtraN (pExtraMantissa ay) := by
        have hpow : 2 ^ right ∣ 2 ^ tzmy := Nat.pow_dvd_pow 2 (Nat.min_le_right _ _)
        exact Nat.dvd_trans hpow htz_spec.1
      let my' := pExtraShr (pExtraMantissa ay) right
      have hmy'_mul : pExtraN my' * 2 ^ right = 2 ^ 52 + F64.fraction ay := by
        have hshr : pExtraN my' = pExtraN (pExtraMantissa ay) / 2 ^ right := by
          change pExtraN (pExtraU (pExtraN (pExtraMantissa ay) >>> right)) = _
          rw [Nat.shiftRight_eq_div_pow]
          exact pExtraN_u _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (pExtraN_lt _))
        rw [hshr, Nat.div_mul_cancel hright_dvd, hmy_val]
      have hmy'_pos : 0 < pExtraN my' := by
        have h1 : 0 < pExtraN my' * 2 ^ right := by rw [hmy'_mul]; omega
        exact Nat.pos_of_mul_pos_right h1
      let ey2 := ey1 + pExtraU right
      have hey2n : pExtraN ey2 = F64.exponentField ay - 1 + right := by
        change (wrapInt .u64 (ey1.val + (pExtraU right).val)).toNat = _
        rw [hey1v, pExtraU_val right (by omega), decU64_wrap _ (by omega) (by omega)]; omega
      let diff1 := diff0 - pExtraU right
      let left := min (pExtraN diff1) 11
      let mx1 := pExtraShl (pExtraMantissa ax) left
      let diff2 := diff1 - pExtraU left
      let mx2 := pExtraU (pExtraN mx1 % pExtraN my')
      have hmx2_lt : pExtraN mx2 < pExtraN my' := by
        have hmod := Nat.mod_lt (pExtraN mx1) hmy'_pos
        dsimp only [mx2]; rw [pExtraN_u _ (Nat.lt_trans hmod (pExtraN_lt my'))]; exact hmod
      change F64.toBits (if mx2.val == 0 then F64.zero
        else if diff2.val == 0 then pExtraToFloat mx2 ey2
        else pExtraToFloat (pExtraRemLoop (pExtraN diff2) (11 + tzmy - 1) mx2 my') ey2) < F64.toBits ay
      by_cases hmx0 : mx2.val = 0
      · simp only [hmx0, beq_self_eq_true, ↓reduceIte]
        change 0 < F64.toBits ay; omega
      · simp only [beq_eq_false_iff_ne.mpr hmx0, Bool.false_eq_true, ↓reduceIte]
        by_cases hdiff0' : diff2.val = 0
        · simp only [hdiff0', beq_self_eq_true, ↓reduceIte]
          have hres := pExtraToFloat_lt mx2 ey2 (F64.exponentField ay) (F64.fraction ay) right
            hright_le ⟨hey, hay_exp_lt⟩ hay_frac_lt hey2n
            (by rw [← hmy'_mul]; exact Nat.mul_lt_mul_of_pos_right hmx2_lt (Nat.two_pow_pos right))
          rw [← hay_decomp] at hres
          exact hres
        · simp only [beq_eq_false_iff_ne.mpr hdiff0', Bool.false_eq_true, ↓reduceIte]
          have hloop := pExtraRemLoop_lt (pExtraN diff2) (11 + tzmy - 1) mx2 my' hmy'_pos
          have hres := pExtraToFloat_lt _ ey2 (F64.exponentField ay) (F64.fraction ay) right
            hright_le ⟨hey, hay_exp_lt⟩ hay_frac_lt hey2n
            (by rw [← hmy'_mul]; exact Nat.mul_lt_mul_of_pos_right hloop (Nat.two_pow_pos right))
          rw [← hay_decomp] at hres
          exact hres

private theorem pExtraCopySign_props (a x : F64) (ha : F64.toBits a < 2 ^ 63) :
    F64.toBits (F64.abs (pExtraCopySign a x)) = F64.toBits a ∧
    F64.signbit (pExtraCopySign a x) = F64.signbit x ∧
    (F64.toBits a = F64.toBits (F64.abs x) → pExtraCopySign a x = x) := by
  have hxlt := tb_lt x
  have h1 : F64.toBits (F64.abs a) = F64.toBits a := by
    rw [tb_abs, Nat.mod_eq_of_lt ha]
  have h2 : Nat.land (F64.toBits x) pExtraSign = if F64.signbit x then 2 ^ 63 else 0 := by
    rw [show pExtraSign = 2 ^ 63 by decide, nat_land_eq_and]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hj : j = 63
    · subst hj
      simp only [decide_true, Bool.and_true]
      have htb : (F64.toBits x).testBit 63 = F64.signbit x := by
        rw [Nat.testBit_eq_decide_div_mod_eq]; unfold F64.signbit; apply Bool.eq_iff_iff.mpr; simp; omega
      rw [htb]
      cases F64.signbit x <;> decide
    · have hne : ¬ (63 = j) := Ne.symm hj
      simp only [hne, decide_false, Bool.and_false]
      cases F64.signbit x
      · simp
      · simp only [↓reduceIte, Nat.testBit_two_pow, hne, decide_false]
  have hlor : Nat.lor (F64.toBits a) (if F64.signbit x then 2 ^ 63 else 0) =
      (if F64.signbit x then 2 ^ 63 else 0) + F64.toBits a := by
    cases F64.signbit x
    · simp
    · simp only [↓reduceIte]
      rw [nat_lor_eq_or]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_or, Nat.testBit_two_pow,
        show 2 ^ 63 + F64.toBits a = 2 ^ 63 * 1 + F64.toBits a by omega,
        Nat.testBit_two_pow_mul_add 1 ha j]
      by_cases hj : j < 63
      · have hne : ¬ (63 = j) := by omega
        simp only [hj, hne, decide_false, Bool.or_false, ↓reduceIte]
      · have ha0 : (F64.toBits a).testBit j = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
        simp only [hj, ha0, Bool.false_or, ↓reduceIte]
        by_cases h63 : j = 63
        · subst h63; decide
        · have hne : ¬ (63 = j) := by omega
          have hlt1 : 1 < 2 ^ (j - 63) := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ j - 63); omega
          simp only [hne, decide_false, Nat.testBit_lt_two_pow hlt1]
  have hbits : F64.toBits (pExtraCopySign a x) = (if F64.signbit x then 2 ^ 63 else 0) + F64.toBits a := by
    change F64.toBits (F64.ofBits (Nat.lor (F64.toBits (F64.abs a)) (Nat.land (F64.toBits x) pExtraSign))) = _
    rw [h1, h2, hlor, tb_ofBits, Nat.mod_eq_of_lt (by cases F64.signbit x <;> simp <;> omega)]
  refine ⟨?_, ?_, ?_⟩
  · rw [tb_abs, hbits]
    cases F64.signbit x <;> simp <;> omega
  · unfold F64.signbit at *; rw [hbits]
    cases hs : decide (F64.toBits x ≥ 2 ^ 63) <;> simp <;> omega
  · intro heq
    apply f64_ext
    rw [hbits, heq, tb_abs]
    unfold F64.signbit
    cases hs : decide (F64.toBits x ≥ 2 ^ 63) <;> simp at hs ⊢ <;> omega

private theorem f64_rem_spec (x y : F64)
    (hxf : F64.isfinite x = true) (hyf : F64.isfinite y = true) (hey : 100 ≤ F64.exponentField y) :
    F64.isfinite (F64.rem x y) = true ∧
    F64.toBits (F64.abs (F64.rem x y)) < F64.toBits (F64.abs y) ∧
    F64.signbit (F64.rem x y) = F64.signbit x ∧
    (F64.toBits (F64.abs x) < F64.toBits (F64.abs y) → F64.rem x y = x) := by
  have hy_lt := tb_lt y
  have hay_lt : F64.toBits (F64.abs y) < 2 ^ 63 := by rw [tb_abs]; exact Nat.mod_lt _ (by decide)
  have hay_exp : F64.exponentField (F64.abs y) = F64.exponentField y := by
    unfold F64.exponentField; rw [tb_abs]; omega
  have hay_fin : F64.isfinite (F64.abs y) = true := by
    unfold F64.isfinite at *; rw [hay_exp]; exact hyf
  have hy_nz : F64.iszero y = false := by
    rw [iszero_f]; unfold F64.exponentField at hey; omega
  have hy_exp_lt : F64.exponentField y < 2047 := by
    have := Nat.mod_lt (F64.toBits y / 2 ^ 52) (by decide : 0 < 2048)
    simp only [F64.isfinite, bne_iff_ne] at hyf; unfold F64.exponentField at *; omega
  have hay_pos : 0 < F64.toBits (F64.abs y) := by
    rw [tb_abs]; unfold F64.exponentField at hey; omega
  unfold F64.rem
  by_cases hxz : F64.iszero x = true
  · have hxn : F64.isinf x = false := finite_not_inf x hxf
    have hyn : F64.isnan y = false := finite_not_nan y hyf
    simp only [hxf, hxz, hyf, hy_nz, hxn, hyn, Bool.not_true, Bool.not_false,
      Bool.and_false, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have hx0 : F64.toBits (F64.abs x) = 0 := by
      have := (iszero_iff x).mp hxz; rw [tb_abs]; exact this
    exact ⟨trivial, by rw [hx0]; exact hay_pos, trivial, fun _ => trivial⟩
  · have hxzf : F64.iszero x = false := Bool.eq_false_iff.mpr hxz
    simp only [hxf, hxzf, hyf, hy_nz, Bool.not_false, Bool.and_true, ↓reduceIte]
    have hax_lt : F64.toBits (F64.abs x) < 2 ^ 63 := by rw [tb_abs]; exact Nat.mod_lt _ (by decide)
    have hax_exp : F64.exponentField (F64.abs x) = F64.exponentField x := by
      unfold F64.exponentField; rw [tb_abs]; omega
    have hax_fin : F64.isfinite (F64.abs x) = true := by
      unfold F64.isfinite at *; rw [hax_exp]; exact hxf
    obtain ⟨hrem_lt, hrem_eq⟩ := pExtraRemInternal_spec (F64.abs x) (F64.abs y)
      hax_lt hay_lt hax_fin hay_fin (by rw [hay_exp]; exact hey)
    obtain ⟨hcs_abs, hcs_sgn, hcs_id⟩ := pExtraCopySign_props (pExtraRemInternal (F64.abs x) (F64.abs y)) x
      (Nat.lt_trans hrem_lt hay_lt)
    have hfin : F64.isfinite (pExtraCopySign (pExtraRemInternal (F64.abs x) (F64.abs y)) x) = true := by
      have hmag : F64.toBits (pExtraCopySign (pExtraRemInternal (F64.abs x) (F64.abs y)) x) % 2 ^ 63 < 2047 * 2 ^ 52 := by
        rw [← tb_abs, hcs_abs]
        have hay_bound : F64.toBits (F64.abs y) < 2047 * 2 ^ 52 := by
          rw [tb_abs]; unfold F64.exponentField at hy_exp_lt; omega
        exact Nat.lt_trans hrem_lt hay_bound
      exact floatUpperFiniteOfBits _ hmag
    refine ⟨hfin, by rw [hcs_abs]; exact hrem_lt, hcs_sgn, fun hlt => ?_⟩
    exact hcs_id (by rw [hrem_eq hlt])

/-! ### Part 3: Rational & Float64 bounds for `calendarDays` and `calendarGuess` -/

private theorem rat_natCast_eq_divInt (B : Nat) : (B : Rat) = (B : Int) /. 1 := by
  rw [← Rat.intCast_natCast]
  exact Rat.mk_eq_divInt (num := (B : Int)) (den := 1) (nz := by decide) (c := Nat.coprime_one_right _)

private theorem rat_natCast_nonneg (B : Nat) : (0 : Rat) ≤ (B : Rat) := by
  rw [rat_natCast_eq_divInt]
  exact Rat.divInt_nonneg (Int.natCast_nonneg B) (by decide)

private theorem rat_intCast_eq_divInt (z : Int) : (z : Rat) = z /. 1 :=
  Rat.mk_eq_divInt (num := z) (den := 1) (nz := by decide) (c := Nat.coprime_one_right _)

private theorem rat_unitError64_nonneg : (0 : Rat) ≤ unitError64 :=
  Rat.divInt_nonneg (by decide) (by decide)

private theorem rat_unitError64_le : unitError64 ≤ (1 : Int) /. 1000000000000000 := by
  unfold unitError64
  rw [divInt_le_divInt_of_pos (Int.natCast_pos.mpr (Nat.two_pow_pos 52)) (by decide)]
  decide

private theorem rat_underflowError64_le : underflowError64 ≤ (1 : Int) /. 1000000000000000 := by
  unfold underflowError64
  rw [divInt_le_divInt_of_pos (Int.natCast_pos.mpr (Nat.two_pow_pos 1074)) (by decide), Int.one_mul, Int.one_mul]
  have h1 : (1000000000000000 : Nat) ≤ 2 ^ 52 := by decide
  have h2 : (2 ^ 52 : Nat) ≤ 2 ^ 1074 := Nat.pow_le_pow_right (by decide) (by decide)
  exact Int.ofNat_le.mpr (Nat.le_trans h1 h2)

private theorem rat_inv_pos {a : Rat} (ha : 0 < a) : 0 < a⁻¹ := by
  have hne : a ≠ 0 := by grind
  have h1 : a * a⁻¹ = 1 := Rat.mul_inv_cancel a hne
  apply Classical.byContradiction
  intro hle
  have hnp : a⁻¹ ≤ 0 := by grind
  have hmul : a * a⁻¹ ≤ a * 0 := Rat.mul_le_mul_of_nonneg_left hnp (by grind)
  grind

private theorem rat_abs_inv {a : Rat} (ha : a ≠ 0) : a⁻¹.abs = a.abs⁻¹ := by
  have hpos : 0 < a.abs := by
    have : a.abs ≠ 0 := by
      intro h; apply ha
      have := rat_abs_le_iff.mp (show a.abs ≤ 0 by rw [h]; exact Rat.le_refl)
      grind
    have hnn : 0 ≤ a.abs := by
      have := rat_abs_le_iff.mp (show a.abs ≤ a.abs from Rat.le_refl)
      grind
    grind
  have h1 : (a * a⁻¹).abs = 1 := by rw [Rat.mul_inv_cancel a ha]; decide
  rw [rat_abs_mul] at h1
  have h2 : a.abs⁻¹ * (a.abs * a⁻¹.abs) = a.abs⁻¹ * 1 := congrArg (a.abs⁻¹ * ·) h1
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel a.abs (by grind), Rat.one_mul, Rat.mul_one] at h2
  exact h2

private theorem rat_abs_div {a b : Rat} (hb : b ≠ 0) : (a / b).abs = a.abs / b.abs := by
  rw [Rat.div_def, Rat.div_def, rat_abs_mul, rat_abs_inv hb]

private theorem rat_div_le_of_le_mul {a b c : Rat} (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  rw [Rat.div_def]
  have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (rat_inv_pos hb))
  rw [Rat.mul_assoc, Rat.mul_inv_cancel b (by grind), Rat.mul_one] at h1
  exact h1

private theorem rat_le_div_of_mul_le {a b c : Rat} (hb : 0 < b) (h : c * b ≤ a) : c ≤ a / b := by
  rw [Rat.div_def]
  have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (rat_inv_pos hb))
  rw [Rat.mul_assoc, Rat.mul_inv_cancel b (by grind), Rat.mul_one] at h1
  exact h1

private theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  have h := Rat.mul_le_mul_of_nonneg_right ha (Rat.le_of_lt (rat_inv_pos hb))
  grind

private theorem rat_abs_nonneg (a : Rat) : 0 ≤ a.abs := by
  have := rat_abs_le_iff.mp (show a.abs ≤ a.abs from Rat.le_refl)
  grind

private theorem rat_sub_zero (a : Rat) : a - 0 = a := by grind
private theorem rat_abs_zero_sub (a : Rat) : (0 - a).abs = a.abs := by
  rw [show 0 - a = -a by grind, Rat.abs_neg]
private theorem rat_abs_sub_comm (a b : Rat) : (a - b).abs = (b - a).abs := by
  rw [show a - b = -(b - a) by grind, Rat.abs_neg]
private theorem rat_abs_sub_mul_right (a b s : Rat) : (a * s - b * s).abs = (a - b).abs * s.abs := by
  rw [show a * s - b * s = (a - b) * s by grind, rat_abs_mul]
private theorem rat_pos_of_nonneg_ne {a : Rat} (h1 : 0 ≤ a) (h2 : a ≠ 0) : 0 < a := by grind
private theorem rat_neg_ne_zero {a : Rat} (h : a ≠ 0) : -a ≠ 0 := by grind
private theorem rat_lt_of_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by grind
private theorem rat_mul_ge_of_ge {a b c : Rat} (ha : c ≤ a) (hc : 0 ≤ c) (hb : 1 ≤ b) : c ≤ a * b := by
  have := Rat.mul_le_mul_of_nonneg_left hb (Rat.le_trans hc ha)
  grind
private theorem rat_mul_le_of_le {a b A B C : Rat} (ha : a ≤ A) (hb : b ≤ B) (hA : 0 ≤ A) (hb0 : 0 ≤ b)
    (hC : A * B ≤ C) : a * b ≤ C := by
  have := Rat.mul_le_mul_of_nonneg_right ha hb0
  have := Rat.mul_le_mul_of_nonneg_left hb hA
  grind
private theorem rat_le_of_add_err {a b e1 e2 B : Rat}
    (h1 : (a - b).abs ≤ e1) (h2 : b.abs ≤ e2) (h3 : e1 + e2 ≤ B) : a.abs ≤ B := by
  have htri := rat_abs_triangle a b 0
  rw [rat_sub_zero, rat_sub_zero] at htri
  grind
private theorem rat_sub_abs_le {a b A B C : Rat}
    (ha : a.abs ≤ A) (hb : b.abs ≤ B) (h : A + B ≤ C) : (a - b).abs ≤ C := by
  have htri := rat_abs_triangle a 0 b
  rw [rat_sub_zero, rat_abs_zero_sub] at htri
  grind
private theorem rat_ge_of_rel_err {y cs A : Rat}
    (hrel : (y - cs).abs ≤ ((1 : Int) /. 1000000000000) * cs.abs)
    (hA : A ≤ (1 - (1 : Int) /. 30) * cs.abs) : A ≤ y.abs := by
  have htri := rat_abs_triangle cs y 0
  rw [rat_sub_zero, rat_sub_zero, rat_abs_sub_comm] at htri
  have h1 : ((1 : Int) /. 1000000000000 : Rat) ≤ (1 : Int) /. 30 := by
    rw [divInt_le_divInt_of_pos (by decide) (by decide)]; decide
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 (rat_abs_nonneg cs)
  grind
private theorem rat_ge29_of_rel_err {y cs : Rat}
    (hrel : (y - cs).abs ≤ ((1 : Int) /. 1000000000000) * cs.abs)
    (h30 : (30 : Rat) ≤ cs.abs) : (29 : Rat) ≤ y.abs := by
  have h2 : (1 - (1 : Int) /. 30) * (30 : Rat) = 29 := by
    rw [show (1 : Rat) = (1 : Int) /. 1 by decide, show (30 : Rat) = (30 : Int) /. 1 by decide,
      Rat.divInt_sub_divInt _ _ (by decide) (by decide), Rat.divInt_mul_divInt]; decide
  have h3 : (1 - (1 : Int) /. 30) * (30 : Rat) ≤ (1 - (1 : Int) /. 30) * cs.abs :=
    Rat.mul_le_mul_of_nonneg_left h30 (by
      rw [show (1 : Rat) = (1 : Int) /. 1 by decide, Rat.divInt_sub_divInt _ _ (by decide) (by decide)]
      exact Rat.divInt_nonneg (by decide) (by decide))
  rw [h2] at h3
  exact rat_ge_of_rel_err hrel h3
private theorem rat_le_two_of_rel_err {y cs : Rat}
    (hrel : (y - cs).abs ≤ ((1 : Int) /. 1000000000000) * cs.abs) : cs.abs ≤ 2 * y.abs := by
  have htri := rat_abs_triangle cs y 0
  rw [rat_sub_zero, rat_sub_zero, rat_abs_sub_comm] at htri
  have h1 : ((1 : Int) /. 1000000000000 : Rat) ≤ (1 : Int) /. 2 := by
    rw [divInt_le_divInt_of_pos (by decide) (by decide)]; decide
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 (rat_abs_nonneg cs)
  have hhalf : ((1 : Int) /. 2 : Rat) * 2 = 1 := by
    rw [show (2 : Rat) = (2 : Int) /. 1 by decide, Rat.divInt_mul_divInt]; decide
  have h2A : (2 : Rat) * (((1 : Int) /. 2 : Rat) * cs.abs) = cs.abs := by
    rw [← Rat.mul_assoc, Rat.mul_comm (2 : Rat), hhalf, Rat.one_mul]
  grind
private theorem rat_roundoff_le_1e4 {e a u uf B : Rat}
    (he : e ≤ a * u + uf) (ha : a ≤ B) (hB : 0 ≤ B)
    (hu0 : 0 ≤ u) (hu : u ≤ (1 : Int) /. 1000000000000000)
    (huf : uf ≤ (1 : Int) /. 1000000000000000)
    (hsum : B * ((1 : Int) /. 1000000000000000) + ((1 : Int) /. 1000000000000000) ≤ (1 : Int) /. 10000) :
    e ≤ (1 : Int) /. 10000 := by
  have h1 := Rat.mul_le_mul_of_nonneg_right ha hu0
  have h2 := Rat.mul_le_mul_of_nonneg_left hu hB
  grind
private theorem rat_div_sub_div {x y cs : Rat} (hy : y ≠ 0) (hcs : cs ≠ 0) :
    x / y - x / cs = (x / cs) * ((cs - y) / y) := by
  have h1 : y * (cs * (x / y - x / cs)) = y * (cs * ((x / cs) * ((cs - y) / y))) := by
    simp only [Rat.div_def]
    have ha1 := Rat.mul_inv_cancel y hy
    have ha2 := Rat.mul_inv_cancel cs hcs
    grind
  have hmul_ne : y * cs ≠ 0 := by
    intro hz
    have h2 := congrArg (y⁻¹ * ·) hz
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel y hy, Rat.one_mul, Rat.mul_zero] at h2
    exact hcs h2
  have h1' : (y * cs) * (x / y - x / cs) = (y * cs) * ((x / cs) * ((cs - y) / y)) := by
    rw [Rat.mul_assoc y cs, Rat.mul_assoc y cs]; exact h1
  have h2 := congrArg ((y * cs)⁻¹ * ·) h1'
  rw [← Rat.mul_assoc (y * cs)⁻¹ (y * cs), ← Rat.mul_assoc (y * cs)⁻¹ (y * cs),
    Rat.inv_mul_cancel _ hmul_ne, Rat.one_mul, Rat.one_mul] at h2
  exact h2
private theorem rat_div_neg_neg {a b : Rat} (hb : b ≠ 0) : a / b = (-a) / (-b) := by
  have hnb : -b ≠ 0 := rat_neg_ne_zero hb
  rw [Rat.div_def, Rat.div_def]
  have hinv : (-b)⁻¹ = -b⁻¹ := by
    have h2 := Rat.mul_inv_cancel b hb
    have h3 : (-b) * (-b⁻¹) = 1 := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]; exact h2
    have h4 := congrArg ((-b)⁻¹ * ·) h3
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel (-b) hnb, Rat.one_mul, Rat.mul_one] at h4
    exact h4.symm
  rw [hinv, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
private theorem rat_same_sign_of_rel_err {y cs : Rat}
    (hrel : (y - cs).abs ≤ ((1 : Int) /. 1000000000000) * cs.abs)
    (hcs : (30 : Rat) ≤ cs.abs) : y < 0 ↔ cs < 0 := by
  have hbd := rat_abs_le_iff.mp hrel
  have h1 : ((1 : Int) /. 1000000000000 : Rat) ≤ (1 : Int) /. 2 := by
    rw [divInt_le_divInt_of_pos (by decide) (by decide)]; decide
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 (rat_abs_nonneg cs)
  have hhalf : ((1 : Int) /. 2 : Rat) * 2 = 1 := by
    rw [show (2 : Rat) = (2 : Int) /. 1 by decide, Rat.divInt_mul_divInt]; decide
  have h2A : (2 : Rat) * (((1 : Int) /. 2 : Rat) * cs.abs) = cs.abs := by
    rw [← Rat.mul_assoc, Rat.mul_comm (2 : Rat), hhalf, Rat.one_mul]
  have hsmall : ((1 : Int) /. 1000000000000 : Rat) * cs.abs < cs.abs := by grind
  constructor
  · intro hy
    apply Classical.byContradiction; intro hcs_nn
    have : cs.abs = cs := Rat.abs_of_nonneg (by grind)
    grind
  · intro hcs_neg
    have : cs.abs = -cs := by rw [← Rat.abs_neg]; exact Rat.abs_of_nonneg (by grind)
    grind
private theorem rat_pos_mul_neg_iff {c s : Rat} (hc : (30 : Rat) ≤ c) : c * s < 0 ↔ s < 0 := by
  have hc0 : (0 : Rat) ≤ c := Rat.le_trans (by decide) hc
  have hcne : c ≠ 0 := by intro h; rw [h] at hc; exact absurd hc (by decide)
  constructor
  · intro h
    apply Classical.byContradiction; intro hns
    have hs0 : 0 ≤ s := by grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hs0 hc0
    rw [Rat.mul_zero] at hmul
    exact Rat.not_le.mpr h hmul
  · intro h
    have hmul := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h) hc0
    rw [Rat.mul_zero] at hmul
    have hne : c * s ≠ 0 := by
      intro hz
      have h2 := congrArg (c⁻¹ * ·) hz
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel c hcne, Rat.one_mul, Rat.mul_zero] at h2
      rw [h2] at h; exact absurd h (by decide)
    grind
private theorem rat_rel_mul_bound {y p c s u uf : Rat}
    (hy : (y - p).abs ≤ p.abs * u + uf)
    (hp : (p - c * s).abs ≤ ((1 : Int) /. 10000000000000) * (c * s).abs)
    (hcs : (30 : Rat) ≤ (c * s).abs)
    (hu0 : 0 ≤ u) (hu : u ≤ (1 : Int) /. 1000000000000000)
    (huf : uf ≤ (1 : Int) /. 1000000000000000) :
    (y - c * s).abs ≤ ((1 : Int) /. 1000000000000) * (c * s).abs := by
  have h10 : ((1 : Int) /. 10000000000000 : Rat) ≤ 1 := by
    rw [show (1 : Rat) = (1 : Int) /. 1 by decide, divInt_le_divInt_of_pos (by decide) (by decide)]; decide
  have hp1 := Rat.mul_le_mul_of_nonneg_right h10 (rat_abs_nonneg (c * s))
  have hp_le : p.abs ≤ 2 * (c * s).abs := by
    have htri := rat_abs_triangle p (c * s) 0
    rw [rat_sub_zero, rat_sub_zero] at htri; grind
  have hm1 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hp_le hu0)
    (Rat.mul_le_mul_of_nonneg_left hu (by have := rat_abs_nonneg (c * s); grind : 0 ≤ 2 * (c * s).abs))
  have hm2 : uf ≤ ((1 : Int) /. 1000000000000000) * (c * s).abs := by
    have hb := Rat.mul_le_mul_of_nonneg_left (by grind : (1 : Rat) ≤ (c * s).abs)
      (Rat.divInt_nonneg (by decide) (by decide) : (0 : Rat) ≤ (1 : Int) /. 1000000000000000)
    grind
  have hcoeff : ((1 : Int) /. 10000000000000 : Rat) + 2 * ((1 : Int) /. 1000000000000000) +
      ((1 : Int) /. 1000000000000000) ≤ ((1 : Int) /. 1000000000000) := by
    have h1 : (2 : Rat) * ((1 : Int) /. 1000000000000000) = (2 : Int) /. 1000000000000000 := by
      rw [show (2 : Rat) = (2 : Int) /. 1 by decide, Rat.divInt_mul_divInt, Int.mul_one, Int.one_mul]
    rw [h1, Rat.divInt_add_divInt _ _ (by decide) (by decide), Rat.divInt_add_divInt _ _ (by decide) (by decide),
      divInt_le_divInt_of_pos (by decide) (by decide)]; decide
  have hmul := Rat.mul_le_mul_of_nonneg_right hcoeff (rat_abs_nonneg (c * s))
  have htri := rat_abs_triangle y p (c * s)
  grind

private theorem f64_zero_props (s : Bool) :
    F64.isfinite (F64.zero s) = true ∧
    (F64.toRat (F64.zero s)).1 = 0 ∧
    exactValue64 (F64.zero s) = 0 ∧
    F64.round (F64.zero s) .RoundNearest = F64.zero s ∧
    F64.int .i64 (F64.zero s) = .ok (i 0) := by
  have hfin : F64.isfinite (F64.zero s) = true := by cases s <;> decide
  have hfst : (F64.toRat (F64.zero s)).1 = 0 := by
    cases s <;> (
      unfold F64.toRat
      simp only [show F64.isfinite (F64.zero false) = true by decide,
        show F64.isfinite (F64.zero true) = true by decide,
        show F64.exponentField (F64.zero false) = 0 by decide,
        show F64.exponentField (F64.zero true) = 0 by decide,
        show F64.fraction (F64.zero false) = 0 by decide,
        show F64.fraction (F64.zero true) = 0 by decide,
        show F64.signbit (F64.zero false) = false by decide,
        show F64.signbit (F64.zero true) = true by decide,
        show ¬ ((-1074 : Int) ≥ 0) by decide,
        Bool.not_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
        Nat.add_zero, Int.natCast_zero, Int.neg_zero])
  have hev : exactValue64 (F64.zero s) = 0 := by
    unfold exactValue64; rw [hfst, Rat.zero_divInt]
  have hden : 0 < (F64.toRat (F64.zero s)).2 := toRat_den_pos _ hfin
  have hrnd : F64.round (F64.zero s) .RoundNearest = F64.zero s := by
    have hnn : F64.isnan (F64.zero s) = false := finite_not_nan _ hfin
    have hni : F64.isinf (F64.zero s) = false := finite_not_inf _ hfin
    have hround_eq : F64.round (F64.zero s) .RoundNearest =
        if F64.isnan (F64.zero s) then F64.ofBits (Nat.lor (F64.toBits (F64.zero s)) 0x0008000000000000)
        else if F64.isinf (F64.zero s) then F64.zero s
        else
          let (num, den) := F64.toRat (F64.zero s)
          let q := num.natAbs / den
          let r := num.natAbs % den
          let inc := 2 * r > den || (2 * r == den && q % 2 == 1)
          let mag := q + if inc then 1 else 0
          if mag == 0 then F64.zero (F64.signbit (F64.zero s))
          else F64.ofInt (if F64.signbit (F64.zero s) then -Int.ofNat mag else Int.ofNat mag) := rfl
    rw [hround_eq]
    simp only [hnn, hni, Bool.false_eq_true, ↓reduceIte, hfst, Int.natAbs_zero, Nat.zero_div,
      Nat.zero_mod, Nat.mul_zero, show ¬ (0 > (F64.toRat (F64.zero s)).2) by omega,
      show (0 == (F64.toRat (F64.zero s)).2) = false by exact beq_eq_false_iff_ne.mpr (by omega),
      decide_false, Bool.false_and, Bool.false_or, Nat.add_zero, beq_self_eq_true]
    have hsgn : F64.signbit (F64.zero s) = s := by cases s <;> decide
    rw [hsgn]
  have hint : F64.int .i64 (F64.zero s) = .ok (i 0) := by
    rw [Scalar.ProofTrunc.int_conversion .i64 (F64.zero s)]
    have hmod : (F64.toRat (F64.zero s)).1 % ((F64.toRat (F64.zero s)).2 : Int) = 0 := by
      rw [hfst]; simp
    have hdiv : (F64.toRat (F64.zero s)).1 / ((F64.toRat (F64.zero s)).2 : Int) = 0 := by
      rw [hfst]; simp
    simp only [hfin, hmod, hdiv, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, ↓reduceIte, true_and]
    have hb : -(2 ^ (64 - 1) : Int) ≤ 0 ∧ (0 : Int) ≤ 2 ^ (64 - 1) - 1 := by decide
    simp only [hb]; rfl
  exact ⟨hfin, hfst, hev, hrnd, hint⟩

private theorem f64_ofInt_exact (n : Int) (hn : n.natAbs ≤ 2 ^ 53) :
    F64.isfinite (F64.ofInt n) = true ∧
    F64.signbit (F64.ofInt n) = decide (n < 0) ∧
    (F64.toRat (F64.ofInt n)).1 = n * ((F64.toRat (F64.ofInt n)).2 : Int) ∧
    exactValue64 (F64.ofInt n) = (n : Rat) := by
  by_cases h0 : n = 0
  · subst h0
    have hz : F64.ofInt 0 = F64.zero false := by decide
    obtain ⟨hf, h1, he, _, _⟩ := f64_zero_props false
    rw [hz]
    exact ⟨hf, by decide, by rw [h1, Int.zero_mul], by rw [he]; rfl⟩
  · have hs : (if decide (n < 0) then -(n.natAbs : Int) else (n.natAbs : Int)) = n := by
      split <;> simp_all <;> omega
    have ha : (n.natAbs != 0) = true := by simp only [bne_iff_ne]; omega
    have hh := ofInt_small n.natAbs (decide (n < 0)) hn
    dsimp only at hh
    rw [hs] at hh
    have hden : 0 < (F64.toRat (F64.ofInt n)).2 := toRat_den_pos _ hh.1
    refine ⟨hh.1, by simpa only [ha, Bool.and_true] using hh.2.1, hh.2.2, ?_⟩
    unfold exactValue64
    rw [hh.2.2, rat_intCast_eq_divInt, Rat.divInt_eq_divInt_iff (by omega) (by decide), Int.mul_one]

private theorem f64_neg_props (x : F64) (hx : F64.isfinite x = true) :
    F64.isfinite (F64.neg x) = true ∧
    (F64.toRat (F64.neg x)).1 = -(F64.toRat x).1 ∧
    (F64.toRat (F64.neg x)).2 = (F64.toRat x).2 ∧
    exactValue64 (F64.neg x) = -exactValue64 x := by
  have hxlt := tb_lt x
  have hbits : F64.toBits (F64.neg x) = if F64.signbit x then F64.toBits x - 2 ^ 63 else F64.toBits x + 2 ^ 63 := by
    unfold F64.neg
    cases hs : F64.signbit x
    · simp only [Bool.false_eq_true, ↓reduceIte, tb_ofBits]
      unfold F64.signbit at hs; simp only [decide_eq_false_iff_not] at hs
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [↓reduceIte, tb_ofBits]
      unfold F64.signbit at hs; simp only [decide_eq_true_eq] at hs
      exact Nat.mod_eq_of_lt (by omega)
  have hexp : F64.exponentField (F64.neg x) = F64.exponentField x := by
    unfold F64.exponentField; rw [hbits]
    cases hs : F64.signbit x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold F64.signbit at hs; simp only [decide_eq_false_iff_not] at hs; omega
    · simp only [↓reduceIte]
      unfold F64.signbit at hs; simp only [decide_eq_true_eq] at hs; omega
  have hfrac : F64.fraction (F64.neg x) = F64.fraction x := by
    unfold F64.fraction; rw [hbits]
    cases hs : F64.signbit x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold F64.signbit at hs; simp only [decide_eq_false_iff_not] at hs; omega
    · simp only [↓reduceIte]
      unfold F64.signbit at hs; simp only [decide_eq_true_eq] at hs; omega
  have hsgn : F64.signbit (F64.neg x) = !F64.signbit x := by
    have hbits' := hbits
    cases hs : F64.signbit x
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hbits'
      unfold F64.signbit at hs ⊢
      simp only [decide_eq_false_iff_not] at hs
      rw [hbits', Bool.not_false]
      exact decide_eq_true (by omega)
    · simp only [hs, ↓reduceIte] at hbits'
      unfold F64.signbit at hs ⊢
      simp only [decide_eq_true_eq] at hs
      rw [hbits', Bool.not_true]
      exact decide_eq_false (by omega)
  have hfin : F64.isfinite (F64.neg x) = true := by
    unfold F64.isfinite at hx ⊢; rw [hexp]; exact hx
  have hrat : (F64.toRat (F64.neg x)).1 = -(F64.toRat x).1 ∧ (F64.toRat (F64.neg x)).2 = (F64.toRat x).2 := by
    unfold F64.toRat
    simp only [hfin, hx, hexp, hfrac, hsgn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases he : (F64.exponentField x == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hp : (F64.exponentField x : Int) - 1075 ≥ 0
      · simp only [hp, ↓reduceIte]
        cases F64.signbit x <;>
          simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.neg_mul, Int.neg_neg, and_self]
      · simp only [hp, ↓reduceIte]
        cases F64.signbit x <;>
          simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.neg_neg, and_self]
    · simp only [↓reduceIte, show ¬ ((-1074 : Int) ≥ 0) by decide]
      cases F64.signbit x <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.neg_neg, and_self]
  refine ⟨hfin, hrat.1, hrat.2, ?_⟩
  unfold exactValue64
  rw [hrat.1, hrat.2, Rat.neg_divInt]

private theorem f64_subWithinRoundoff64 (x y : F64) (hx : F64.isfinite x = true) (hy : F64.isfinite y = true)
    (b : Nat) (hb : b ≤ 1022)
    (hm : (exactValue64 x - exactValue64 y).abs ≤ ((2 ^ b : Nat) : Rat)) :
    WithinRoundoff64 (exactValue64 x - exactValue64 y) (F64.sub x y) := by
  obtain ⟨hnyf, _, _, hnyv⟩ := f64_neg_props y hy
  unfold F64.sub
  simp only [finite_not_nan x hx, finite_not_nan y hy, Bool.false_eq_true, ↓reduceIte]
  have hsum : exactValue64 x + exactValue64 (F64.neg y) = exactValue64 x - exactValue64 y := by
    rw [hnyv]; grind
  rw [← hsum] at hm ⊢
  exact addWithinRoundoff64 x (F64.neg y) hx hnyf b hb hm

private theorem f64_sub_self_zero (q : F64) (hq : F64.isfinite q = true) :
    ∃ s : Bool, F64.sub q q = F64.zero s := by
  obtain ⟨hnyf, hny1, hny2, _⟩ := f64_neg_props q hq
  unfold F64.sub
  simp only [finite_not_nan q hq, Bool.false_eq_true, ↓reduceIte]
  rw [floatUpperAddForm q (F64.neg q) hq hnyf, hny1, hny2]
  have hnum0 : (F64.toRat q).1 * ((F64.toRat q).2 : Int) + -(F64.toRat q).1 * ((F64.toRat q).2 : Int) = 0 := by
    rw [Int.neg_mul]; omega
  have hden_pos : 0 < (F64.toRat q).2 * (F64.toRat q).2 := Nat.mul_pos (toRat_den_pos q hq) (toRat_den_pos q hq)
  rw [hnum0]
  unfold F64.roundRat
  simp only [beq_eq_false_iff_ne.mpr (by omega : (F64.toRat q).2 * (F64.toRat q).2 ≠ 0),
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

private theorem calendarDays_spec (step : I) (years : Bool)
    (hstep_nz : step.val ≠ 0) (hstep_bd : step.val.natAbs ≤ 2147483648) :
    let c : Rat := if years then (146097 : Int) /. 400 else (48699 : Int) /. 1600
    let y : F64 := calendarDays step years
    F64.isfinite y = true ∧
    F64.iszero y = false ∧
    1027 ≤ F64.exponentField y ∧
    (exactValue64 y - c * (step.val : Rat)).abs ≤ ((1 : Int) /. 1000000000000) * (c * (step.val : Rat)).abs ∧
    F64.signbit y = decide (step.val < 0) := by
  let cF : F64 := if years then F64.roundRat 146097 400 false else F64.roundRat 48699 1600 false
  let c : Rat := if years then (146097 : Int) /. 400 else (48699 : Int) /. 1600
  have hcF_props : F64.isfinite cF = true ∧
      (exactValue64 cF - c).abs ≤ ((1 : Int) /. 10000000000000) * c ∧
      (exactValue64 cF).abs ≤ (400 : Rat) ∧
      (30 : Rat) ≤ c ∧ c ≤ (400 : Rat) := by
    cases years
    · have hc0 : F64.roundRat 48699 1600 false = F64.ofBits 0x403e6fd70a3d70a4 := by decide
      have hcf : F64.isfinite (F64.ofBits 0x403e6fd70a3d70a4) = true := by decide
      have hcv : exactValue64 (F64.ofBits 0x403e6fd70a3d70a4) = (2141804670442537 : Int) /. 70368744177664 := by decide
      refine ⟨by simp only [cF, Bool.false_eq_true, ↓reduceIte, hc0]; exact hcf, ?_, ?_, ?_, ?_⟩
      · simp only [cF, c, Bool.false_eq_true, ↓reduceIte, hc0, hcv]
        rw [Rat.divInt_sub_divInt _ _ (by decide) (by decide), abs_divInt_of_pos _ _ (by decide),
          Rat.divInt_mul_divInt, divInt_le_divInt_of_pos (by decide) (by decide)]; decide
      · simp only [cF, Bool.false_eq_true, ↓reduceIte, hc0, hcv]
        rw [abs_divInt_of_pos _ _ (by decide),
          show (400 : Rat) = (400 : Int) /. 1 by decide, divInt_le_divInt_of_pos (by decide) (by decide)]; decide
      · simp only [c, Bool.false_eq_true, ↓reduceIte]
        rw [show (30 : Rat) = (30 : Int) /. 1 by decide, divInt_le_divInt_of_pos (by decide) (by decide)]; decide
      · simp only [c, Bool.false_eq_true, ↓reduceIte]
        rw [show (400 : Rat) = (400 : Int) /. 1 by decide, divInt_le_divInt_of_pos (by decide) (by decide)]; decide
    · have hc0 : F64.roundRat 146097 400 false = F64.ofBits 0x4076d3e147ae147b := by decide
      have hcf : F64.isfinite (F64.ofBits 0x4076d3e147ae147b) = true := by decide
      have hcv : exactValue64 (F64.ofBits 0x4076d3e147ae147b) = (6425414011327611 : Int) /. 17592186044416 := by decide
      refine ⟨by simp only [cF, ↓reduceIte, hc0]; exact hcf, ?_, ?_, ?_, ?_⟩
      · simp only [cF, c, ↓reduceIte, hc0, hcv]
        rw [Rat.divInt_sub_divInt _ _ (by decide) (by decide), abs_divInt_of_pos _ _ (by decide),
          Rat.divInt_mul_divInt, divInt_le_divInt_of_pos (by decide) (by decide)]; decide
      · simp only [cF, ↓reduceIte, hc0, hcv]
        rw [abs_divInt_of_pos _ _ (by decide),
          show (400 : Rat) = (400 : Int) /. 1 by decide, divInt_le_divInt_of_pos (by decide) (by decide)]; decide
      · simp only [c, ↓reduceIte]
        rw [show (30 : Rat) = (30 : Int) /. 1 by decide, divInt_le_divInt_of_pos (by decide) (by decide)]; decide
      · simp only [c, ↓reduceIte]
        rw [show (400 : Rat) = (400 : Int) /. 1 by decide, divInt_le_divInt_of_pos (by decide) (by decide)]; decide
  obtain ⟨hst_fin, _, _, hst_val⟩ := f64_ofInt_exact step.val (by omega)
  have hstep_abs_ge1 : (1 : Rat) ≤ ((step.val : Rat)).abs := by
    rw [rat_intCast_eq_divInt, abs_divInt_of_pos _ _ (by decide), show (1 : Rat) = (1 : Int) /. 1 by decide,
      divInt_le_divInt_of_pos (by decide) (by decide)]; omega
  have hstep_abs_le : ((step.val : Rat)).abs ≤ ((2147483648 : Nat) : Rat) := by
    rw [rat_intCast_eq_divInt, abs_divInt_of_pos _ _ (by decide), rat_natCast_eq_divInt 2147483648,
      divInt_le_divInt_of_pos (by decide) (by decide)]; omega
  have hc_nn : (0 : Rat) ≤ c := Rat.le_trans (by decide : (0 : Rat) ≤ 30) hcF_props.2.2.2.1
  have hc_abs : c.abs = c := Rat.abs_of_nonneg hc_nn
  have hcs_abs : (c * (step.val : Rat)).abs = c * ((step.val : Rat)).abs := by rw [rat_abs_mul, hc_abs]
  have hcs_ge30 : (30 : Rat) ≤ (c * (step.val : Rat)).abs := by
    rw [hcs_abs]; exact rat_mul_ge_of_ge hcF_props.2.2.2.1 (by decide) hstep_abs_ge1
  have hprod_le : (exactValue64 cF * exactValue64 (F64.ofInt step.val)).abs ≤ ((2 ^ 40 : Nat) : Rat) := by
    rw [hst_val, rat_abs_mul]
    have h40_le : (400 : Rat) * ((2147483648 : Nat) : Rat) ≤ ((2 ^ 40 : Nat) : Rat) := by
      rw [show (400 : Rat) = (400 : Int) /. 1 by decide, rat_natCast_eq_divInt 2147483648,
        rat_natCast_eq_divInt (2 ^ 40), Rat.divInt_mul_divInt,
        divInt_le_divInt_of_pos (by decide) (by decide)]; decide
    exact rat_mul_le_of_le hcF_props.2.2.1 hstep_abs_le (by decide) (rat_abs_nonneg (step.val : Rat)) h40_le
  have hmw := mulWithinRoundoff64 cF (F64.ofInt step.val) hcF_props.1 hst_fin 40 (by decide) hprod_le
  have hdiff1 : (exactValue64 cF * (step.val : Rat) - c * (step.val : Rat)).abs ≤
      ((1 : Int) /. 10000000000000) * (c * (step.val : Rat)).abs := by
    rw [rat_abs_sub_mul_right, hcs_abs, ← Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_right hcF_props.2.1 (rat_abs_nonneg (step.val : Rat))
  have hmw2 : (exactValue64 (F64.mul cF (F64.ofInt step.val)) - exactValue64 cF * (step.val : Rat)).abs ≤
      (exactValue64 cF * (step.val : Rat)).abs * unitError64 + underflowError64 := by
    simpa only [hst_val] using hmw.2
  have hrel : (exactValue64 (F64.mul cF (F64.ofInt step.val)) - c * (step.val : Rat)).abs ≤
      ((1 : Int) /. 1000000000000) * (c * (step.val : Rat)).abs :=
    rat_rel_mul_bound hmw2 hdiff1 hcs_ge30 rat_unitError64_nonneg rat_unitError64_le rat_underflowError64_le
  have hy_abs_ge29 : (29 : Rat) ≤ (exactValue64 (F64.mul cF (F64.ofInt step.val))).abs :=
    rat_ge29_of_rel_err hrel hcs_ge30
  have hexp_ge : 1027 ≤ F64.exponentField (F64.mul cF (F64.ofInt step.val)) := by
    apply Classical.byContradiction
    intro hlt
    let y := F64.mul cF (F64.ofInt step.val)
    change ¬ (1027 ≤ F64.exponentField y) at hlt
    have hyf : F64.isfinite y = true := hmw.1
    have hfr : F64.fraction y < 2 ^ 52 := Nat.mod_lt _ (by decide)
    have hlt29 : (exactValue64 y).abs < (29 : Rat) := by
      unfold exactValue64 F64.toRat
      simp only [hyf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases he0 : F64.exponentField y = 0
      · simp only [he0, beq_self_eq_true, ↓reduceIte, Nat.add_zero, show ¬ ((-1074 : Int) ≥ 0) by decide]
        have hdp : (0 : Int) < ((2 ^ (-(-1074 : Int)).toNat : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
        rw [abs_divInt_of_pos _ _ hdp]
        have hna : ((if F64.signbit y = true then -(F64.fraction y : Int) else (F64.fraction y : Int)).natAbs : Int) ≤
            (2 ^ 52 : Nat) := by
          split <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> omega
        have hpow : (2 ^ 52 : Nat) ≤ 2 ^ (-(-1074 : Int)).toNat :=
          Nat.pow_le_pow_right (by decide) (by decide)
        have hle1 : ((if F64.signbit y = true then -(F64.fraction y : Int) else (F64.fraction y : Int)).natAbs : Int) /.
            ((2 ^ (-(-1074 : Int)).toNat : Nat) : Int) ≤ (1 : Rat) := by
          rw [show (1 : Rat) = (1 : Int) /. 1 by decide, divInt_le_divInt_of_pos hdp (by decide), Int.mul_one, Int.one_mul]
          exact Int.le_trans hna (Int.ofNat_le.mpr hpow)
        exact rat_lt_of_le_lt hle1 (by decide)
      · have hene : (F64.exponentField y == 0) = false := beq_eq_false_iff_ne.mpr he0
        have hp_neg : ¬ ((F64.exponentField y : Int) - 1075 ≥ 0) := by omega
        simp only [hene, Bool.false_eq_true, ↓reduceIte, hp_neg]
        have hdp : (0 : Int) < ((2 ^ (-((F64.exponentField y : Int) - 1075)).toNat : Nat) : Int) :=
          Int.natCast_pos.mpr (Nat.two_pow_pos _)
        rw [abs_divInt_of_pos _ _ hdp]
        have hna : ((if F64.signbit y = true then -((F64.fraction y + 2 ^ 52 : Nat) : Int)
            else ((F64.fraction y + 2 ^ 52 : Nat) : Int)).natAbs : Int) ≤ (2 ^ 53 : Nat) := by
          split <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> omega
        have hpow : (2 ^ 49 : Nat) ≤ 2 ^ (-((F64.exponentField y : Int) - 1075)).toNat :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hle16 : ((if F64.signbit y = true then -((F64.fraction y + 2 ^ 52 : Nat) : Int)
            else ((F64.fraction y + 2 ^ 52 : Nat) : Int)).natAbs : Int) /.
            ((2 ^ (-((F64.exponentField y : Int) - 1075)).toNat : Nat) : Int) ≤ (16 : Rat) := by
          rw [show (16 : Rat) = (16 : Int) /. 1 by decide, divInt_le_divInt_of_pos hdp (by decide), Int.mul_one]
          have h16 : (16 : Int) * (2 ^ 49 : Nat) = (2 ^ 53 : Nat) := by decide
          have hmul : (16 : Int) * (2 ^ 49 : Nat) ≤ (16 : Int) * ((2 ^ (-((F64.exponentField y : Int) - 1075)).toNat : Nat) : Int) :=
            Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hpow) (by decide)
          omega
        exact rat_lt_of_le_lt hle16 (by decide)
    exact Rat.not_le.mpr hlt29 hy_abs_ge29
  have hnz : F64.iszero (F64.mul cF (F64.ofInt step.val)) = false := by
    rw [iszero_f]; unfold F64.exponentField at hexp_ge; omega
  have hsgn : F64.signbit (F64.mul cF (F64.ofInt step.val)) = decide (step.val < 0) := by
    let y := F64.mul cF (F64.ofInt step.val)
    have hnum_ne : (F64.toRat y).1 ≠ 0 := by
      intro hz
      have h0 : exactValue64 y = 0 := by unfold exactValue64; rw [hz, Rat.zero_divInt]
      have ha0 : (exactValue64 y).abs = 0 := by rw [h0]; decide
      rw [ha0] at hy_abs_ge29; exact absurd hy_abs_ge29 (by decide)
    rw [Reciprocal.rational_sign y hmw.1 hnum_ne]
    have hden_pos : (0 : Int) < ((F64.toRat y).2 : Int) := Int.natCast_pos.mpr (toRat_den_pos y hmw.1)
    have hlt_iff : (F64.toRat y).1 < 0 ↔ exactValue64 y < 0 := by
      unfold exactValue64
      rw [show (0 : Rat) = (0 : Int) /. 1 by decide]
      constructor
      · intro h
        exact Rat.not_le.mp fun h1 => by rw [divInt_le_divInt_of_pos (by decide) hden_pos] at h1; omega
      · intro h
        apply Classical.byContradiction; intro hge
        have h1 : (0 : Int) /. 1 ≤ (F64.toRat y).1 /. ((F64.toRat y).2 : Int) := by
          rw [divInt_le_divInt_of_pos (by decide) hden_pos]; omega
        exact Rat.not_le.mpr h h1
    have hst_iff : (step.val : Rat) < 0 ↔ step.val < 0 := by
      rw [rat_intCast_eq_divInt, show (0 : Rat) = (0 : Int) /. 1 by decide]
      constructor
      · intro h
        apply Classical.byContradiction; intro hge
        have h1 : (0 : Int) /. 1 ≤ step.val /. 1 := by rw [divInt_le_divInt_of_pos (by decide) (by decide)]; omega
        exact Rat.not_le.mpr h h1
      · intro h
        exact Rat.not_le.mp fun h1 => by rw [divInt_le_divInt_of_pos (by decide) (by decide)] at h1; omega
    have hsame_sign : exactValue64 y < 0 ↔ step.val < 0 :=
      (rat_same_sign_of_rel_err hrel hcs_ge30).trans ((rat_pos_mul_neg_iff hcF_props.2.2.2.1).trans hst_iff)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, hlt_iff, hsame_sign]
  exact ⟨hmw.1, hnz, hexp_ge, hrel, hsgn⟩

private theorem f64_round_int_spec (w : F64) (hw : F64.isfinite w = true)
    (hwb : (exactValue64 w).abs ≤ ((2 ^ 35 : Nat) : Rat)) :
    ∃ g : Int, g.natAbs ≤ 2 ^ 35 + 1 ∧
      F64.int .i64 (F64.round w .RoundNearest) = .ok (i g) ∧
      ((g : Rat) - exactValue64 w).abs ≤ (1 : Int) /. 2 := by
  have hwnan := finite_not_nan w hw
  have hwinf := finite_not_inf w hw
  have hden := toRat_den_pos w hw
  have hdi : (0 : Int) < ((F64.toRat w).2 : Int) := by omega
  let num := (F64.toRat w).1
  let den := (F64.toRat w).2
  have hnum_le : num.natAbs ≤ den * 2 ^ 35 := by
    unfold exactValue64 at hwb
    rw [abs_divInt_of_pos _ _ hdi, rat_natCast_eq_divInt (2 ^ 35),
      divInt_le_divInt_of_pos hdi (by decide), Int.mul_one] at hwb
    have h' : ((num.natAbs : Nat) : Int) ≤ ((den * 2 ^ 35 : Nat) : Int) := by
      rw [Int.natCast_mul, Int.mul_comm]; exact hwb
    exact Int.ofNat_le.mp h'
  let q := num.natAbs / den
  let r := num.natAbs % den
  let inc := 2 * r > den || (2 * r == den && q % 2 == 1)
  let mag := q + if inc then 1 else 0
  have hmag_le : mag ≤ 2 ^ 35 + 1 := by
    have hqle : q ≤ 2 ^ 35 := Nat.div_le_of_le_mul (Nat.mul_comm den (2 ^ 35) ▸ hnum_le)
    dsimp only [mag]; split <;> omega
  have hmag_err : 2 * ((mag : Int) * (den : Int) - (num.natAbs : Int)).natAbs ≤ den := by
    have hm : num.natAbs % den < den := Nat.mod_lt num.natAbs hden
    have he : num.natAbs % den + q * den = num.natAbs := by
      have := Nat.mod_add_div num.natAbs den; rw [Nat.mul_comm den] at this; exact this
    have hprod : ((q : Nat) : Int) * (den : Int) = (q * den : Nat) := Int.natCast_mul _ _
    dsimp only [mag, inc]
    split
    · rename_i hcond
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hcond
      simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, hprod]
      rcases Int.natAbs_eq ((q * den : Nat) + (den : Int) - (num.natAbs : Int)) with h | h <;> omega
    · rename_i hcond
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, not_or] at hcond
      simp only [Nat.add_zero, hprod]
      rcases Int.natAbs_eq ((q * den : Nat) - (num.natAbs : Int)) with h | h <;> omega
  let signedMag : Int := if F64.signbit w then -(mag : Int) else (mag : Int)
  have hsm_abs : signedMag.natAbs ≤ 2 ^ 35 + 1 := by
    dsimp only [signedMag]; split <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> omega
  have hsm_err : ((signedMag : Rat) - exactValue64 w).abs ≤ (1 : Int) /. 2 := by
    unfold exactValue64
    rw [rat_intCast_eq_divInt, Rat.divInt_sub_divInt _ _ (by decide) (by omega), Int.one_mul, Int.mul_one,
      abs_divInt_of_pos _ _ hdi, divInt_le_divInt_of_pos hdi (by decide), Int.one_mul]
    have hnum_sign : (signedMag * (den : Int) - num).natAbs =
        ((mag : Int) * (den : Int) - (num.natAbs : Int)).natAbs := by
      have hs := Reciprocal.rational_sign_weak w hw
      by_cases hsb : F64.signbit w = true
      · have hnp : num ≤ 0 := hs.1 hsb
        have hna : (num.natAbs : Int) = -num := by omega
        dsimp only [signedMag]; simp only [hsb, ↓reduceIte]; rw [hna]
        have : -(mag : Int) * (den : Int) - num = -((mag : Int) * (den : Int) - -num) := by
          rw [Int.neg_mul]; omega
        rw [this, Int.natAbs_neg]
      · have hsf : F64.signbit w = false := Bool.eq_false_iff.mpr hsb
        have hnn : 0 ≤ num := hs.2 hsf
        have hna : (num.natAbs : Int) = num := by omega
        dsimp only [signedMag]; simp only [hsf, Bool.false_eq_true, ↓reduceIte]; rw [hna]
    rw [hnum_sign]; omega
  have hround_eq : F64.round w .RoundNearest =
      if mag == 0 then F64.zero (F64.signbit w) else F64.ofInt signedMag := by
    change (if F64.isnan w then _ else if F64.isinf w then w else _) = _
    simp only [hwnan, hwinf, Bool.false_eq_true, ↓reduceIte]; rfl
  refine ⟨signedMag, hsm_abs, ?_, hsm_err⟩
  rw [hround_eq]
  by_cases hm0 : mag = 0
  · simp only [hm0, beq_self_eq_true, ↓reduceIte]
    have hsm0 : signedMag = 0 := by dsimp only [signedMag]; rw [hm0]; split <;> decide
    rw [hsm0]; exact (f64_zero_props (F64.signbit w)).2.2.2.2
  · simp only [beq_eq_false_iff_ne.mpr hm0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hof_fin, _, hof_num, _⟩ := f64_ofInt_exact signedMag (by omega)
    have hof_den := toRat_den_pos _ hof_fin
    rw [Scalar.ProofTrunc.int_conversion .i64 (F64.ofInt signedMag)]
    have hmod : (F64.toRat (F64.ofInt signedMag)).1 % ((F64.toRat (F64.ofInt signedMag)).2 : Int) = 0 := by
      rw [hof_num]; exact Int.mul_emod_left _ _
    have hdiv : (F64.toRat (F64.ofInt signedMag)).1 / ((F64.toRat (F64.ofInt signedMag)).2 : Int) = signedMag := by
      rw [hof_num]; exact Int.mul_ediv_cancel _ (by omega)
    simp only [hof_fin, hmod, hdiv, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, true_and]
    have hrange : -(2 ^ (64 - 1) : Int) ≤ signedMag ∧ signedMag ≤ 2 ^ (64 - 1) - 1 := by omega
    simp only [hrange, and_self, ↓reduceIte]; rfl

private theorem rat_guess_combine {T X R Q1 Q2 W G : Rat}
    (h1 : (X - T).abs ≤ (1 : Int) /. 200)
    (h2 : (Q1 - X).abs ≤ (1 : Int) /. 10000)
    (h3 : (Q2 - R).abs ≤ (1 : Int) /. 10000)
    (h4 : (W - (Q1 - Q2)).abs ≤ (1 : Int) /. 10000)
    (h5 : (G - W).abs ≤ (1 : Int) /. 2)
    (hr0 : 0 ≤ R) (hr1 : R ≤ 1) :
    T - (151 : Int) /. 100 ≤ G ∧ G ≤ T + (51 : Int) /. 100 := by
  have := rat_abs_le_iff.mp h1
  have := rat_abs_le_iff.mp h2
  have := rat_abs_le_iff.mp h3
  have := rat_abs_le_iff.mp h4
  have := rat_abs_le_iff.mp h5
  have hc1 : ((1 : Int) /. 200 : Rat) + ((1 : Int) /. 10000) + ((1 : Int) /. 10000) + ((1 : Int) /. 10000) +
      ((1 : Int) /. 2) ≤ (51 : Int) /. 100 := by
    rw [Rat.divInt_add_divInt _ _ (by decide) (by decide), Rat.divInt_add_divInt _ _ (by decide) (by decide),
      Rat.divInt_add_divInt _ _ (by decide) (by decide), Rat.divInt_add_divInt _ _ (by decide) (by decide),
      divInt_le_divInt_of_pos (by decide) (by decide)]; decide
  have hc2 : (1 : Rat) + ((51 : Int) /. 100) = (151 : Int) /. 100 := by
    rw [show (1 : Rat) = (1 : Int) /. 1 by decide, Rat.divInt_add_divInt _ _ (by decide) (by decide)]; decide
  grind

private theorem rat_guess_gt_neg1 {X R Q1 Q2 W G : Rat}
    (hx : (1 : Rat) ≤ X) (hr : R ≤ 1)
    (h2 : (Q1 - X).abs ≤ (1 : Int) /. 10000)
    (h3 : (Q2 - R).abs ≤ (1 : Int) /. 10000)
    (h4 : (W - (Q1 - Q2)).abs ≤ (1 : Int) /. 10000)
    (h5 : (G - W).abs ≤ (1 : Int) /. 2) :
    (-1 : Rat) < G := by
  have := rat_abs_le_iff.mp h2
  have := rat_abs_le_iff.mp h3
  have := rat_abs_le_iff.mp h4
  have := rat_abs_le_iff.mp h5
  have hc3 : ((1 : Int) /. 10000 : Rat) + ((1 : Int) /. 10000) + ((1 : Int) /. 10000) + ((1 : Int) /. 2) < 1 := by
    have hle : ((1 : Int) /. 10000 : Rat) + ((1 : Int) /. 10000) + ((1 : Int) /. 10000) + ((1 : Int) /. 2) ≤ (9 : Int) /. 10 := by
      rw [Rat.divInt_add_divInt _ _ (by decide) (by decide), Rat.divInt_add_divInt _ _ (by decide) (by decide),
        Rat.divInt_add_divInt _ _ (by decide) (by decide), divInt_le_divInt_of_pos (by decide) (by decide)]; decide
    have h9 : ((9 : Int) /. 10 : Rat) < 1 := by
      have ha : ((9 : Int) /. 10 : Rat) ≤ 1 := by
        rw [show (1 : Rat) = (1 : Int) /. 1 by decide, divInt_le_divInt_of_pos (by decide) (by decide)]; decide
      have hb : ((9 : Int) /. 10 : Rat) ≠ 1 := by decide
      grind
    grind
  grind

private theorem int_in_pair_of_rat_bounds (g j : Int) (q : Rat)
    (hq : (q - (j : Rat)).abs ≤ (25 : Int) /. 100)
    (hlo : q - (151 : Int) /. 100 ≤ (g : Rat))
    (hhi : (g : Rat) ≤ q + (51 : Int) /. 100) :
    g = j - 1 ∨ g = j := by
  have hqa := rat_abs_le_iff.mp hq
  have h1 : ((25 : Int) /. 100 : Rat) + ((151 : Int) /. 100) < (2 : Rat) := by
    have ha : ((25 : Int) /. 100 : Rat) + ((151 : Int) /. 100) = (176 : Int) /. 100 := by
      rw [Rat.divInt_add_divInt _ _ (by decide) (by decide)]; decide
    have hb : ((176 : Int) /. 100 : Rat) ≤ (2 : Rat) := by
      rw [show (2 : Rat) = (2 : Int) /. 1 by decide, divInt_le_divInt_of_pos (by decide) (by decide)]; decide
    have hc : ((176 : Int) /. 100 : Rat) ≠ (2 : Rat) := by decide
    grind
  have h2 : ((25 : Int) /. 100 : Rat) + ((51 : Int) /. 100) < (1 : Rat) := by
    have ha : ((25 : Int) /. 100 : Rat) + ((51 : Int) /. 100) = (76 : Int) /. 100 := by
      rw [Rat.divInt_add_divInt _ _ (by decide) (by decide)]; decide
    have hb : ((76 : Int) /. 100 : Rat) ≤ (1 : Rat) := by
      rw [show (1 : Rat) = (1 : Int) /. 1 by decide, divInt_le_divInt_of_pos (by decide) (by decide)]; decide
    have hc : ((76 : Int) /. 100 : Rat) ≠ (1 : Rat) := by decide
    grind
  have hgt : (j : Rat) - 2 < (g : Rat) := by grind
  have hlt : (g : Rat) < (j : Rat) + 1 := by grind
  have hge : j - 1 ≤ g := by
    apply Classical.byContradiction; intro h
    have hle' : (g : Rat) ≤ ((j - 2 : Int) : Rat) := by
      rw [rat_intCast_eq_divInt, rat_intCast_eq_divInt, divInt_le_divInt_of_pos (by decide) (by decide)]; omega
    have hcast : ((j - 2 : Int) : Rat) = (j : Rat) - 2 := by
      rw [rat_intCast_eq_divInt, rat_intCast_eq_divInt, show (2 : Rat) = (2 : Int) /. 1 by decide,
        Rat.divInt_sub_divInt _ _ (by decide) (by decide)]
      simp only [Int.mul_one]
    grind
  have hle : g ≤ j := by
    apply Classical.byContradiction; intro h
    have hge' : ((j + 1 : Int) : Rat) ≤ (g : Rat) := by
      rw [rat_intCast_eq_divInt, rat_intCast_eq_divInt, divInt_le_divInt_of_pos (by decide) (by decide)]; omega
    have hcast : ((j + 1 : Int) : Rat) = (j : Rat) + 1 := by
      rw [rat_intCast_eq_divInt, rat_intCast_eq_divInt, show (1 : Rat) = (1 : Int) /. 1 by decide,
        Rat.divInt_add_divInt _ _ (by decide) (by decide)]
      simp only [Int.mul_one]
    grind
  omega

private theorem rat_sub_one_le_of_le_add {a b c : Rat} (h1 : a ≤ b + c) (h2 : c ≤ 1) : a - 1 ≤ b := by
  grind

private theorem calendarGuess_spec (a b step : I) (years : Bool)
    (ha : a.val.natAbs ≤ 10000000000) (hb : b.val.natAbs ≤ 10000000000)
    (hstep_nz : step.val ≠ 0) (hstep_bd : step.val.natAbs ≤ 2147483648) :
    let c : Rat := if years then (146097 : Int) /. 400 else (48699 : Int) /. 1600
    ∃ g : I, calendarGuess a b step years = .ok g ∧
      ((b - a).val = 0 → g = i 0) ∧
      (0 < (b - a).val * step.val →
        0 ≤ g.val ∧
        ((b - a).val : Rat) / (c * (step.val : Rat)) - ((151 : Int) /. 100) ≤ (g.val : Rat) ∧
        (g.val : Rat) ≤ ((b - a).val : Rat) / (c * (step.val : Rat)) + ((51 : Int) /. 100) ∧
        (1 ≤ g.val → (if years then 12 * step.val.natAbs else step.val.natAbs) * 29 ≤ (b - a).val.natAbs)) := by
  let c : Rat := if years then (146097 : Int) /. 400 else (48699 : Int) /. 1600
  let x : F64 := F64.ofInt (b - a).val
  let y : F64 := calendarDays step years
  have hba_val : (b - a).val = b.val - a.val := int64_sub_val b a (by omega)
  have hba_abs : (b - a).val.natAbs ≤ 20000000000 := by omega
  obtain ⟨hxf, hxsgn, _, hxv⟩ := f64_ofInt_exact (b - a).val (by omega)
  obtain ⟨hyf, hy0, hyexp, hyrel, hysgn⟩ := calendarDays_spec step years hstep_nz hstep_bd
  have hc_ge30 : (30 : Rat) ≤ c := by
    cases years
    · simp only [c, Bool.false_eq_true, ↓reduceIte]
      rw [show (30 : Rat) = (30 : Int) /. 1 by decide, divInt_le_divInt_of_pos (by decide) (by decide)]; decide
    · simp only [c, ↓reduceIte]
      rw [show (30 : Rat) = (30 : Int) /. 1 by decide, divInt_le_divInt_of_pos (by decide) (by decide)]; decide
  have hc_abs : c.abs = c := Rat.abs_of_nonneg (Rat.le_trans (by decide : (0 : Rat) ≤ 30) hc_ge30)
  have hstep_abs_ge1 : (1 : Rat) ≤ ((step.val : Rat)).abs := by
    rw [rat_intCast_eq_divInt, abs_divInt_of_pos _ _ (by decide), show (1 : Rat) = (1 : Int) /. 1 by decide,
      divInt_le_divInt_of_pos (by decide) (by decide)]; omega
  have hcs_ge30 : (30 : Rat) ≤ (c * (step.val : Rat)).abs := by
    rw [rat_abs_mul, hc_abs]
    exact rat_mul_ge_of_ge hc_ge30 (by decide) hstep_abs_ge1
  have hy_ge29_rat : (29 : Rat) ≤ (exactValue64 y).abs :=
    rat_ge29_of_rel_err hyrel hcs_ge30
  have hcs_abs_pos : (0 : Rat) < (c * (step.val : Rat)).abs :=
    Rat.not_le.mp fun hle => absurd (Rat.le_trans hcs_ge30 hle) (by decide)
  have hy_abs_pos : (0 : Rat) < (exactValue64 y).abs :=
    Rat.not_le.mp fun hle => absurd (Rat.le_trans hy_ge29_rat hle) (by decide)
  have hy_ne0 : exactValue64 y ≠ 0 := by
    intro hz; have ha0 : (exactValue64 y).abs = 0 := by rw [hz]; decide
    rw [ha0] at hy_ge29_rat; exact absurd hy_ge29_rat (by decide)
  have hcs_ne0 : c * (step.val : Rat) ≠ 0 := by
    intro hz; have ha0 : (c * (step.val : Rat)).abs = 0 := by rw [hz]; decide
    rw [ha0] at hcs_ge30; exact absurd hcs_ge30 (by decide)
  have hx_abs_le : (exactValue64 x).abs ≤ ((20000000000 : Nat) : Rat) := by
    rw [hxv, rat_intCast_eq_divInt, abs_divInt_of_pos _ _ (by decide), rat_natCast_eq_divInt 20000000000,
      divInt_le_divInt_of_pos (by decide) (by decide)]; omega
  have hxy_abs_le : (exactValue64 x / exactValue64 y).abs ≤ ((2 ^ 30 : Nat) : Rat) := by
    rw [rat_abs_div hy_ne0]
    apply rat_div_le_of_le_mul hy_abs_pos
    have h1 := Rat.mul_le_mul_of_nonneg_left hy_ge29_rat (rat_natCast_nonneg (2 ^ 30))
    have h20_le : ((20000000000 : Nat) : Rat) ≤ ((2 ^ 30 : Nat) : Rat) * 29 := by
      rw [rat_natCast_eq_divInt 20000000000, rat_natCast_eq_divInt (2 ^ 30),
        show (29 : Rat) = (29 : Int) /. 1 by decide, Rat.divInt_mul_divInt,
        divInt_le_divInt_of_pos (by decide) (by decide)]; decide
    exact Rat.le_trans hx_abs_le (Rat.le_trans h20_le h1)
  obtain ⟨hrf, hrlt, hrsgn, hrid⟩ := f64_rem_spec x y hxf hyf (Nat.le_trans (by decide) hyexp)
  let r := F64.rem x y
  let q1 := F64.div x y
  let q2 := F64.div r y
  let w := F64.sub q1 q2
  have hq1w := Reciprocal.divWithinRoundoff64 x y hxf hyf hy0 30 (by decide) hxy_abs_le
  have hr_le_y : (exactValue64 r).abs ≤ (exactValue64 y).abs := by
    have hord := Reciprocal.magnitude_rat_order r y hrf hyf (Nat.le_of_lt (by simpa only [tb_abs] using hrlt))
    unfold exactValue64
    have hd1 : (0 : Int) < ((F64.toRat r).2 : Int) := Int.natCast_pos.mpr (toRat_den_pos r hrf)
    have hd2 : (0 : Int) < ((F64.toRat y).2 : Int) := Int.natCast_pos.mpr (toRat_den_pos y hyf)
    rw [abs_divInt_of_pos _ _ hd1, abs_divInt_of_pos _ _ hd2, divInt_le_divInt_of_pos hd1 hd2]
    have h' := Int.ofNat_le.mpr hord
    rw [Int.natCast_mul, Int.natCast_mul] at h'; exact h'
  have hry_abs_le : (exactValue64 r / exactValue64 y).abs ≤ ((2 ^ 0 : Nat) : Rat) := by
    rw [rat_abs_div hy_ne0, show ((2 ^ 0 : Nat) : Rat) = 1 by decide]
    exact rat_div_le_of_le_mul hy_abs_pos (by rw [Rat.one_mul]; exact hr_le_y)
  have hq2w := Reciprocal.divWithinRoundoff64 r y hrf hyf hy0 0 (by decide) hry_abs_le
  have hq1_err : (exactValue64 q1 - exactValue64 x / exactValue64 y).abs ≤ (1 : Int) /. 10000 :=
    rat_roundoff_le_1e4 hq1w.2 hxy_abs_le (rat_natCast_nonneg (2 ^ 30)) rat_unitError64_nonneg rat_unitError64_le rat_underflowError64_le
      (by rw [rat_natCast_eq_divInt (2 ^ 30), Rat.divInt_mul_divInt,
            Rat.divInt_add_divInt _ _ (by decide) (by decide), divInt_le_divInt_of_pos (by decide) (by decide)]; decide)
  have hq2_err : (exactValue64 q2 - exactValue64 r / exactValue64 y).abs ≤ (1 : Int) /. 10000 :=
    rat_roundoff_le_1e4 hq2w.2 hry_abs_le (rat_natCast_nonneg (2 ^ 0)) rat_unitError64_nonneg rat_unitError64_le rat_underflowError64_le
      (by rw [rat_natCast_eq_divInt (2 ^ 0), Rat.divInt_mul_divInt,
            Rat.divInt_add_divInt _ _ (by decide) (by decide), divInt_le_divInt_of_pos (by decide) (by decide)]; decide)
  have hq1_le : (exactValue64 q1).abs ≤ ((1073741825 : Nat) : Rat) :=
    rat_le_of_add_err hq1_err hxy_abs_le (by
      rw [rat_natCast_eq_divInt (2 ^ 30), rat_natCast_eq_divInt 1073741825,
        Rat.divInt_add_divInt _ _ (by decide) (by decide), divInt_le_divInt_of_pos (by decide) (by decide)]; decide)
  have hq2_le : (exactValue64 q2).abs ≤ (2 : Rat) :=
    rat_le_of_add_err hq2_err hry_abs_le (by
      rw [rat_natCast_eq_divInt (2 ^ 0), show (2 : Rat) = (2 : Int) /. 1 by decide,
        Rat.divInt_add_divInt _ _ (by decide) (by decide), divInt_le_divInt_of_pos (by decide) (by decide)]; decide)
  have hsub_le : (exactValue64 q1 - exactValue64 q2).abs ≤ ((2 ^ 31 : Nat) : Rat) :=
    rat_sub_abs_le hq1_le hq2_le (by
      rw [rat_natCast_eq_divInt 1073741825, show (2 : Rat) = (2 : Int) /. 1 by decide,
        rat_natCast_eq_divInt (2 ^ 31), Rat.divInt_add_divInt _ _ (by decide) (by decide),
        divInt_le_divInt_of_pos (by decide) (by decide)]; decide)
  have hww := f64_subWithinRoundoff64 q1 q2 hq1w.1 hq2w.1 31 (by decide) hsub_le
  have hw_err : (exactValue64 w - (exactValue64 q1 - exactValue64 q2)).abs ≤ (1 : Int) /. 10000 :=
    rat_roundoff_le_1e4 hww.2 hsub_le (rat_natCast_nonneg (2 ^ 31)) rat_unitError64_nonneg rat_unitError64_le rat_underflowError64_le
      (by rw [rat_natCast_eq_divInt (2 ^ 31), Rat.divInt_mul_divInt,
            Rat.divInt_add_divInt _ _ (by decide) (by decide), divInt_le_divInt_of_pos (by decide) (by decide)]; decide)
  have hw_abs_le : (exactValue64 w).abs ≤ ((2 ^ 35 : Nat) : Rat) :=
    rat_le_of_add_err hw_err hsub_le (by
      rw [rat_natCast_eq_divInt (2 ^ 31), rat_natCast_eq_divInt (2 ^ 35),
        Rat.divInt_add_divInt _ _ (by decide) (by decide), divInt_le_divInt_of_pos (by decide) (by decide)]; decide)
  obtain ⟨gInt, hg_abs, hg_ok, hg_err⟩ := f64_round_int_spec w hww.1 hw_abs_le
  have hguess_eq : calendarGuess a b step years = .ok (i gInt) := by
    unfold calendarGuess F64.divInteger F64.remMode
    exact hg_ok
  have hlt_zero : F64.toBits (F64.abs x) < F64.toBits (F64.abs y) → i gInt = i 0 := by
    intro hlt
    have hr_eq : r = x := hrid hlt
    have hq_eq : q2 = q1 := by dsimp only [q1, q2]; rw [hr_eq]
    obtain ⟨s, hs⟩ := f64_sub_self_zero q1 hq1w.1
    have hw_zero : w = F64.zero s := by dsimp only [w]; rw [hq_eq]; exact hs
    have hok0 : F64.int .i64 (F64.round w .RoundNearest) = .ok (i 0) := by
      rw [hw_zero, (f64_zero_props s).2.2.2.1, (f64_zero_props s).2.2.2.2]
    rw [hok0] at hg_ok
    exact (Except.ok.inj hg_ok).symm
  have hg_val : (i gInt).val = gInt := int64_lit_val gInt (by omega)
  refine ⟨i gInt, hguess_eq, ?_, ?_⟩
  · intro hba0
    apply hlt_zero
    have hx0 : x = F64.zero false := by dsimp only [x]; rw [hba0]; decide
    rw [hx0, show F64.toBits (F64.abs (F64.zero false)) = 0 by decide, tb_abs]
    dsimp only [y]
    unfold F64.exponentField at hyexp; omega
  · intro hpos_prod
    have hba_nz : (b - a).val ≠ 0 := by
      intro h0; rw [h0, Int.zero_mul] at hpos_prod; omega
    have hsame_lt : decide ((b - a).val < 0) = decide (step.val < 0) := by
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      constructor
      · intro h1; apply Classical.byContradiction; intro h2
        have : (b - a).val * step.val ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
      · intro h1; apply Classical.byContradiction; intro h2
        have : (b - a).val * step.val ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
    have hry_nonneg : (0 : Rat) ≤ exactValue64 r / exactValue64 y := by
      have hs_eq : F64.signbit r = F64.signbit y := by rw [hrsgn, hxsgn, hsame_lt, hysgn]
      have hry_w := Reciprocal.rational_sign_weak r hrf
      have hy_s := Reciprocal.rational_sign y hyf (by
        intro h; apply hy_ne0; unfold exactValue64; rw [h, Rat.zero_divInt])
      have hdy : (0 : Int) < ((F64.toRat y).2 : Int) := Int.natCast_pos.mpr (toRat_den_pos y hyf)
      have hdr : (0 : Int) < ((F64.toRat r).2 : Int) := Int.natCast_pos.mpr (toRat_den_pos r hrf)
      cases hs : F64.signbit y
      · have hr0 : 0 ≤ (F64.toRat r).1 := hry_w.2 (by rw [hs_eq, hs])
        have hy0' : 0 < (F64.toRat y).1 := by
          rw [hs] at hy_s; have := decide_eq_false_iff_not.mp hy_s.symm
          have hne : (F64.toRat y).1 ≠ 0 := by intro h; apply hy_ne0; unfold exactValue64; rw [h, Rat.zero_divInt]
          omega
        have hr_nn : (0 : Rat) ≤ exactValue64 r := Rat.divInt_nonneg hr0 (by omega)
        have hy_p : (0 : Rat) < exactValue64 y :=
          rat_pos_of_nonneg_ne (Rat.divInt_nonneg (Int.le_of_lt hy0') (by omega : 0 ≤ ((F64.toRat y).2 : Int))) hy_ne0
        exact rat_div_nonneg hr_nn hy_p
      · have hr0 : (F64.toRat r).1 ≤ 0 := hry_w.1 (by rw [hs_eq, hs])
        have hy0' : (F64.toRat y).1 < 0 := by
          rw [hs] at hy_s; exact decide_eq_true_eq.mp hy_s.symm
        have hr_np : (0 : Rat) ≤ -exactValue64 r := by
          unfold exactValue64; rw [Rat.neg_divInt]; exact Rat.divInt_nonneg (by omega) (by omega)
        have hy_nn : (0 : Rat) ≤ -exactValue64 y := by
          unfold exactValue64; rw [Rat.neg_divInt]; exact Rat.divInt_nonneg (by omega) (by omega)
        have hy_p : (0 : Rat) < -exactValue64 y :=
          rat_pos_of_nonneg_ne hy_nn (rat_neg_ne_zero hy_ne0)
        rw [rat_div_neg_neg hy_ne0]; exact rat_div_nonneg hr_np hy_p
    have hry_le1 : exactValue64 r / exactValue64 y ≤ 1 := by
      have h := (rat_abs_le_iff.mp hry_abs_le).1
      rw [show ((2 ^ 0 : Nat) : Rat) = 1 by decide] at h; exact h
    have hxy_cs_err : (exactValue64 x / exactValue64 y - ((b - a).val : Rat) / (c * (step.val : Rat))).abs ≤
        (1 : Int) /. 200 := by
      have hsplit : exactValue64 x / exactValue64 y - ((b - a).val : Rat) / (c * (step.val : Rat)) =
          (((b - a).val : Rat) / (c * (step.val : Rat))) * ((c * (step.val : Rat) - exactValue64 y) / exactValue64 y) := by
        rw [hxv]; exact rat_div_sub_div hy_ne0 hcs_ne0
      rw [hsplit, rat_abs_mul, rat_abs_div hcs_ne0, rat_abs_div hy_ne0, rat_abs_sub_comm (c * (step.val : Rat))]
      have hterm1 : (((b - a).val : Rat)).abs / (c * (step.val : Rat)).abs ≤ ((1000000000 : Nat) : Rat) := by
        apply rat_div_le_of_le_mul hcs_abs_pos
        have hx' : (((b - a).val : Rat)).abs ≤ ((20000000000 : Nat) : Rat) := by
          rw [← hxv]; exact hx_abs_le
        have h1 := Rat.mul_le_mul_of_nonneg_left hcs_ge30 (rat_natCast_nonneg 1000000000)
        have h2030 : ((20000000000 : Nat) : Rat) ≤ ((1000000000 : Nat) : Rat) * 30 := by
          rw [rat_natCast_eq_divInt 20000000000, rat_natCast_eq_divInt 1000000000,
              show (30 : Rat) = (30 : Int) /. 1 by decide,
              Rat.divInt_mul_divInt, divInt_le_divInt_of_pos (by decide) (by decide)]; decide
        exact Rat.le_trans hx' (Rat.le_trans h2030 h1)
      have hterm2 : (exactValue64 y - c * (step.val : Rat)).abs / (exactValue64 y).abs ≤ (1 : Int) /. 500000000000 := by
        apply rat_div_le_of_le_mul hy_abs_pos
        have h2 : (c * (step.val : Rat)).abs ≤ 2 * (exactValue64 y).abs := rat_le_two_of_rel_err hyrel
        have h3 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.divInt_nonneg (by decide) (by decide) : (0 : Rat) ≤ (1 : Int) /. 1000000000000)
        have heq : ((1 : Int) /. 1000000000000 : Rat) * (2 * (exactValue64 y).abs) =
            ((1 : Int) /. 500000000000 : Rat) * (exactValue64 y).abs := by
          have h12 : ((1 : Int) /. 1000000000000 : Rat) * 2 = (1 : Int) /. 500000000000 := by
            rw [show (2 : Rat) = (2 : Int) /. 1 by decide, Rat.divInt_mul_divInt,
              Rat.divInt_eq_divInt_iff (by decide) (by decide)]; decide
          rw [← Rat.mul_assoc, h12]
        exact Rat.le_trans hyrel (by rw [← heq]; exact h3)
      have hmul := Rat.mul_le_mul_of_nonneg_right hterm1
        (rat_div_nonneg (rat_abs_nonneg (exactValue64 y - c * (step.val : Rat))) hy_abs_pos)
      have hmul2 := Rat.mul_le_mul_of_nonneg_left hterm2 (rat_natCast_nonneg 1000000000)
      have hprod : ((1000000000 : Nat) : Rat) * ((1 : Int) /. 500000000000) ≤ (1 : Int) /. 200 := by
        rw [rat_natCast_eq_divInt 1000000000, Rat.divInt_mul_divInt,
          divInt_le_divInt_of_pos (by decide) (by decide)]; decide
      exact Rat.le_trans hmul (Rat.le_trans hmul2 hprod)
    have hg_bounds : ((b - a).val : Rat) / (c * (step.val : Rat)) - ((151 : Int) /. 100) ≤ (gInt : Rat) ∧
        (gInt : Rat) ≤ ((b - a).val : Rat) / (c * (step.val : Rat)) + ((51 : Int) /. 100) :=
      rat_guess_combine hxy_cs_err hq1_err hq2_err hw_err hg_err hry_nonneg hry_le1
    have hg_nonneg : 0 ≤ gInt := by
      by_cases hlt : F64.toBits (F64.abs x) < F64.toBits (F64.abs y)
      · have h0 := hlt_zero hlt
        have := congrArg Subtype.val h0
        rw [hg_val, int64_lit_val 0 (by omega)] at this; omega
      · have hge_bits : F64.toBits y % 2 ^ 63 ≤ F64.toBits x % 2 ^ 63 := by
          rw [tb_abs, tb_abs] at hlt; omega
        have hord := Reciprocal.magnitude_rat_order y x hyf hxf hge_bits
        have hy_le_x : (exactValue64 y).abs ≤ (exactValue64 x).abs := by
          unfold exactValue64
          have hd1 : (0 : Int) < ((F64.toRat y).2 : Int) := Int.natCast_pos.mpr (toRat_den_pos y hyf)
          have hd2 : (0 : Int) < ((F64.toRat x).2 : Int) := Int.natCast_pos.mpr (toRat_den_pos x hxf)
          rw [abs_divInt_of_pos _ _ hd1, abs_divInt_of_pos _ _ hd2, divInt_le_divInt_of_pos hd1 hd2]
          have h' := Int.ofNat_le.mpr hord
          rw [Int.natCast_mul, Int.natCast_mul] at h'; exact h'
        have hxy_ge1 : (1 : Rat) ≤ exactValue64 x / exactValue64 y := by
          have hs_eq : F64.signbit x = F64.signbit y := by rw [hxsgn, hsame_lt, hysgn]
          have hx_s := Reciprocal.rational_sign x hxf (by
            intro h; have : exactValue64 x = 0 := by unfold exactValue64; rw [h, Rat.zero_divInt]
            rw [hxv] at this
            have : ((b - a).val : Int) /. 1 = (0 : Int) /. 1 := by rw [← rat_intCast_eq_divInt, this]; rfl
            rw [Rat.divInt_eq_divInt_iff (by decide) (by decide)] at this; omega)
          have hy_s := Reciprocal.rational_sign y hyf (by
            intro h; apply hy_ne0; unfold exactValue64; rw [h, Rat.zero_divInt])
          have hxy_nn : (0 : Rat) ≤ exactValue64 x / exactValue64 y := by
            cases hs : F64.signbit y
            · have hx_p : (0 : Rat) ≤ exactValue64 x := by
                rw [hs_eq, hs] at hx_s; have := decide_eq_false_iff_not.mp hx_s.symm
                exact Rat.divInt_nonneg (by omega) (by omega)
              have hy_p : (0 : Rat) < exactValue64 y := by
                rw [hs] at hy_s; have := decide_eq_false_iff_not.mp hy_s.symm
                exact rat_pos_of_nonneg_ne (Rat.divInt_nonneg (by omega : 0 ≤ (F64.toRat y).1) (by omega : 0 ≤ ((F64.toRat y).2 : Int))) hy_ne0
              exact rat_div_nonneg hx_p hy_p
            · have hx_p : (0 : Rat) ≤ -exactValue64 x := by
                rw [hs_eq, hs] at hx_s; have := decide_eq_true_eq.mp hx_s.symm
                unfold exactValue64; rw [Rat.neg_divInt]; exact Rat.divInt_nonneg (by omega) (by omega)
              have hy_nn : (0 : Rat) ≤ -exactValue64 y := by
                rw [hs] at hy_s; have := decide_eq_true_eq.mp hy_s.symm
                unfold exactValue64; rw [Rat.neg_divInt]; exact Rat.divInt_nonneg (by omega) (by omega)
              have hy_p : (0 : Rat) < -exactValue64 y :=
                rat_pos_of_nonneg_ne hy_nn (rat_neg_ne_zero hy_ne0)
              rw [rat_div_neg_neg hy_ne0]; exact rat_div_nonneg hx_p hy_p
          have hge1_abs : (1 : Rat) ≤ (exactValue64 x / exactValue64 y).abs := by
            rw [rat_abs_div hy_ne0]
            exact rat_le_div_of_mul_le hy_abs_pos (by rw [Rat.one_mul]; exact hy_le_x)
          rw [Rat.abs_of_nonneg hxy_nn] at hge1_abs; exact hge1_abs
        have hgt_neg1 : (-1 : Rat) < (gInt : Rat) :=
          rat_guess_gt_neg1 hxy_ge1 hry_le1 hq1_err hq2_err hw_err hg_err
        apply Classical.byContradiction; intro hneg
        have hle_m1 : (gInt : Rat) ≤ (-1 : Rat) := by
          rw [rat_intCast_eq_divInt, show (-1 : Rat) = (-1 : Int) /. 1 by decide,
            divInt_le_divInt_of_pos (by decide) (by decide)]; omega
        exact Rat.not_le.mpr hgt_neg1 hle_m1
    have hge1_step : 1 ≤ gInt → (if years then 12 * step.val.natAbs else step.val.natAbs) * 29 ≤ (b - a).val.natAbs := by
      intro hge1
      have hge_bits : F64.toBits y % 2 ^ 63 ≤ F64.toBits x % 2 ^ 63 := by
        apply Classical.byContradiction; intro hlt
        have h0 := hlt_zero (by rw [tb_abs, tb_abs]; omega)
        have := congrArg Subtype.val h0
        rw [hg_val, int64_lit_val 0 (by omega)] at this; omega
      have hord := Reciprocal.magnitude_rat_order y x hyf hxf hge_bits
      have hy_le_x : (exactValue64 y).abs ≤ (exactValue64 x).abs := by
        unfold exactValue64
        have hd1 : (0 : Int) < ((F64.toRat y).2 : Int) := Int.natCast_pos.mpr (toRat_den_pos y hyf)
        have hd2 : (0 : Int) < ((F64.toRat x).2 : Int) := Int.natCast_pos.mpr (toRat_den_pos x hxf)
        rw [abs_divInt_of_pos _ _ hd1, abs_divInt_of_pos _ _ hd2, divInt_le_divInt_of_pos hd1 hd2]
        have h' := Int.ofNat_le.mpr hord
        rw [Int.natCast_mul, Int.natCast_mul] at h'; exact h'
      have h29_le_y : (((if years then 12 * step.val.natAbs else step.val.natAbs) * 29 : Nat) : Rat) ≤ (exactValue64 y).abs := by
        apply rat_ge_of_rel_err hyrel
        rw [rat_abs_mul, hc_abs]
        have hst_nat : ((step.val : Rat)).abs = (step.val.natAbs : Rat) := by
          rw [rat_intCast_eq_divInt, abs_divInt_of_pos _ _ (by decide), rat_natCast_eq_divInt]
        rw [hst_nat, ← Rat.mul_assoc]
        cases years
        · simp only [c, Bool.false_eq_true, ↓reduceIte]
          have hc29 : (29 : Rat) ≤ (1 - (1 : Int) /. 30) * ((48699 : Int) /. 1600) := by
            rw [show (1 : Rat) = (1 : Int) /. 1 by decide, show (29 : Rat) = (29 : Int) /. 1 by decide,
              Rat.divInt_sub_divInt _ _ (by decide) (by decide), Rat.divInt_mul_divInt,
              divInt_le_divInt_of_pos (by decide) (by decide)]; decide
          have hmul := Rat.mul_le_mul_of_nonneg_right hc29 (by
            rw [rat_natCast_eq_divInt]; exact Rat.divInt_nonneg (by omega) (by decide) : (0 : Rat) ≤ (step.val.natAbs : Rat))
          have hcast : ((step.val.natAbs * 29 : Nat) : Rat) = (29 : Rat) * (step.val.natAbs : Rat) := by
            rw [rat_natCast_eq_divInt, rat_natCast_eq_divInt, show (29 : Rat) = (29 : Int) /. 1 by decide,
              Rat.divInt_mul_divInt, Int.one_mul]
            congr 1; omega
          rw [hcast]; exact hmul
        · simp only [c, ↓reduceIte]
          have hc29 : (348 : Rat) ≤ (1 - (1 : Int) /. 30) * ((146097 : Int) /. 400) := by
            rw [show (1 : Rat) = (1 : Int) /. 1 by decide, show (348 : Rat) = (348 : Int) /. 1 by decide,
              Rat.divInt_sub_divInt _ _ (by decide) (by decide), Rat.divInt_mul_divInt,
              divInt_le_divInt_of_pos (by decide) (by decide)]; decide
          have hmul := Rat.mul_le_mul_of_nonneg_right hc29 (by
            rw [rat_natCast_eq_divInt]; exact Rat.divInt_nonneg (by omega) (by decide) : (0 : Rat) ≤ (step.val.natAbs : Rat))
          have hcast : ((12 * step.val.natAbs * 29 : Nat) : Rat) = (348 : Rat) * (step.val.natAbs : Rat) := by
            rw [rat_natCast_eq_divInt, rat_natCast_eq_divInt, show (348 : Rat) = (348 : Int) /. 1 by decide,
              Rat.divInt_mul_divInt, Int.one_mul]
            congr 1; omega
          rw [hcast]; exact hmul
      have hle_nat : (((if years then 12 * step.val.natAbs else step.val.natAbs) * 29 : Nat) : Rat) ≤
          ((b - a).val.natAbs : Rat) := by
        have hxa : (exactValue64 x).abs = ((b - a).val.natAbs : Rat) := by
          rw [hxv, rat_intCast_eq_divInt, abs_divInt_of_pos _ _ (by decide), rat_natCast_eq_divInt]
        rw [← hxa]; exact Rat.le_trans h29_le_y hy_le_x
      rw [rat_natCast_eq_divInt, rat_natCast_eq_divInt, divInt_le_divInt_of_pos (by decide) (by decide)] at hle_nat
      omega
    rw [hg_val]
    exact ⟨hg_nonneg, hg_bounds.1, hg_bounds.2, hge1_step⟩

/-! ### Part 4: `lenLoop`, `calendarLen`, `calendarRange`, and reasonable-tier proofs -/

private theorem qabs_val (x : I) (hx : -9223372036854775807 ≤ x.val) :
    (qabs x).val = (x.val.natAbs : Int) := by
  unfold qabs
  by_cases h : x.val < 0
  · simp only [h, ↓reduceIte]
    have hneg : (-x).val = -x.val := by
      change wrapInt .i64 (-x.val) = -x.val
      have := int64_bounds x
      exact int64_lit_val (-x.val) (by omega)
    rw [hneg]; omega
  · simp only [h, ↓reduceIte]; omega

private theorem i64_mul_val (a b : I)
    (h : -9223372036854775808 ≤ a.val * b.val ∧ a.val * b.val ≤ 9223372036854775807) :
    (a * b).val = a.val * b.val := by
  change wrapInt .i64 (a.val * b.val) = a.val * b.val
  exact int64_lit_val _ h

private theorem lenLoop_upper_bound (years : Bool) (lo hi st : I) (fuel : Nat) (v prev n m : I)
    (hlo : lo.val.natAbs ≤ 2147483648) (hhi : hi.val.natAbs ≤ 2147483648)
    (hst : 1 ≤ st.val ∧ st.val ≤ 2147483648)
    (hv_safe : SafeDay v) (hn : 0 ≤ n.val ∧ n.val ≤ 150000000)
    (hmonth : 12 * (yearmonthday v).y.val + ((yearmonthday v).m.val - 1) =
        12 * (yearmonthday lo).y.val + ((yearmonthday lo).m.val - 1) +
          (if years then 12 * st.val else st.val) * n.val)
    (hexit : ¬ (v ≤ hi ∧ prev ≤ v) →
        0 < n.val ∧ (if years then 12 * st.val else st.val) * (n.val - 1) ≤ 142000000)
    (hloop : lenLoop years hi st fuel v prev n = some (.ok m)) :
    0 ≤ m.val ∧ (if years then 12 * st.val else st.val) * m.val ≤ 142000000 := by
  let Δ : Int := if years then 12 * st.val else st.val
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; split <;> omega
  have hΔ_hi : Δ ≤ 12 * 2147483648 := by dsimp only [Δ]; split <;> omega
  have hlo_safe : SafeDay lo := by unfold SafeDay; omega
  have hslo := safeDay_spec lo hlo_safe
  dsimp only at hslo
  induction fuel generalizing v prev n with
  | zero => simp [lenLoop] at hloop
  | succ fuel ih =>
    unfold lenLoop at hloop
    by_cases hcond : v ≤ hi ∧ prev ≤ v
    · simp only [hcond] at hloop
      have hsv := safeDay_spec v hv_safe
      dsimp only at hsv
      have hdv_b := specMonthDays_bounds (yearmonthday v).y.val (yearmonthday v).m.val
      have hdlo_b := specMonthDays_bounds (yearmonthday lo).y.val (yearmonthday lo).m.val
      have hdr_v := gregorian_linear_drift (yearmonthday v).y.val (yearmonthday v).m.val (yearmonthday v).d.val
        ⟨hsv.1.1, hsv.1.2.1⟩
      have hdr_lo := gregorian_linear_drift (yearmonthday lo).y.val (yearmonthday lo).m.val (yearmonthday lo).d.val
        ⟨hslo.1.1, hslo.1.2.1⟩
      have hvn_le : Δ * n.val ≤ 142000000 := by
        have hvle : v.val ≤ hi.val := hcond.1
        have := hsv.1.2.2; have := hslo.1.2.2
        rw [← hsv.2.2.2] at hdr_v
        rw [← hslo.2.2.2] at hdr_lo
        dsimp only [Δ] at hmonth ⊢
        omega
      have hstep_add := calendarAdd_safe_spec years v st hv_safe (by omega)
      dsimp only at hstep_add
      obtain ⟨hadd_eq, hymd_next, hval_next, hdr1, hdr2⟩ := hstep_add
      rw [hadd_eq] at hloop
      let next := i (marchDays (shiftedYear ((12 * (yearmonthday v).y.val + ((yearmonthday v).m.val - 1) + Δ) / 12)
          ((12 * (yearmonthday v).y.val + ((yearmonthday v).m.val - 1) + Δ) % 12 + 1))
        (monthOffset ((12 * (yearmonthday v).y.val + ((yearmonthday v).m.val - 1) + Δ) % 12 + 1) +
          min (yearmonthday v).d.val (specMonthDays ((12 * (yearmonthday v).y.val + ((yearmonthday v).m.val - 1) + Δ) / 12)
            ((12 * (yearmonthday v).y.val + ((yearmonthday v).m.val - 1) + Δ) % 12 + 1))) - 306)
      have hnext_safe : SafeDay next := by
        unfold SafeDay
        have hv_lo : -2147483648 - 31 ≤ v.val := by
          have := hsv.1.2.2; have := hslo.1.2.2
          rw [← hsv.2.2.2] at hdr_v; rw [← hslo.2.2.2] at hdr_lo
          have hnn : 0 ≤ Δ * n.val := Int.mul_nonneg (by omega) hn.1
          dsimp only [Δ] at hmonth hnn; omega
        have hv_hi : v.val ≤ 2147483648 := by have : v.val ≤ hi.val := hcond.1; omega
        change -2000000000000 ≤ next.val ∧ next.val ≤ 2000000000000
        dsimp only [next, Δ] at hval_next hdr1 hdr2 hΔ_hi ⊢
        omega
      have hn1_val : (n + i 1).val = n.val + 1 := by
        rw [int64_add_val n (i 1) (by rw [int64_lit_val 1 (by omega)]; omega), int64_lit_val 1 (by omega)]
      have hn1_le : n.val + 1 ≤ 150000000 := by
        have : n.val ≤ Δ * n.val := by
          have := Int.mul_le_mul_of_nonneg_right hΔ_pos hn.1; omega
        omega
      have hnext_month : 12 * (yearmonthday next).y.val + ((yearmonthday next).m.val - 1) =
          12 * (yearmonthday lo).y.val + ((yearmonthday lo).m.val - 1) + Δ * (n + i 1).val := by
        rw [hymd_next, hn1_val]
        have hy_v := int64_lit_val ((12 * (yearmonthday v).y.val + ((yearmonthday v).m.val - 1) + Δ) / 12) (by
          have := hsv.2.1; have := hsv.2.2.1; have := hsv.1.1; have := hsv.1.2.1; omega)
        have hm_v := int64_lit_val ((12 * (yearmonthday v).y.val + ((yearmonthday v).m.val - 1) + Δ) % 12 + 1) (by omega)
        dsimp only; rw [hy_v, hm_v, Int.mul_add, Int.mul_one]
        dsimp only [Δ] at hmonth ⊢; omega
      exact ih next v (n + i 1) hnext_safe ⟨by omega, by omega⟩ hnext_month
        (fun _ => ⟨by omega, by rw [hn1_val]; simp only [Int.add_sub_cancel]; exact hvn_le⟩) hloop
    · simp only [hcond, ↓reduceIte, Option.some.injEq, Except.ok.injEq] at hloop
      obtain ⟨hn_pos, hbd⟩ := hexit hcond
      rw [← hloop]
      have hm_val : (n - i 1).val = n.val - 1 := by
        rw [int64_sub_val n (i 1) (by rw [int64_lit_val 1 (by omega)]; omega), int64_lit_val 1 (by omega)]
      rw [hm_val]
      exact ⟨by omega, hbd⟩

private theorem calendarLen_guess_close (a step x : I) (years : Bool) (j : Nat)
    (hstep_nz : step.val ≠ 0)
    (hxa_val : (x - a).val = x.val - a.val)
    (hstepj_val : (step * i j).val = step.val * (j : Int))
    (hx_dr1 : -11827 ≤ 1600 * (x.val - a.val) - 48699 * (if years = true then 12 * (step * i j).val else (step * i j).val))
    (hx_dr2 : 1600 * (x.val - a.val) - 48699 * (if years = true then 12 * (step * i j).val else (step * i j).val) ≤ 7027) :
    (((x - a).val : Rat) / ((if years then (146097 : Int) /. 400 else (48699 : Int) /. 1600) * (step.val : Rat)) - ((j : Int) : Rat)).abs ≤
      (25 : Int) /. 100 := by
  let c : Rat := if years then (146097 : Int) /. 400 else (48699 : Int) /. 1600
  have hden_ne : ((if years then 12 * step.val else step.val) : Int) ≠ 0 := by
    cases years <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hden_rat_ne : ((48699 : Int) * (if years then 12 * step.val else step.val) : Int) ≠ 0 :=
    Int.mul_ne_zero (by decide) hden_ne
  have hcs_eq : c * (step.val : Rat) = (48699 * (if years then 12 * step.val else step.val)) /. 1600 := by
    cases years
    · simp only [c, Bool.false_eq_true, ↓reduceIte]
      rw [rat_intCast_eq_divInt, Rat.divInt_mul_divInt, Int.mul_one]
    · simp only [c, ↓reduceIte]
      rw [rat_intCast_eq_divInt, Rat.divInt_mul_divInt, Int.mul_one,
        Rat.divInt_eq_divInt_iff (by decide) (by decide)]
      omega
  have hfrac : ((x - a).val : Rat) / (c * (step.val : Rat)) - ((j : Int) : Rat) =
      (1600 * (x.val - a.val) - 48699 * (if years = true then 12 * (step * i j).val else (step * i j).val)) /.
        (48699 * (if years then 12 * step.val else step.val)) := by
    rw [hcs_eq, rat_intCast_eq_divInt, rat_intCast_eq_divInt, hxa_val]
    have hdiv : ((x.val - a.val) /. 1) / ((48699 * (if years then 12 * step.val else step.val)) /. 1600) =
        (1600 * (x.val - a.val)) /. (48699 * (if years then 12 * step.val else step.val)) := by
      rw [Rat.div_def, Rat.inv_divInt, Rat.divInt_mul_divInt, Int.mul_comm _ 1600, Int.one_mul]
    rw [hdiv, Rat.divInt_sub_divInt _ _ hden_rat_ne (by decide), Int.mul_one, Int.mul_one]
    have hnum_eq : (j : Int) * (48699 * (if years = true then 12 * step.val else step.val)) =
        48699 * (if years = true then 12 * (step * i j).val else (step * i j).val) := by
      rw [hstepj_val]
      cases years
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← Int.mul_assoc, Int.mul_comm (j : Int) 48699, Int.mul_assoc, Int.mul_comm (j : Int) step.val]
      · simp only [↓reduceIte]
        rw [← Int.mul_assoc, Int.mul_comm (j : Int) 48699, Int.mul_assoc,
          ← Int.mul_assoc (j : Int) 12, Int.mul_comm (j : Int) 12, Int.mul_assoc, Int.mul_comm (j : Int) step.val]
    rw [hnum_eq]
  rw [hfrac]
  have habs_den : (48699 * (if years then 12 * step.val else step.val)).natAbs ≥ 48699 := by
    rw [Int.natAbs_mul, show (48699 : Int).natAbs = 48699 by decide]
    cases years <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have : 1 ≤ step.val.natAbs := by omega
      have := Nat.mul_le_mul_left 48699 this; omega
    · rw [Int.natAbs_mul, show (12 : Int).natAbs = 12 by decide]
      have : 1 ≤ step.val.natAbs := by omega
      have := Nat.mul_le_mul_left 48699 (show 1 ≤ 12 * step.val.natAbs by omega); omega
  have hnum_abs : (1600 * (x.val - a.val) - 48699 * (if years = true then 12 * (step * i j).val else (step * i j).val)).natAbs ≤ 11827 := by
    omega
  have habs_divInt : ∀ (p q : Int), q ≠ 0 → (p /. q).abs = (p.natAbs : Int) /. (q.natAbs : Int) := by
    intro p q hq
    by_cases hp : 0 < q
    · rw [abs_divInt_of_pos p q hp, Int.natAbs_of_nonneg (Int.le_of_lt hp)]
    · have hneg : 0 < -q := by omega
      rw [show p /. q = (-p) /. (-q) by rw [Rat.divInt_eq_divInt_iff hq (by omega), Int.mul_neg, Int.neg_mul],
        abs_divInt_of_pos (-p) (-q) hneg, Int.natAbs_neg,
        show (-q) = (q.natAbs : Int) by omega]
  rw [habs_divInt _ _ hden_rat_ne, divInt_le_divInt_of_pos (by omega) (by decide)]
  omega

private theorem i64_add1_add1_sub1 (g : I) (j : Nat) (hj : j ≤ 142000000) (hg : g.val = (j : Int) - 1) :
    g + i 1 + i 1 - i 1 = i j := by
  have hb1 : -9223372036854775808 ≤ (j : Int) - 1 + 1 ∧ (j : Int) - 1 + 1 ≤ 9223372036854775807 := by omega
  have hb2 : -9223372036854775808 ≤ (j : Int) + 1 ∧ (j : Int) + 1 ≤ 9223372036854775807 := by omega
  have hb3 : -9223372036854775808 ≤ (j : Int) + 1 - 1 ∧ (j : Int) + 1 - 1 ≤ 9223372036854775807 := by omega
  have hb4 : -9223372036854775808 ≤ (j : Int) ∧ (j : Int) ≤ 9223372036854775807 := by omega
  have hsub1 : (j : Int) - 1 + 1 = (j : Int) := by omega
  have hadd1 : (j : Int) + 1 - 1 = (j : Int) := by omega
  have h1 : (i 1).val = 1 := int64_lit_val 1 (by decide)
  have hg1 : (g + i 1).val = (j : Int) := by
    rw [int64_add_val g (i 1) (by rw [hg, h1]; exact hb1), hg, h1, hsub1]
  have hg2 : (g + i 1 + i 1).val = (j : Int) + 1 := by
    rw [int64_add_val (g + i 1) (i 1) (by rw [hg1, h1]; exact hb2), hg1, h1]
  apply Subtype.ext
  rw [int64_sub_val (g + i 1 + i 1) (i 1) (by rw [hg2, h1]; exact hb3), hg2, h1, int64_lit_val (j : Int) hb4, hadd1]

private theorem i64_add1_sub1 (g : I) (j : Nat) (hj : j ≤ 142000000) (hg : g.val = (j : Int)) :
    g + i 1 - i 1 = i j := by
  have hb2 : -9223372036854775808 ≤ (j : Int) + 1 ∧ (j : Int) + 1 ≤ 9223372036854775807 := by omega
  have hb3 : -9223372036854775808 ≤ (j : Int) + 1 - 1 ∧ (j : Int) + 1 - 1 ≤ 9223372036854775807 := by omega
  have hb4 : -9223372036854775808 ≤ (j : Int) ∧ (j : Int) ≤ 9223372036854775807 := by omega
  have hadd1 : (j : Int) + 1 - 1 = (j : Int) := by omega
  have h1 : (i 1).val = 1 := int64_lit_val 1 (by decide)
  have hg1 : (g + i 1).val = (j : Int) + 1 := by
    rw [int64_add_val g (i 1) (by rw [hg, h1]; exact hb2), hg, h1]
  apply Subtype.ext
  rw [int64_sub_val (g + i 1) (i 1) (by rw [hg1, h1]; exact hb3), hg1, h1, int64_lit_val (j : Int) hb4, hadd1]

private theorem nat_pos_of_ne_zero {n : Nat} (h : n ≠ 0) : 1 ≤ n := by omega
private theorem int_pos_of_nat_pos {j : Nat} (h : 1 ≤ j) : 0 < (j : Int) := by omega
private theorem int_natAbs_of_pos {z : Int} (h : z > 0) : (z.natAbs : Int) = z := by omega
private theorem int_natAbs_of_nonpos {z : Int} (h : ¬ z > 0) : (z.natAbs : Int) = -z := by omega
private theorem int_min_le_left (a b : Int) : min a b ≤ a := by omega
private theorem int_le_of_eq_sub1_or_eq {g j : Int} (h : g = j - 1 ∨ g = j) : g ≤ j := by omega
private theorem int_sub_pos_of_lt {a b : Int} (h : a < b) : 0 < b - a := by omega
private theorem int_sub_neg_of_lt {a b : Int} (h : b < a) : b - a < 0 := by omega
private theorem mul_pos_of_neg_neg {u v : Int} (hu : u < 0) (hv : ¬ v > 0) (hv0 : v ≠ 0) : 0 < u * v := by
  have h := Int.mul_pos (show 0 < -u by omega) (show 0 < -v by omega)
  rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h
  exact h

private theorem calendarLen_step_j (years : Bool) (lo hi st g v0 res : I) (fuel j : Nat)
    (hhi_bd : -10000000000 ≤ hi.val ∧ hi.val ≤ 10000000000)
    (hhi_safe : SafeDay hi) (hv0_safe : SafeDay v0)
    (hst_bd : 1 ≤ st.val ∧ st.val ≤ 2147483648)
    (hj_pos : 1 ≤ j) (hj_le : j ≤ 142000000)
    (hΔj_bd : (if years then 12 * st.val else st.val) * (j : Int) ≤ 142000000)
    (hg_cases : g.val = (j : Int) - 1 ∨ g.val = (j : Int))
    (hhi_month : 12 * (yearmonthday hi).y.val + ((yearmonthday hi).m.val - 1) =
      12 * (yearmonthday lo).y.val + ((yearmonthday lo).m.val - 1) +
        (if years then 12 * st.val else st.val) * (j : Int))
    (hday_clamp : min (yearmonthday lo).d.val (specMonthDays (yearmonthday hi).y.val (yearmonthday hi).m.val) ≤
      (yearmonthday hi).d.val)
    (hv0_m : 12 * (yearmonthday v0).y.val + ((yearmonthday v0).m.val - 1) =
      12 * (yearmonthday lo).y.val + ((yearmonthday lo).m.val - 1) +
        (if years then 12 * st.val else st.val) * g.val)
    (hv0_d_le : (yearmonthday v0).d.val ≤ (yearmonthday lo).d.val)
    (hv0_lo : -20000000000 ≤ v0.val)
    (hlen : lenLoop years hi st fuel v0 v0 g = some (.ok res)) :
    res = i j := by
  let Δ : Int := if years then 12 * st.val else st.val
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; split <;> omega
  have hΔ_le : Δ ≤ 142000000 := by
    have h1 : Δ * 1 ≤ Δ * (j : Int) :=
      Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ (j : Int) by omega) (by omega : 0 ≤ Δ)
    rw [Int.mul_one] at h1
    change Δ * (j : Int) ≤ 142000000 at hΔj_bd
    omega
  have hshi := safeDay_spec hi hhi_safe; dsimp only at hshi
  have hsv0 := safeDay_spec v0 hv0_safe; dsimp only at hsv0
  rcases hg_cases with hgm1 | hgj
  · have hv0_lt_hi : v0 ≤ hi := by
      change v0.val ≤ hi.val; rw [hsv0.2.2.2, hshi.2.2.2]
      have := (gregorian_order (yearmonthday v0).y.val (yearmonthday v0).m.val (yearmonthday v0).d.val
        (yearmonthday hi).y.val (yearmonthday hi).m.val (yearmonthday hi).d.val
        ⟨hsv0.1.1, hsv0.1.2.1⟩ ⟨hshi.1.1, hshi.1.2.1⟩ hsv0.1.2.2 hshi.1.2.2).1
        (by dsimp only [Δ] at hΔ_pos; rw [hv0_m, hhi_month, hgm1, Int.mul_sub, Int.mul_one]; omega)
      omega
    cases fuel with
    | zero => simp [lenLoop] at hlen
    | succ fuel1 =>
      unfold lenLoop at hlen
      have hc0 : v0 ≤ hi ∧ v0 ≤ v0 := ⟨hv0_lt_hi, Int.le_refl _⟩
      simp only [eq_true hc0, ↓reduceIte] at hlen
      obtain ⟨v1, hv1_add, _, _, hv1_d, hv1_tot, hv1_dr1, hv1_dr2⟩ :=
        calendarAdd_safe_exists years v0 st hv0_safe (by omega)
      rw [hv1_add] at hlen
      have hv1_safe : SafeDay v1 :=
        safeDay_of_drift v0.val v1.val Δ ⟨hv0_lo, by have : v0.val ≤ hi.val := hv0_lt_hi; omega⟩
          ⟨by omega, by omega⟩ hv1_dr1 hv1_dr2
      have hsv1 := safeDay_spec v1 hv1_safe; dsimp only at hsv1
      have hv1_m : 12 * (yearmonthday v1).y.val + ((yearmonthday v1).m.val - 1) =
          12 * (yearmonthday hi).y.val + ((yearmonthday hi).m.val - 1) := by
        rw [hv1_tot, hv0_m, hhi_month, hgm1, Int.mul_sub, Int.mul_one]; omega
      have hv1_le_hi : v1 ≤ hi := by
        change v1.val ≤ hi.val; rw [hsv1.2.2.2, hshi.2.2.2]
        have hord := (gregorian_order (yearmonthday v1).y.val (yearmonthday v1).m.val (yearmonthday v1).d.val
          (yearmonthday hi).y.val (yearmonthday hi).m.val (yearmonthday hi).d.val
          ⟨hsv1.1.1, hsv1.1.2.1⟩ ⟨hshi.1.1, hshi.1.2.1⟩ hsv1.1.2.2 hshi.1.2.2).2 hv1_m
        have hyeq : (yearmonthday v1).y.val = (yearmonthday hi).y.val ∧
            (yearmonthday v1).m.val = (yearmonthday hi).m.val := by
          have := hsv1.1.1; have := hsv1.1.2.1; have := hshi.1.1; have := hshi.1.2.1; omega
        have hdle : (yearmonthday v1).d.val ≤ (yearmonthday hi).d.val := by
          have h1 := hsv1.1.2.2.2
          rw [hyeq.1, hyeq.2] at h1
          have h2 : (yearmonthday v1).d.val ≤ (yearmonthday v0).d.val := by rw [hv1_d]; exact int_min_le_left _ _
          omega
        have := hord.mpr hdle; omega
      have hv0_le_v1 : v0 ≤ v1 := by
        change v0.val ≤ v1.val; rw [hsv0.2.2.2, hsv1.2.2.2]
        have := (gregorian_order (yearmonthday v0).y.val (yearmonthday v0).m.val (yearmonthday v0).d.val
          (yearmonthday v1).y.val (yearmonthday v1).m.val (yearmonthday v1).d.val
          ⟨hsv0.1.1, hsv0.1.2.1⟩ ⟨hsv1.1.1, hsv1.1.2.1⟩ hsv0.1.2.2 hsv1.1.2.2).1
          (by dsimp only [Δ] at hΔ_pos; rw [hv1_m, hv0_m, hhi_month, hgm1, Int.mul_sub, Int.mul_one]; omega)
        omega
      cases fuel1 with
      | zero => simp [lenLoop] at hlen
      | succ fuel2 =>
        unfold lenLoop at hlen
        have hc1 : v1 ≤ hi ∧ v0 ≤ v1 := ⟨hv1_le_hi, hv0_le_v1⟩
        simp only [eq_true hc1, ↓reduceIte] at hlen
        obtain ⟨v2, hv2_add, _, _, _, hv2_tot, hv2_dr1, hv2_dr2⟩ :=
          calendarAdd_safe_exists years v1 st hv1_safe (by omega)
        rw [hv2_add] at hlen
        have hv2_safe : SafeDay v2 :=
          safeDay_of_drift v1.val v2.val Δ
            ⟨by have : v0.val ≤ v1.val := hv0_le_v1; omega, by have : v1.val ≤ hi.val := hv1_le_hi; omega⟩
            ⟨by omega, by omega⟩ hv2_dr1 hv2_dr2
        have hsv2 := safeDay_spec v2 hv2_safe; dsimp only at hsv2
        have hv2_gt_hi : ¬ (v2 ≤ hi) := by
          change ¬ (v2.val ≤ hi.val); rw [hsv2.2.2.2, hshi.2.2.2]
          have := (gregorian_order (yearmonthday hi).y.val (yearmonthday hi).m.val (yearmonthday hi).d.val
            (yearmonthday v2).y.val (yearmonthday v2).m.val (yearmonthday v2).d.val
            ⟨hshi.1.1, hshi.1.2.1⟩ ⟨hsv2.1.1, hsv2.1.2.1⟩ hshi.1.2.2 hsv2.1.2.2).1
            (by dsimp only [Δ] at hΔ_pos; rw [hv2_tot, hv1_m]; omega)
          omega
        cases fuel2 with
        | zero => simp [lenLoop] at hlen
        | succ fuel3 =>
          unfold lenLoop at hlen
          have hc2 : ¬ (v2 ≤ hi ∧ v1 ≤ v2) := fun h => hv2_gt_hi h.1
          simp only [eq_false hc2, ↓reduceIte, Option.some.injEq, Except.ok.injEq] at hlen
          rw [← hlen]
          exact i64_add1_add1_sub1 g j hj_le hgm1
  · have hv0_le_hi : v0 ≤ hi := by
      change v0.val ≤ hi.val; rw [hsv0.2.2.2, hshi.2.2.2]
      have hmeq : 12 * (yearmonthday v0).y.val + ((yearmonthday v0).m.val - 1) =
          12 * (yearmonthday hi).y.val + ((yearmonthday hi).m.val - 1) := by
        rw [hv0_m, hhi_month, hgj]
      have hord := (gregorian_order (yearmonthday v0).y.val (yearmonthday v0).m.val (yearmonthday v0).d.val
        (yearmonthday hi).y.val (yearmonthday hi).m.val (yearmonthday hi).d.val
        ⟨hsv0.1.1, hsv0.1.2.1⟩ ⟨hshi.1.1, hshi.1.2.1⟩ hsv0.1.2.2 hshi.1.2.2).2 hmeq
      have hyeq : (yearmonthday v0).y.val = (yearmonthday hi).y.val ∧
          (yearmonthday v0).m.val = (yearmonthday hi).m.val := by
        have := hsv0.1.1; have := hsv0.1.2.1; have := hshi.1.1; have := hshi.1.2.1; omega
      have hdle : (yearmonthday v0).d.val ≤ (yearmonthday hi).d.val := by
        have h1 := hsv0.1.2.2.2
        rw [hyeq.1, hyeq.2] at h1
        omega
      have := hord.mpr hdle; omega
    cases fuel with
    | zero => simp [lenLoop] at hlen
    | succ fuel1 =>
      unfold lenLoop at hlen
      have hc0 : v0 ≤ hi ∧ v0 ≤ v0 := ⟨hv0_le_hi, Int.le_refl _⟩
      simp only [eq_true hc0, ↓reduceIte] at hlen
      obtain ⟨v1, hv1_add, _, _, _, hv1_tot, hv1_dr1, hv1_dr2⟩ :=
        calendarAdd_safe_exists years v0 st hv0_safe (by omega)
      rw [hv1_add] at hlen
      have hv1_safe : SafeDay v1 :=
        safeDay_of_drift v0.val v1.val Δ ⟨hv0_lo, by have : v0.val ≤ hi.val := hv0_le_hi; omega⟩
          ⟨by omega, by omega⟩ hv1_dr1 hv1_dr2
      have hsv1 := safeDay_spec v1 hv1_safe; dsimp only at hsv1
      have hv1_gt_hi : ¬ (v1 ≤ hi) := by
        change ¬ (v1.val ≤ hi.val); rw [hsv1.2.2.2, hshi.2.2.2]
        have := (gregorian_order (yearmonthday hi).y.val (yearmonthday hi).m.val (yearmonthday hi).d.val
          (yearmonthday v1).y.val (yearmonthday v1).m.val (yearmonthday v1).d.val
          ⟨hshi.1.1, hshi.1.2.1⟩ ⟨hsv1.1.1, hsv1.1.2.1⟩ hshi.1.2.2 hsv1.1.2.2).1
          (by dsimp only [Δ] at hΔ_pos; rw [hv1_tot, hv0_m, hhi_month, hgj]; omega)
        omega
      cases fuel1 with
      | zero => simp [lenLoop] at hlen
      | succ fuel2 =>
        unfold lenLoop at hlen
        have hc1 : ¬ (v1 ≤ hi ∧ v0 ≤ v1) := fun h => hv1_gt_hi h.1
        simp only [eq_false hc1, ↓reduceIte, Option.some.injEq, Except.ok.injEq] at hlen
        rw [← hlen]
        exact i64_add1_sub1 g j hj_le hgj

private theorem calendarLen_at_element (a step x : I) (years : Bool) (fuel j : Nat) (res : I)
    (ha : ReasonableJInt a) (hstep : ReasonableJInt step) (hstep_nz : step.val ≠ 0)
    (hj_bd : (if years then 12 * step.val.natAbs else step.val.natAbs) * j ≤ 142000000)
    (hx : calendarAdd years a (step * i j) = .ok x)
    (hlen : calendarLen a x step years fuel = some (.ok res)) :
    res = i j := by
  have hab := reasonable_int64_bounds a ha
  have hsb := reasonable_int64_bounds step hstep
  have ha_safe : SafeDay a := by unfold SafeDay; omega
  have hst_val : (qabs step).val = (step.val.natAbs : Int) := qabs_val step (by omega)
  have hst_bd : 1 ≤ (qabs step).val ∧ (qabs step).val ≤ 2147483648 := by omega
  have hj_le : j ≤ 142000000 := by
    have h1 : 1 ≤ (if years then 12 * step.val.natAbs else step.val.natAbs) := by
      cases years <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have h2 := Nat.mul_le_mul_right j h1
    omega
  have hj_val : (i j).val = (j : Int) := int64_lit_val (j : Int) (by omega)
  let Δ : Int := if years then 12 * (step.val.natAbs : Int) else (step.val.natAbs : Int)
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; split <;> omega
  have hΔ_ge_st : (step.val.natAbs : Int) ≤ Δ := by dsimp only [Δ]; split <;> omega
  have hΔj_bd : Δ * (j : Int) ≤ 142000000 := by
    dsimp only [Δ]
    have h' := Int.ofNat_le.mpr hj_bd
    cases years <;> simp only [Bool.false_eq_true, ↓reduceIte] at h' ⊢
    · rw [Int.natCast_mul] at h'; exact h'
    · rw [Int.natCast_mul, Int.natCast_mul] at h'; exact h'
  have hstepj_bd : (step.val * (j : Int)).natAbs ≤ 142000000 := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have h1 : step.val.natAbs ≤ (if years then 12 * step.val.natAbs else step.val.natAbs) := by
      cases years <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    exact Nat.le_trans (Nat.mul_le_mul_right j h1) hj_bd
  have hstepj_val : (step * i j).val = step.val * (j : Int) := by
    rw [i64_mul_val step (i j) (by rw [hj_val]; omega), hj_val]
  obtain ⟨x', hx'_add, hx_y, hx_m', hx_d, hx_tot, hx_dr1, hx_dr2⟩ :=
    calendarAdd_safe_exists years a (step * i j) ha_safe (by rw [hstepj_val]; omega)
  rw [hx] at hx'_add
  have hx_eq : x = x' := Except.ok.inj hx'_add
  subst x'
  have hx_Δabs : ((if years = true then 12 * (step * i j).val else (step * i j).val)).natAbs ≤ 142000000 := by
    rw [hstepj_val]
    cases years <;> simp only [Bool.false_eq_true, ↓reduceIte] at hj_bd ⊢
    · rw [Int.natAbs_mul, Int.natAbs_natCast]; exact hj_bd
    · rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, show (12 : Int).natAbs = 12 by decide, ← Nat.mul_assoc]
      exact hj_bd
  have hx_10B : -10000000000 ≤ x.val ∧ x.val ≤ 10000000000 :=
    bound10B_of_drift a.val x.val _ hab (by omega) hx_dr1 hx_dr2
  have hx_safe : SafeDay x := by unfold SafeDay; omega
  have hx_nat : x.val.natAbs ≤ 10000000000 := by omega
  have ha_nat : a.val.natAbs ≤ 10000000000 := by omega
  obtain ⟨g, hg_ok, hg_zero, hg_pos⟩ := calendarGuess_spec a x step years ha_nat hx_nat hstep_nz (by omega)
  -- Case j = 0
  by_cases hj0 : j = 0
  · subst hj0
    have hsa := safeDay_spec a ha_safe
    dsimp only at hsa
    have hx_a : x = a := by
      have h0 : step * i (0 : Nat) = i 0 := by
        apply Subtype.ext
        rw [hstepj_val, Int.natCast_zero, Int.mul_zero, int64_lit_val 0 (by decide)]
      rw [h0, calendarAdd_zero years a ha_safe] at hx
      exact (Except.ok.inj hx).symm
    subst x
    have hg0 : g = i 0 := hg_zero (by rw [int64_sub_val a a (by omega), Int.sub_self])
    unfold calendarLen at hlen
    rw [hg_ok] at hlen; dsimp only at hlen
    rw [hg0] at hlen
    have hlo_eq : (if a ≤ a then a else a) = a := by simp
    have hmul0 : qabs step * i 0 = i 0 := by
      apply Subtype.ext
      rw [i64_mul_val _ _ (by rw [int64_lit_val 0 (by decide), Int.mul_zero]; decide),
        int64_lit_val 0 (by decide), Int.mul_zero]
    rw [hlo_eq, hmul0, calendarAdd_zero years a ha_safe] at hlen
    cases fuel with
    | zero => simp [lenLoop] at hlen
    | succ fuel1 =>
      unfold lenLoop at hlen
      have hle_aa : a ≤ a ∧ a ≤ a := ⟨Int.le_refl _, Int.le_refl _⟩
      simp only [eq_true hle_aa, ↓reduceIte] at hlen
      obtain ⟨next, hadd1, _, _, _, htot1, hdr1_1, hdr1_2⟩ :=
        calendarAdd_safe_exists years a (qabs step) ha_safe (by omega)
      rw [hadd1] at hlen
      have hΔst : (if years = true then 12 * (qabs step).val else (qabs step).val) = Δ := by
        rw [hst_val]
      have hnext_safe : SafeDay next := by
        rw [hΔst] at hdr1_1 hdr1_2
        have hΔ_bd : Δ ≤ 12 * 2147483648 := by dsimp only [Δ]; split <;> omega
        exact safeDay_of_drift a.val next.val Δ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hdr1_1 hdr1_2
      have hsnext := safeDay_spec next hnext_safe; dsimp only at hsnext
      have hgt : ¬ (next ≤ a) := by
        change ¬ (next.val ≤ a.val)
        rw [hsnext.2.2.2, hsa.2.2.2]
        have hord := (gregorian_order (yearmonthday a).y.val (yearmonthday a).m.val (yearmonthday a).d.val
          (yearmonthday next).y.val (yearmonthday next).m.val (yearmonthday next).d.val
          ⟨hsa.1.1, hsa.1.2.1⟩ ⟨hsnext.1.1, hsnext.1.2.1⟩ hsa.1.2.2 hsnext.1.2.2).1
          (by rw [htot1, hΔst]; omega)
        omega
      cases fuel1 with
      | zero => simp [lenLoop] at hlen
      | succ fuel2 =>
        unfold lenLoop at hlen
        have hnot : ¬ (next ≤ a ∧ a ≤ next) := fun h => hgt h.1
        simp only [eq_false hnot, ↓reduceIte, Option.some.injEq, Except.ok.injEq] at hlen
        rw [← hlen]
        exact i64_add1_sub1 (i 0) 0 (by decide) (by rw [int64_lit_val 0 (by decide)]; rfl)
  -- Case j ≥ 1
  · have hj_pos : 1 ≤ j := nat_pos_of_ne_zero hj0
    have hxa_val : (x - a).val = x.val - a.val := int64_sub_val x a (by omega)
    have hΔstep : (if years = true then 12 * (step * i j).val else (step * i j).val) =
        (if step.val > 0 then Δ * (j : Int) else -(Δ * (j : Int))) := by
      rw [hstepj_val]
      by_cases hs : step.val > 0
      · have hna : (step.val.natAbs : Int) = step.val := int_natAbs_of_pos hs
        simp only [hs, ↓reduceIte]; dsimp only [Δ]; rw [hna]
        cases years
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte, Int.mul_assoc]
      · have hna : (step.val.natAbs : Int) = -step.val := int_natAbs_of_nonpos hs
        simp only [hs, ↓reduceIte]; dsimp only [Δ]; rw [hna]
        cases years
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.neg_mul, Int.neg_neg]
        · simp only [↓reduceIte, Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_assoc]
    have hq_close := calendarLen_guess_close a step x years j hstep_nz hxa_val hstepj_val hx_dr1 hx_dr2
    have hΔj_pos : 1 ≤ Δ * (j : Int) := Int.mul_pos hΔ_pos (int_pos_of_nat_pos hj_pos)
    have hpos_prod : 0 < (x - a).val * step.val := by
      rw [hxa_val]
      rw [hΔstep] at hx_dr1 hx_dr2
      by_cases hs : step.val > 0
      · simp only [hs, ↓reduceIte] at hx_dr1
        have hgt := drift_pos_gt a.val x.val (Δ * (j : Int)) hΔj_pos hx_dr1
        exact Int.mul_pos (int_sub_pos_of_lt hgt) hs
      · simp only [hs, ↓reduceIte] at hx_dr2
        have hlt := drift_neg_lt a.val x.val (-(Δ * (j : Int))) (by omega) hx_dr2
        exact mul_pos_of_neg_neg (int_sub_neg_of_lt hlt) hs hstep_nz
    obtain ⟨hg_nn, hg_lo, hg_hi, _⟩ := hg_pos hpos_prod
    have hg_cases : g.val = (j : Int) - 1 ∨ g.val = (j : Int) :=
      int_in_pair_of_rat_bounds g.val (j : Int) _ hq_close hg_lo hg_hi
    have hg_le_j : g.val ≤ (j : Int) := int_le_of_eq_sub1_or_eq hg_cases
    let lo := if a ≤ x then a else x
    let hi := if a ≤ x then x else a
    have hlo_bd : -10000000000 ≤ lo.val ∧ lo.val ≤ 10000000000 := by dsimp only [lo]; split <;> omega
    have hhi_bd : -10000000000 ≤ hi.val ∧ hi.val ≤ 10000000000 := by dsimp only [hi]; split <;> omega
    have hlohi_props : SafeDay lo ∧ SafeDay hi ∧
        12 * (yearmonthday hi).y.val + ((yearmonthday hi).m.val - 1) =
          12 * (yearmonthday lo).y.val + ((yearmonthday lo).m.val - 1) + Δ * (j : Int) ∧
        ((yearmonthday lo).d.val ≤ (yearmonthday hi).d.val ∨
          (yearmonthday hi).d.val = min (yearmonthday lo).d.val (specMonthDays (yearmonthday hi).y.val (yearmonthday hi).m.val)) := by
      by_cases hs : step.val > 0
      · have hax : a ≤ x := by
          change a.val ≤ x.val; rw [hΔstep] at hx_dr1; simp only [hs, ↓reduceIte] at hx_dr1
          exact Int.le_of_lt (drift_pos_gt a.val x.val (Δ * (j : Int)) hΔj_pos hx_dr1)
        dsimp only [lo, hi]; simp only [hax, ↓reduceIte]
        refine ⟨ha_safe, hx_safe, ?_, Or.inr ?_⟩
        · rw [hx_tot, hΔstep]; simp only [hs, ↓reduceIte]
        · rw [hx_d, ← hx_y, ← hx_m']
      · have hxa : ¬ (a ≤ x) := by
          change ¬ (a.val ≤ x.val); rw [hΔstep] at hx_dr2; simp only [hs, ↓reduceIte] at hx_dr2
          exact Int.not_le.mpr (drift_neg_lt a.val x.val (-(Δ * (j : Int))) (by omega) hx_dr2)
        dsimp only [lo, hi]; simp only [hxa, ↓reduceIte]
        refine ⟨hx_safe, ha_safe, ?_, Or.inl ?_⟩
        · rw [hx_tot, hΔstep]; simp only [hs, ↓reduceIte]; omega
        · rw [hx_d]; exact int_min_le_left _ _
    obtain ⟨hlo_safe, hhi_safe, hhi_month, hday_cases⟩ := hlohi_props
    have hday_clamp : min (yearmonthday lo).d.val (specMonthDays (yearmonthday hi).y.val (yearmonthday hi).m.val) ≤
        (yearmonthday hi).d.val := by
      rcases hday_cases with hle | heq
      · exact Int.le_trans (int_min_le_left _ _) hle
      · rw [heq]; exact Int.le_refl _
    have hΔg_nn : 0 ≤ Δ * g.val := Int.mul_nonneg (Int.le_trans (by decide) hΔ_pos) hg_nn
    have hΔg_le : Δ * g.val ≤ 142000000 :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left hg_le_j (Int.le_trans (by decide) hΔ_pos)) hΔj_bd
    have hstg_mul_bd : 0 ≤ (step.val.natAbs : Int) * g.val ∧ (step.val.natAbs : Int) * g.val ≤ 142000000 :=
      ⟨Int.mul_nonneg (Int.natCast_nonneg _) hg_nn,
       Int.le_trans (Int.mul_le_mul_of_nonneg_right hΔ_ge_st hg_nn) hΔg_le⟩
    have hstg_val : (qabs step * g).val = (qabs step).val * g.val := by
      apply i64_mul_val; rw [hst_val]; omega
    have hstg_bd : -3000000000 ≤ (qabs step * g).val ∧ (qabs step * g).val ≤ 3000000000 := by
      rw [hstg_val, hst_val]; omega
    obtain ⟨v0, hv0_add, _, _, hv0_d, hv0_tot, hv0_dr1, hv0_dr2⟩ :=
      calendarAdd_safe_exists years lo (qabs step * g) hlo_safe hstg_bd
    have hΔg : (if years = true then 12 * (qabs step * g).val else (qabs step * g).val) = Δ * g.val := by
      rw [hstg_val, hst_val]; dsimp only [Δ]
      cases years
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte, Int.mul_assoc]
    rw [hΔg] at hv0_dr1 hv0_dr2
    have hv0_safe : SafeDay v0 :=
      safeDay_of_drift lo.val v0.val (Δ * g.val)
        ⟨Int.le_trans (by decide) hlo_bd.1, Int.le_trans hlo_bd.2 (by decide)⟩
        ⟨Int.le_trans (by decide) hΔg_nn, Int.le_trans hΔg_le (by decide)⟩
        hv0_dr1 hv0_dr2
    have hv0_lo : -20000000000 ≤ v0.val := lo20B_of_drift_nonneg lo.val v0.val (Δ * g.val) hlo_bd.1 hΔg_nn hv0_dr1
    have hΔst : (if years then 12 * (qabs step).val else (qabs step).val) = Δ := by rw [hst_val]
    have hv0_d_le : (yearmonthday v0).d.val ≤ (yearmonthday lo).d.val := by rw [hv0_d]; exact int_min_le_left _ _
    unfold calendarLen at hlen
    rw [hg_ok] at hlen; dsimp only at hlen
    change (match calendarAdd years lo (qabs step * g) with
      | .error e => some (.error e)
      | .ok v => lenLoop years hi (qabs step) fuel v v g) = some (.ok res) at hlen
    rw [hv0_add] at hlen
    exact calendarLen_step_j years lo hi (qabs step) g v0 res fuel j
      hhi_bd hhi_safe hv0_safe hst_bd hj_pos hj_le
      (by rw [hΔst]; exact hΔj_bd) hg_cases
      (by rw [hΔst]; exact hhi_month) hday_clamp
      (by rw [hΔst, hv0_tot, hΔg]) hv0_d_le hv0_lo hlen

private theorem calendarRange_guess_bounds (a step b g : I) (years : Bool)
    (hab : -2147483648 ≤ a.val ∧ a.val ≤ 2147483648)
    (hsb : -2147483648 ≤ step.val ∧ step.val ≤ 2147483648)
    (hbb : -2147483648 ≤ b.val ∧ b.val ≤ 2147483648)
    (hs0 : step.val ≠ 0) (hne_ab : a.val ≠ b.val)
    (hba_val : (b - a).val = b.val - a.val)
    (hsame_dir : (step.val > 0) ↔ (b.val > a.val))
    (hg_nn : 0 ≤ g.val)
    (hg_hi : (g.val : Rat) ≤ ((b - a).val : Rat) / ((if years then (146097 : Int) /. 400 else (48699 : Int) /. 1600) * (step.val : Rat)) + ((51 : Int) /. 100))
    (hg_step : 1 ≤ g.val → (if years then 12 * step.val.natAbs else step.val.natAbs) * 29 ≤ (b - a).val.natAbs) :
    let Δ : Int := if years then 12 * (step.val.natAbs : Int) else (step.val.natAbs : Int)
    (1 ≤ g.val → Δ * (g.val - 1) ≤ 142000000) ∧ Δ * g.val ≤ 300000000 ∧ g.val ≤ 150000000 := by
  let Δ : Int := if years then 12 * (step.val.natAbs : Int) else (step.val.natAbs : Int)
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; split <;> omega
  by_cases hg0 : g.val = 0
  · refine ⟨fun h => by omega, by rw [hg0, Int.mul_zero]; omega, by omega⟩
  · have hg1 : 1 ≤ g.val := by omega
    have hΔ_step := hg_step hg1
    have hΔ_le : Δ ≤ 148102322 := by
      dsimp only [Δ]
      cases years <;> simp only [Bool.false_eq_true, ↓reduceIte] at hΔ_step ⊢ <;> omega
    have hba_pos : (b - a).val.natAbs ≤ 4294967296 := by omega
    have hq_le : ((b - a).val : Rat) / ((if years then (146097 : Int) /. 400 else (48699 : Int) /. 1600) * (step.val : Rat)) *
        (((48699 * Δ : Int) : Rat)) = (((1600 * ((b - a).val.natAbs : Int) : Int) : Rat)) := by
      have hcs_eq : ((if years then (146097 : Int) /. 400 else (48699 : Int) /. 1600) * (step.val : Rat)) =
          (48699 * (if years then 12 * step.val else step.val)) /. 1600 := by
        cases years
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [rat_intCast_eq_divInt, Rat.divInt_mul_divInt, Int.mul_one]
        · simp only [↓reduceIte]; rw [rat_intCast_eq_divInt, Rat.divInt_mul_divInt, Int.mul_one,
            Rat.divInt_eq_divInt_iff (by decide) (by decide)]; omega
      have hne : (48699 * (if years then 12 * step.val else step.val) : Int) ≠ 0 := by
        cases years <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      rw [hcs_eq, rat_intCast_eq_divInt (b - a).val, rat_intCast_eq_divInt (48699 * Δ),
        rat_intCast_eq_divInt (1600 * ((b - a).val.natAbs : Int)), Rat.div_def, Rat.inv_divInt,
        Rat.divInt_mul_divInt, Rat.divInt_mul_divInt, Rat.divInt_eq_divInt_iff (by omega) (by decide)]
      have hsign_eq : (b - a).val * Δ = ((b - a).val.natAbs : Int) * (if years then 12 * step.val else step.val) := by
        dsimp only [Δ]
        by_cases hsp : step.val > 0
        · have hbp : 0 < (b - a).val := by
            have : b.val > a.val := hsame_dir.mp hsp; omega
          have hba_na : ((b - a).val.natAbs : Int) = (b - a).val := by omega
          have hst_na : (step.val.natAbs : Int) = step.val := by omega
          rw [hba_na, hst_na]
        · have hbn : (b - a).val < 0 := by
            have : ¬ (b.val > a.val) := fun h => hsp (hsame_dir.mpr h); omega
          have hba_na : ((b - a).val.natAbs : Int) = -(b - a).val := by omega
          have hst_na : (step.val.natAbs : Int) = -step.val := by omega
          rw [hba_na, hst_na]
          cases years
          · simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_neg, Int.neg_mul]
          · simp only [↓reduceIte, Int.mul_neg, Int.neg_mul]
      have hprod_eq : (b - a).val * 1600 * (48699 * Δ) =
          (1600 * ((b - a).val.natAbs : Int)) * (48699 * (if years then 12 * step.val else step.val)) := by
        rw [Int.mul_comm (b - a).val 1600, Int.mul_assoc 1600,
          ← Int.mul_assoc (b - a).val 48699, Int.mul_comm (b - a).val 48699,
          Int.mul_assoc 48699, ← Int.mul_assoc 1600 48699,
          Int.mul_assoc 1600 ((b - a).val.natAbs : Int),
          ← Int.mul_assoc ((b - a).val.natAbs : Int) 48699, Int.mul_comm ((b - a).val.natAbs : Int) 48699,
          Int.mul_assoc 48699, ← Int.mul_assoc 1600 48699, hsign_eq]
      simpa only [Int.one_mul, Int.mul_one] using hprod_eq
    have hgm1_le : (((g.val - 1 : Int) : Rat)) ≤ ((b - a).val : Rat) / ((if years then (146097 : Int) /. 400 else (48699 : Int) /. 1600) * (step.val : Rat)) := by
      have h51 : ((51 : Int) /. 100 : Rat) ≤ 1 := by
        rw [show (1 : Rat) = (1 : Int) /. 1 by decide, divInt_le_divInt_of_pos (by decide) (by decide)]; decide
      have hcast : (((g.val - 1 : Int) : Rat)) = (g.val : Rat) - 1 := by
        rw [rat_intCast_eq_divInt, rat_intCast_eq_divInt, show (1 : Rat) = (1 : Int) /. 1 by decide,
          Rat.divInt_sub_divInt _ _ (by decide) (by decide)]
        simp only [Int.mul_one]
      rw [hcast]
      exact rat_sub_one_le_of_le_add hg_hi h51
    have hmul := Rat.mul_le_mul_of_nonneg_right hgm1_le (by
      rw [rat_intCast_eq_divInt]; exact Rat.divInt_nonneg (by omega) (by decide) : (0 : Rat) ≤ ((48699 * Δ : Int) : Rat))
    rw [hq_le, rat_intCast_eq_divInt (g.val - 1), rat_intCast_eq_divInt (48699 * Δ),
      rat_intCast_eq_divInt (1600 * ((b - a).val.natAbs : Int)),
      Rat.divInt_mul_divInt, divInt_le_divInt_of_pos (by decide) (by decide)] at hmul
    have h1 : Δ * (g.val - 1) ≤ 142000000 := by
      have hcomm : (g.val - 1) * (48699 * Δ) = 48699 * (Δ * (g.val - 1)) := by
        rw [Int.mul_comm (g.val - 1), Int.mul_assoc]
      omega
    have h2 : Δ * g.val ≤ 300000000 := by
      rw [show g.val = (g.val - 1) + 1 by omega, Int.mul_add, Int.mul_one]; omega
    have h3 : g.val ≤ 150000000 := by
      have : g.val - 1 ≤ Δ * (g.val - 1) := by
        have := Int.mul_le_mul_of_nonneg_right hΔ_pos (show 0 ≤ g.val - 1 by omega); omega
      omega
    exact ⟨fun _ => h1, h2, h3⟩

private theorem calendarRange_reasonable_spec (a step b : I) (years : Bool) (fuel : Nat) (r : DateRange)
    (ha : ReasonableJInt a) (hstep : ReasonableJInt step) (hb : ReasonableJInt b)
    (hcr : calendarRange a step b years fuel = some (.ok r)) :
    r.start = a ∧ r.step = step ∧ r.years = years ∧ step.val ≠ 0 ∧
    (((r.step.val > 0 ∧ r.stop < r.start) ∨ (r.step.val < 0 ∧ r.start < r.stop)) ∨
      (∃ m : Nat,
        (if years then 12 * step.val.natAbs else step.val.natAbs) * m ≤ 142000000 ∧
        calendarAdd years a (step * i m) = .ok r.stop ∧
        ¬ ((r.step.val > 0 ∧ r.stop < r.start) ∨ (r.step.val < 0 ∧ r.start < r.stop)))) := by
  have hab := reasonable_int64_bounds a ha
  have hsb := reasonable_int64_bounds step hstep
  have hbb := reasonable_int64_bounds b hb
  have ha_safe : SafeDay a := by unfold SafeDay; omega
  unfold calendarRange at hcr
  by_cases hs0 : step.val = 0
  · simp [hs0] at hcr
  simp only [hs0, ↓reduceIte] at hcr
  by_cases hab_eq : a = b
  · subst hab_eq
    simp only [↓reduceIte, Option.some.injEq, Except.ok.injEq] at hcr
    rw [← hcr]
    refine ⟨rfl, rfl, rfl, hs0, Or.inr ⟨0, by simp, ?_, ?_⟩⟩
    · have h0 : step * i (0 : Nat) = i 0 := by
        apply Subtype.ext
        rw [i64_mul_val _ _ (by rw [int64_lit_val ((0 : Nat) : Int) (by omega), Int.natCast_zero, Int.mul_zero]; omega),
          int64_lit_val ((0 : Nat) : Int) (by omega), Int.natCast_zero, Int.mul_zero, int64_lit_val 0 (by omega)]
      rw [h0, calendarAdd_zero years a ha_safe]
    · intro h; rcases h with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> exact Int.lt_irrefl a.val hlt
  simp only [hab_eq, ↓reduceIte] at hcr
  by_cases hdir : (step.val > 0) ≠ (b > a)
  · simp only [eq_true hdir, ↓reduceIte, Option.some.injEq, Except.ok.injEq] at hcr
    rw [← hcr]
    refine ⟨rfl, rfl, rfl, hs0, Or.inl ?_⟩
    have hne : a.val ≠ b.val := fun h => hab_eq (Subtype.ext h)
    change (step.val > 0 ∧ b.val < a.val) ∨ (step.val < 0 ∧ a.val < b.val)
    change (step.val > 0) ≠ (b.val > a.val) at hdir
    by_cases hsp : step.val > 0
    · left; refine ⟨hsp, ?_⟩
      have : ¬ (b.val > a.val) := fun h => hdir (propext ⟨fun _ => h, fun _ => hsp⟩)
      omega
    · right; refine ⟨by omega, ?_⟩
      have : b.val > a.val := by
        apply Classical.byContradiction; intro h
        exact hdir (propext ⟨fun hp => absurd hp hsp, fun hb => absurd hb h⟩)
      omega
  simp only [eq_false hdir, ↓reduceIte] at hcr
  have hba_val : (b - a).val = b.val - a.val := int64_sub_val b a (by omega)
  have hno_ov : ¬ (((b - a).val > 0) ≠ (b > a)) := by
    change ¬ (((b - a).val > 0) ≠ (b.val > a.val))
    rw [hba_val]; intro h; apply h; exact propext ⟨fun h1 => by omega, fun h1 => by omega⟩
  simp only [eq_false hno_ov, ↓reduceIte, bind, Option.bind] at hcr
  cases hlen : calendarLen a b step years fuel with
  | none => simp [hlen] at hcr
  | some res =>
    rw [hlen] at hcr; dsimp only at hcr
    cases res with
    | error e => simp at hcr
    | ok m =>
      dsimp only at hcr
      cases hadd : calendarAdd years a (step * m) with
      | error e => simp [hadd] at hcr
      | ok endpoint =>
        simp only [hadd, pure, Option.some.injEq, Except.ok.injEq] at hcr
        have hne_ab : a.val ≠ b.val := fun h => hab_eq (Subtype.ext h)
        have hsame_dir : (step.val > 0) ↔ (b.val > a.val) := by
          change ¬ ((step.val > 0) ≠ (b.val > a.val)) at hdir
          exact Classical.byContradiction fun h => hdir (fun heq => h (heq ▸ Iff.rfl))
        have hpos_prod : 0 < (b - a).val * step.val := by
          rw [hba_val]
          by_cases hsp : step.val > 0
          · have : b.val > a.val := hsame_dir.mp hsp
            exact Int.mul_pos (by omega) (by omega)
          · have : ¬ (b.val > a.val) := fun h => hsp (hsame_dir.mpr h)
            have h1 : 0 < -(b.val - a.val) * (-step.val) := Int.mul_pos (by omega) (by omega)
            rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h1; exact h1
        obtain ⟨g, hg_ok, _, hg_pos⟩ := calendarGuess_spec a b step years (by omega) (by omega) hs0 (by omega)
        obtain ⟨hg_nn, _, hg_hi, hg_step⟩ := hg_pos hpos_prod
        unfold calendarLen at hlen
        rw [hg_ok] at hlen; dsimp only at hlen
        let lo := if a ≤ b then a else b
        let hi := if a ≤ b then b else a
        let st := qabs step
        have hst_val : st.val = (step.val.natAbs : Int) := qabs_val step (by omega)
        let Δ : Int := if years then 12 * st.val else st.val
        have hΔ_eq_nat : Δ = (if years then 12 * (step.val.natAbs : Int) else (step.val.natAbs : Int)) := by
          dsimp only [Δ]; rw [hst_val]
        have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; split <;> omega
        have hlo_b : lo.val.natAbs ≤ 2147483648 := by dsimp only [lo]; split <;> omega
        have hhi_b : hi.val.natAbs ≤ 2147483648 := by dsimp only [hi]; split <;> omega
        have hlo_lt_hi : lo < hi := by
          change lo.val < hi.val; dsimp only [lo, hi]
          by_cases h : a ≤ b
          · simp only [h, ↓reduceIte]; change a.val ≤ b.val at h; omega
          · simp only [h, ↓reduceIte]; change ¬ (a.val ≤ b.val) at h; omega
        have hlo_safe : SafeDay lo := by unfold SafeDay; omega
        have hΔg_bd' := calendarRange_guess_bounds a step b g years hab hsb hbb hs0 hne_ab hba_val hsame_dir hg_nn hg_hi hg_step
        dsimp only at hΔg_bd'
        rw [← hΔ_eq_nat] at hΔg_bd'
        obtain ⟨hΔg_m1, hΔg_le, hg_le⟩ := hΔg_bd'
        have hstg_val : (st * g).val = st.val * g.val := by
          apply i64_mul_val
          have : st.val ≤ Δ := by dsimp only [Δ]; split <;> omega
          have := Int.mul_le_mul_of_nonneg_right this hg_nn
          have := Int.mul_nonneg (by omega : 0 ≤ st.val) hg_nn
          omega
        have hstg_bd : -3000000000 ≤ (st * g).val ∧ (st * g).val ≤ 3000000000 := by
          rw [hstg_val]
          have : st.val ≤ Δ := by dsimp only [Δ]; split <;> omega
          have := Int.mul_le_mul_of_nonneg_right this hg_nn
          have := Int.mul_nonneg (by omega : 0 ≤ st.val) hg_nn
          omega
        obtain ⟨v0, hv0_add, _, _, _, hv0_tot, hv0_dr1, hv0_dr2⟩ :=
          calendarAdd_safe_exists years lo (st * g) hlo_safe hstg_bd
        change (match calendarAdd years lo (st * g) with
          | .error e => some (.error e)
          | .ok v => lenLoop years hi st fuel v v g) = some (.ok m) at hlen
        rw [hv0_add] at hlen
        have hΔg_eq : (if years = true then 12 * (st * g).val else (st * g).val) = Δ * g.val := by
          rw [hstg_val]; dsimp only [Δ]
          cases years
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [↓reduceIte, Int.mul_assoc]
        rw [hΔg_eq] at hv0_dr1 hv0_dr2
        have hv0_safe : SafeDay v0 :=
          safeDay_of_drift lo.val v0.val (Δ * g.val)
            ⟨by omega, by omega⟩ ⟨by have := Int.mul_nonneg (by omega : 0 ≤ Δ) hg_nn; omega, by omega⟩
            hv0_dr1 hv0_dr2
        have hv0_month : 12 * (yearmonthday v0).y.val + ((yearmonthday v0).m.val - 1) =
            12 * (yearmonthday lo).y.val + ((yearmonthday lo).m.val - 1) + Δ * g.val := by
          rw [hv0_tot, hΔg_eq]
        have hexit0 : ¬ (v0 ≤ hi ∧ v0 ≤ v0) → 0 < g.val ∧ Δ * (g.val - 1) ≤ 142000000 := by
          intro hnot
          have hg_pos' : 0 < g.val := by
            apply Classical.byContradiction; intro hle0
            have hg0 : g.val = 0 := by omega
            have hstg0 : st * g = i 0 := by
              apply Subtype.ext; rw [hstg_val, hg0, Int.mul_zero, int64_lit_val 0 (by omega)]
            rw [hstg0, calendarAdd_zero years lo hlo_safe] at hv0_add
            have hv0_lo : v0 = lo := (Except.ok.inj hv0_add).symm
            apply hnot; rw [hv0_lo]
            exact ⟨Int.le_of_lt hlo_lt_hi, Int.le_refl _⟩
          exact ⟨hg_pos', hΔg_m1 (by omega)⟩
        obtain ⟨hm_nn, hm_bd⟩ := lenLoop_upper_bound years lo hi st fuel v0 v0 g m
          hlo_b hhi_b (by omega) hv0_safe ⟨hg_nn, hg_le⟩ hv0_month hexit0 hlen
        change Δ * m.val ≤ 142000000 at hm_bd
        have hm_nat : (i m.val.toNat : I) = m := by
          apply Subtype.ext
          rw [int64_lit_val (m.val.toNat : Int) (by
            have : m.val ≤ Δ * m.val := by have := Int.mul_le_mul_of_nonneg_right hΔ_pos hm_nn; omega
            omega)]
          omega
        have hstepm_nat : (step.val * m.val).natAbs ≤ 142000000 := by
          rw [Int.natAbs_mul]
          have h1 : (step.val.natAbs : Int) ≤ Δ := by dsimp only [Δ]; rw [hst_val]; split <;> omega
          have h2 : (m.val.natAbs : Int) = m.val := by omega
          have h3 : (step.val.natAbs : Int) * (m.val.natAbs : Int) ≤ Δ * m.val := by
            rw [h2]; exact Int.mul_le_mul_of_nonneg_right h1 hm_nn
          omega
        have hstepm_val : (step * m).val = step.val * m.val := i64_mul_val step m (by omega)
        obtain ⟨end', hend_add, _, _, _, _, hend_dr1, hend_dr2⟩ :=
          calendarAdd_safe_exists years a (step * m) ha_safe (by rw [hstepm_val]; omega)
        rw [hadd] at hend_add
        have hend_eq : endpoint = end' := Except.ok.inj hend_add
        subst end'
        have hδm_abs : ((if years = true then 12 * (step * m).val else (step * m).val)).natAbs ≤ 142000000 := by
          rw [hstepm_val]; dsimp only [Δ] at hm_bd; rw [hst_val] at hm_bd
          cases years <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm_bd ⊢
          · rw [Int.natAbs_mul]; apply Int.ofNat_le.mp
            rw [Int.natCast_mul, Int.natAbs_of_nonneg hm_nn]; exact hm_bd
          · rw [Int.natAbs_mul, Int.natAbs_mul, show (12 : Int).natAbs = 12 by decide]
            apply Int.ofNat_le.mp
            rw [Int.natCast_mul, Int.natCast_mul, Int.natAbs_of_nonneg hm_nn, ← Int.mul_assoc]; exact hm_bd
        have hend_bd : -10000000000 ≤ endpoint.val ∧ endpoint.val ≤ 10000000000 :=
          bound10B_of_drift a.val endpoint.val _ hab (by omega) hend_dr1 hend_dr2
        have hsub_cancel : b - (b - endpoint) = endpoint := by
          apply Subtype.ext
          have h1 : (b - endpoint).val = b.val - endpoint.val := int64_sub_val b endpoint (by omega)
          rw [int64_sub_val b (b - endpoint) (by rw [h1]; omega), h1]; omega
        rw [← hcr, hsub_cancel]
        refine ⟨rfl, rfl, rfl, hs0, Or.inr ⟨m.val.toNat, ?_, ?_, ?_⟩⟩
        · dsimp only [Δ] at hm_bd; rw [hst_val] at hm_bd
          have hm_nat_eq : (m.val.toNat : Int) = m.val := by omega
          apply Int.ofNat_le.mp
          cases years <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm_bd ⊢
          · rw [Int.natCast_mul, hm_nat_eq]; exact hm_bd
          · rw [Int.natCast_mul, Int.natCast_mul, hm_nat_eq]; exact hm_bd
        · rw [hm_nat]; exact hadd
        · intro hbad
          dsimp only at hbad
          by_cases hm0 : m.val = 0
          · have hsm0 : step * m = i 0 := by
              apply Subtype.ext; rw [hstepm_val, hm0, Int.mul_zero, int64_lit_val 0 (by omega)]
            rw [hsm0, calendarAdd_zero years a ha_safe] at hadd
            have heqa : endpoint = a := (Except.ok.inj hadd).symm
            rw [heqa] at hbad
            rcases hbad with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> exact Int.lt_irrefl a.val hlt
          · have hm_pos : 1 ≤ m.val := by omega
            have hΔm_pos : 1 ≤ Δ * m.val := Int.mul_pos (by omega) (by omega)
            rcases hbad with ⟨hsp, hlt⟩ | ⟨hsn, hlt⟩
            · have hΔeq : (if years = true then 12 * (step * m).val else (step * m).val) = Δ * m.val := by
                have hna : (step.val.natAbs : Int) = step.val := by omega
                rw [hstepm_val]; dsimp only [Δ]; rw [hst_val, hna]
                cases years
                · simp only [Bool.false_eq_true, ↓reduceIte]
                · simp only [↓reduceIte, Int.mul_assoc]
              rw [hΔeq] at hend_dr1
              have hgt := drift_pos_gt a.val endpoint.val (Δ * m.val) hΔm_pos hend_dr1
              change endpoint.val < a.val at hlt; omega
            · have hΔeq : (if years = true then 12 * (step * m).val else (step * m).val) = -(Δ * m.val) := by
                have hna : (step.val.natAbs : Int) = -step.val := by omega
                rw [hstepm_val]; dsimp only [Δ]; rw [hst_val, hna]
                cases years
                · simp only [Bool.false_eq_true, ↓reduceIte, Int.neg_mul, Int.neg_neg]
                · simp only [↓reduceIte, Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_assoc]
              rw [hΔeq] at hend_dr2
              have hlt' := drift_neg_lt a.val endpoint.val (-(Δ * m.val)) (by omega) hend_dr2
              change a.val < endpoint.val at hlt; omega

private theorem collectTail_spec (r : DateRange) (count index : Nat) (xs : List I)
    (h : collectTail r count index = .ok xs) :
    xs.length = count ∧
    (∀ k : Nat, k < count → ∃ v, rangeElement r (i (index + k)) = .ok v ∧ xs[k]? = some v) ∧
    (∀ x ∈ xs, ∃ k : Nat, k < count ∧ rangeElement r (i (index + k)) = .ok x) := by
  induction count generalizing index xs with
  | zero =>
    have he : ([] : List I) = xs := by simpa [collectTail] using h
    subst xs
    exact ⟨rfl, fun _ hk => by omega, fun _ hx => by simp at hx⟩
  | succ count ih =>
    simp only [collectTail] at h
    cases hv : rangeElement r (i index) with
    | error e => simp [hv] at h
    | ok v =>
      cases ht : collectTail r count (index + 1) with
      | error e => simp [hv, ht] at h
      | ok tail =>
        have he : v :: tail = xs := by simpa [hv, ht] using h
        subst xs
        obtain ⟨hlen, hget, hmem⟩ := ih (index + 1) tail ht
        refine ⟨by simp [hlen], ?_, ?_⟩
        · intro k hk
          cases k with
          | zero => exact ⟨v, by simpa using hv, rfl⟩
          | succ k' =>
            obtain ⟨w, hw1, hw2⟩ := hget k' (by omega)
            refine ⟨w, ?_, hw2⟩
            have hidx : (index : Int) + ((k' + 1 : Nat) : Int) = ((index + 1 : Nat) : Int) + (k' : Int) := by omega
            rw [hidx]; exact hw1
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact ⟨0, by omega, by simpa using hv⟩
          · obtain ⟨k', hk', hre⟩ := hmem x hx'
            refine ⟨k' + 1, by omega, ?_⟩
            have hidx : (index : Int) + ((k' + 1 : Nat) : Int) = ((index + 1 : Nat) : Int) + (k' : Int) := by omega
            rw [hidx]; exact hre

private theorem collectRange_spec (r : DateRange) (n : I) (xs : List I)
    (hstart : SafeDay r.start) (h : collectRange r n = .ok xs) :
    xs.length = n.val.toNat ∧
    (∀ k : Nat, k < n.val.toNat → ∃ v, rangeElement r (i k) = .ok v ∧ xs[k]? = some v) ∧
    (∀ x ∈ xs, ∃ k : Nat, k < n.val.toNat ∧ rangeElement r (i k) = .ok x) := by
  have hre0 : rangeElement r (i 0) = .ok r.start := by
    unfold rangeElement
    have h0 : r.step * i 0 = i 0 := by
      apply Subtype.ext
      rw [i64_mul_val _ _ (by rw [int64_lit_val 0 (by omega), Int.mul_zero]; omega),
        int64_lit_val 0 (by omega), Int.mul_zero]
    rw [h0]; exact calendarAdd_zero r.years r.start hstart
  unfold collectRange at h
  split at h
  · rename_i hle
    have he : ([] : List I) = xs := by simpa using h
    subst xs
    have hz : n.val.toNat = 0 := Int.toNat_eq_zero.mpr hle
    rw [hz]; exact ⟨rfl, fun _ hk => by omega, fun _ hx => by simp at hx⟩
  · rename_i hgt
    cases ht : collectTail r (n.val.toNat - 1) 1 with
    | error e => simp [ht] at h
    | ok tail =>
      have he : r.start :: tail = xs := by simpa [ht] using h
      subst xs
      obtain ⟨hlen, hget, hmem⟩ := collectTail_spec r (n.val.toNat - 1) 1 tail ht
      have hpos : 0 < n.val.toNat := by omega
      refine ⟨by simp [hlen]; omega, ?_, ?_⟩
      · intro k hk
        cases k with
        | zero => exact ⟨r.start, hre0, rfl⟩
        | succ k' =>
          obtain ⟨w, hw1, hw2⟩ := hget k' (by omega)
          refine ⟨w, ?_, hw2⟩
          have hidx : k' + 1 = 1 + k' := by omega
          rw [hidx]; exact hw1
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ⟨0, hpos, hre0⟩
        · obtain ⟨k', hk', hre⟩ := hmem x hx'
          refine ⟨k' + 1, by omega, ?_⟩
          have hidx : k' + 1 = 1 + k' := by omega
          rw [hidx]; exact hre

theorem calendarRange_last_element_reasonable
    (a step b : I) (years : Bool) (fuel : Nat) (r : DateRange) (length : I)
    (ha : ReasonableJInt a) (hstep : ReasonableJInt step) (hb : ReasonableJInt b)
    (hcr : calendarRange a step b years fuel = some (.ok r))
    (hlen : rangeLength r fuel = some (.ok length))
    (hpos : 0 < length.val) :
    ∃ m : Nat,
      (if years then 12 * step.val.natAbs else step.val.natAbs) * m ≤ 142000000 ∧
      length = i (m + 1) ∧
      rangeElement r (length - i 1) = .ok r.stop := by
  obtain ⟨rstart, rstep, ryears, hs0, hcases⟩ := calendarRange_reasonable_spec a step b years fuel r ha hstep hb hcr
  unfold rangeLength at hlen
  rcases hcases with hemp | ⟨m, hm_bd, hm_add, hnonemp⟩
  · simp only [hemp, ↓reduceIte, Option.some.injEq, Except.ok.injEq] at hlen
    rw [← hlen, int64_lit_val 0 (by omega)] at hpos; omega
  · simp only [hnonemp, ↓reduceIte, bind, Option.bind] at hlen
    cases hcl : calendarLen r.start r.stop r.step r.years fuel with
    | none => simp [hcl] at hlen
    | some res =>
      rw [hcl] at hlen; dsimp only at hlen
      cases res with
      | error e => simp at hlen
      | ok k =>
        simp only [pure, Option.some.injEq, Except.ok.injEq] at hlen
        rw [rstart, rstep, ryears] at hcl
        have hk : k = i m := calendarLen_at_element a step r.stop years fuel m k ha hstep hs0 hm_bd hm_add hcl
        have hm_le : (m : Int) ≤ 142000000 := by
          have h1 : 1 ≤ (if years then 12 * step.val.natAbs else step.val.natAbs) := by
            have hsp : 1 ≤ step.val.natAbs := Int.natAbs_pos.mpr hs0
            cases years <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
          have := Nat.mul_le_mul_right m h1; omega
        have hlen_eq : length = i ((m : Int) + 1) := by
          rw [← hlen, hk]; apply Subtype.ext
          rw [int64_add_val (i m) (i 1) (by rw [int64_lit_val (m : Int) (by omega), int64_lit_val 1 (by omega)]; omega),
            int64_lit_val (m : Int) (by omega), int64_lit_val 1 (by omega),
            int64_lit_val ((m : Int) + 1) (by omega)]
        have hsub : length - i 1 = i m := by
          rw [hlen_eq]; apply Subtype.ext
          rw [int64_sub_val (i ((m : Int) + 1)) (i 1) (by rw [int64_lit_val ((m : Int) + 1) (by omega), int64_lit_val 1 (by omega)]; omega),
            int64_lit_val ((m : Int) + 1) (by omega), int64_lit_val 1 (by omega),
            int64_lit_val (m : Int) (by omega)]
          omega
        refine ⟨m, hm_bd, hlen_eq, ?_⟩
        unfold rangeElement; rw [rstart, rstep, ryears, hsub]; exact hm_add

theorem LastMatchesIterationReasonable_proven : LastMatchesIterationReasonable := by
  intro a step b years fuel r n xs ha hstep hb _ hcr hlen hpos hcol
  obtain ⟨rstart, _, _, hs0, _⟩ := calendarRange_reasonable_spec a step b years fuel r ha hstep hb hcr
  obtain ⟨m, hm_bd, hn_eq, hre_last⟩ := calendarRange_last_element_reasonable a step b years fuel r n ha hstep hb hcr hlen hpos
  have hab := reasonable_int64_bounds a ha
  have hstart_safe : SafeDay r.start := by rw [rstart]; unfold SafeDay; omega
  obtain ⟨hxslen, hget, _⟩ := collectRange_spec r n xs hstart_safe hcol
  have hm_le : (m : Int) ≤ 142000000 := by
    have hsp : 1 ≤ step.val.natAbs := Int.natAbs_pos.mpr hs0
    have h1 : 1 ≤ (if years then 12 * step.val.natAbs else step.val.natAbs) := by
      cases years
      · exact hsp
      · exact Nat.le_trans hsp (Nat.le_mul_of_pos_left _ (by decide))
    have := Nat.mul_le_mul_right m h1
    omega
  have hntoNat : n.val.toNat = m + 1 := by
    rw [hn_eq, int64_lit_val ((m : Int) + 1) (by omega)]; omega
  have hsub : n - i 1 = i m := by
    rw [hn_eq]; apply Subtype.ext
    rw [int64_sub_val (i ((m : Int) + 1)) (i 1) (by rw [int64_lit_val ((m : Int) + 1) (by omega), int64_lit_val 1 (by omega)]; omega),
      int64_lit_val ((m : Int) + 1) (by omega), int64_lit_val 1 (by omega),
      int64_lit_val (m : Int) (by omega)]
    omega
  obtain ⟨v, hv_re, hv_get⟩ := hget m (by rw [hntoNat]; omega)
  rw [hsub] at hre_last
  rw [hre_last] at hv_re
  have hveq : v = r.stop := (Except.ok.inj hv_re).symm
  rw [hveq] at hv_get
  have hgl : ∀ (l : List I), l.getLast? = l[l.length - 1]? := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      cases t with
      | nil => rfl
      | cons b t' => simpa [List.getLast?] using ih
  rw [hgl xs, hxslen, hntoNat, show m + 1 - 1 = m by omega]
  exact hv_get

theorem MembershipMatchesIterationReasonable_proven : MembershipMatchesIterationReasonable := by
  intro a step b years fuel r n x xs answer ha hstep hb _ _ hcr hlen hcol hcont
  obtain ⟨rstart, rstep, ryears, hs0, _⟩ := calendarRange_reasonable_spec a step b years fuel r ha hstep hb hcr
  have hab := reasonable_int64_bounds a ha
  have hstart_safe : SafeDay r.start := by rw [rstart]; unfold SafeDay; omega
  obtain ⟨hxslen, hget, hmem⟩ := collectRange_spec r n xs hstart_safe hcol
  unfold rangeContains at hcont
  simp only [bind, Option.bind] at hcont
  cases hclx : calendarLen r.start x r.step r.years fuel with
  | none => simp [hclx] at hcont
  | some resx =>
    rw [hclx] at hcont; dsimp only at hcont
    cases resx with
    | error e => simp at hcont
    | ok k =>
      dsimp only at hcont
      rw [hlen] at hcont; dsimp only at hcont
      constructor
      · -- answer = true → x ∈ xs
        intro hans
        by_cases hcond : (k + i 1).val ≥ 1 ∧ k + i 1 ≤ n
        · simp only [eq_true hcond, ↓reduceIte] at hcont
          cases hre : rangeElement r (k + i 1 - i 1) with
          | error e => simp [hre] at hcont
          | ok val =>
            simp only [hre, pure, Option.some.injEq, Except.ok.injEq] at hcont
            rw [← hcont, beq_iff_eq] at hans
            have hle_n : (k + i 1).val ≤ n.val := hcond.2
            let j := (k + i 1).val.toNat - 1
            have hj_lt : j < n.val.toNat := by dsimp only [j]; omega
            have hj_eq : i j = k + i 1 - i 1 := by
              apply Subtype.ext
              have hkb := int64_bounds (k + i 1)
              rw [int64_sub_val (k + i 1) (i 1) (by rw [int64_lit_val 1 (by omega)]; omega),
                int64_lit_val 1 (by omega), int64_lit_val (j : Int) (by dsimp only [j]; omega)]
              dsimp only [j]; omega
            obtain ⟨v, hv_re, hv_get⟩ := hget j hj_lt
            rw [hj_eq, hre] at hv_re
            have hveq : v = x := by rw [← hans]; exact (Except.ok.inj hv_re).symm
            rw [hveq] at hv_get
            obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hv_get
            rw [← heq]
            exact List.getElem_mem hlt
        · simp only [eq_false hcond, ↓reduceIte, pure, Option.some.injEq, Except.ok.injEq] at hcont
          rw [← hcont] at hans; contradiction
      · -- x ∈ xs → answer = true
        intro hxin
        obtain ⟨j, hj_lt, hj_re⟩ := hmem x hxin
        have hpos_n : 0 < n.val := by omega
        obtain ⟨m, hm_bd, hn_eq, _⟩ := calendarRange_last_element_reasonable a step b years fuel r n ha hstep hb hcr hlen hpos_n
        have hm_le : (m : Int) ≤ 142000000 := by
          have hsp : 1 ≤ step.val.natAbs := Int.natAbs_pos.mpr hs0
          have h1 : 1 ≤ (if years then 12 * step.val.natAbs else step.val.natAbs) := by
            cases years
            · exact hsp
            · exact Nat.le_trans hsp (Nat.le_mul_of_pos_left _ (by decide))
          have := Nat.mul_le_mul_right m h1
          omega
        have hntoNat : n.val.toNat = m + 1 := by
          rw [hn_eq, int64_lit_val ((m : Int) + 1) (by omega)]; omega
        have hj_le_m : j ≤ m := by omega
        have hj_bd : (if years then 12 * step.val.natAbs else step.val.natAbs) * j ≤ 142000000 :=
          Nat.le_trans (Nat.mul_le_mul_left _ hj_le_m) hm_bd
        unfold rangeElement at hj_re; rw [rstart, rstep, ryears] at hj_re hclx
        have hk : k = i j := calendarLen_at_element a step x years fuel j k ha hstep hs0 hj_bd hj_re hclx
        have hk1_val : (k + i 1).val = (j : Int) + 1 := by
          rw [hk, int64_add_val (i j) (i 1) (by rw [int64_lit_val (j : Int) (by omega), int64_lit_val 1 (by omega)]; omega),
            int64_lit_val (j : Int) (by omega), int64_lit_val 1 (by omega)]
        have hcond : (k + i 1).val ≥ 1 ∧ k + i 1 ≤ n := by
          refine ⟨by omega, ?_⟩
          change (k + i 1).val ≤ n.val
          rw [hk1_val, hn_eq, int64_lit_val ((m : Int) + 1) (by omega)]; omega
        have hsub : k + i 1 - i 1 = i j := by
          apply Subtype.ext
          rw [int64_sub_val (k + i 1) (i 1) (by rw [hk1_val, int64_lit_val 1 (by omega)]; omega),
            hk1_val, int64_lit_val 1 (by omega), int64_lit_val (j : Int) (by omega)]; omega
        have hre_j : rangeElement r (k + i 1 - i 1) = .ok x := by
          unfold rangeElement; rw [rstart, rstep, ryears, hsub]; exact hj_re
        simp only [eq_true hcond, ↓reduceIte, hre_j, pure, Option.some.injEq, Except.ok.injEq] at hcont
        rw [← hcont, beq_self_eq_true]

end ReasonableCalendarRanges

def entries : List Entry := [
  { id := "dates-ranges-requested-stop", juliaFile := "stdlib/Dates/src/ranges.jl"
    juliaFns := ["Date:Month:Date", "Date:Year:Date", "last"]
    statement := "A calendar range's last element does not pass its requested stop in either increasing or decreasing direction."
    source := "Base range endpoint invariant; ranges.jl:40-61"
    status := .refuted, refutationEvidence := .runtime
    prop := ``RequestedStopBound, thm := some ``requestedStopBound_refuted
    rprop := some ``RequestedStopBoundReasonable, rweaken := some ``RequestedStopBoundReasonable_weaken,
    rstatus := .refuted, rthm := some ``RequestedStopBoundReasonable_refuted
    issue := "not searched"
    notes := "2023-01-31:Month(1):2023-03-28 stores last 2023-03-31; Julia 1.13.2 and 1.15.0-DEV.604 reproduced." },
  { id := "dates-ranges-iteration-length", juliaFile := "stdlib/Dates/src/ranges.jl"
    juliaFns := ["length", "collect", "iterate"]
    statement := "Successful materialization emits exactly max(reported length,0) elements."
    source := "iteration/length consistency invariant; ranges.jl:31,70-71"
    status := .proven, prop := ``IterationLength, thm := some ``iterationLength },
  { id := "dates-ranges-membership-iteration", juliaFile := "stdlib/Dates/src/ranges.jl"
    juliaFns := ["in", "collect", "length"]
    statement := "For every constructed range, membership agrees with successful materialization."
    source := "collection membership invariant; ranges.jl:65-71"
    status := .refuted, refutationEvidence := .runtime, prop := ``MembershipMatchesIteration,
    thm := some ``membershipMatchesIteration_refuted,
    rprop := some ``MembershipMatchesIterationReasonable,
    rweaken := some ``MembershipMatchesIterationReasonable_weaken,
    rstatus := .proven, rthm := some ``MembershipMatchesIterationReasonable_proven,
    issue := "same accessor overflow as bugs/dates-range-last-iteration.yaml",
    notes := "Outside the advertised Date interval, calendar addition can change a date even with zero months. The one-element iterator emits its start directly, while membership uses indexed calendar addition." },
  { id := "dates-ranges-last-iteration", juliaFile := "stdlib/Dates/src/ranges.jl"
    juliaFns := ["last", "collect", "length"]
    statement := "A nonempty constructed range's stored last agrees with its final iterated element."
    source := "range last/indexing consistency invariant; ranges.jl:31,40-71"
    status := .refuted, refutationEvidence := .runtime, prop := ``LastMatchesIteration,
    thm := some ``lastMatchesIteration_refuted,
    rprop := some ``LastMatchesIterationReasonable,
    rweaken := some ``LastMatchesIterationReasonable_weaken,
    rstatus := .proven, rthm := some ``LastMatchesIterationReasonable_proven,
    issue := "same accessor overflow as bugs/dates-range-last-iteration.yaml",
    notes := "Outside the advertised Date interval, a descending one-element range can normalize its stored stop away from the date emitted by iteration." }
]

end JuliaLean.Proofs.Search.dates.Ranges
