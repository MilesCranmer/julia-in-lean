import JuliaLean.stdlib.Dates.src.periods
import JuliaLean.Proofs.Search.dates.Arithmetic
import JuliaLean.Proofs.base.int
import Std
import JuliaLean.Reasonable

set_option maxRecDepth 8192

namespace JuliaLean.Proofs.Search.dates.Periods
open JuliaLean JuliaLean.Dates
open JuliaLean.Reasonable

/-- The Year/Month restriction of CompoundPeriod application. Zero fields
represent absent vector entries, and the constructor orders Year before Month.
stdlib/Dates/src/periods.jl:139-156,361-366:
`sort!(p, rev = true, by = tons ∘ oneunit)`
`if !iszero(p[j])`
`function (+)(x::TimeType, y::CompoundPeriod)`
`    for p in y.periods`
`        x += p`
`    end`
`    return x`
`end`
-/
def applyCalendar (d : I) (p : CalendarPeriod) : Jl I := do
  let d ← if p.years.val = 0 then pure d else addYear d p.years
  if p.months.val = 0 then pure d else addMonth d p.months

/-- The equal-type merging step of CompoundPeriod on its Year/Month slice.
stdlib/Dates/src/periods.jl:144-147:
`while k <= n && typeof(p[j]) == typeof(p[k])`
`    p[j] += p[k]`
`    k += 1`
`end`
The two fields stand for the two independently merged sorted runs.
-/
def mergeCalendar (p q : CalendarPeriod) : CalendarPeriod :=
  ⟨p.years+q.years, p.months+q.months⟩

def CompoundEmptyIdentity : Prop := ∀ d : I,
    applyCalendar d ⟨i 0, i 0⟩ = .ok d
theorem compoundEmptyIdentity : CompoundEmptyIdentity := by
  intro d
  rfl

def CompoundMergeCommutative : Prop := ∀ p q : CalendarPeriod,
    mergeCalendar p q = mergeCalendar q p
theorem compoundMergeCommutative : CompoundMergeCommutative := by
  intro p q
  have h (x y : I) : x+y = y+x := by
    apply Subtype.ext
    change wrapInt .i64 (x.val+y.val) = wrapInt .i64 (y.val+x.val)
    rw [Int.add_comm]
  cases p; cases q
  simp only [mergeCalendar, h]

def CompoundMergeZeroIdentity : Prop := ∀ p : CalendarPeriod,
    mergeCalendar p ⟨i 0, i 0⟩ = p
theorem compoundMergeZeroIdentity : CompoundMergeZeroIdentity := by
  intro p
  cases p
  simp [mergeCalendar]

def CalendarCanonicalDurationPreserved : Prop := ∀ p : CalendarPeriod,
    calendarMonths (canonicalCalendar p) = calendarMonths p
theorem calendarCanonicalDurationPreserved_refuted : ¬ CalendarCanonicalDurationPreserved := by
  intro h
  have bad := h ⟨i 9223372036854775807, i 12⟩
  exact (by decide : calendarMonths (canonicalCalendar
    ⟨i 9223372036854775807, i 12⟩) ≠
    calendarMonths ⟨i 9223372036854775807, i 12⟩) bad

def CalendarCanonicalActionPreserved : Prop := ∀ d : I, ∀ p : CalendarPeriod,
    applyCalendar d (canonicalCalendar p) = applyCalendar d p
theorem calendarCanonicalActionPreserved_refuted : ¬ CalendarCanonicalActionPreserved := by
  intro h
  have bad := h (i 737484) ⟨i 1, i (-12)⟩
  exact (by decide : applyCalendar (i 737484) (canonicalCalendar ⟨i 1, i (-12)⟩) ≠
    applyCalendar (i 737484) ⟨i 1, i (-12)⟩) bad

def CalendarCanonicalActionPreservedReasonable : Prop := ∀ (d : I) (p : CalendarPeriod),
    ReasonableJInt d → ReasonableJInt p.years → ReasonableJInt p.months →
    applyCalendar d (canonicalCalendar p) = applyCalendar d p

theorem CalendarCanonicalActionPreservedReasonable_weaken (h : CalendarCanonicalActionPreserved) :
    CalendarCanonicalActionPreservedReasonable :=
  fun d p _ _ _ => h d p

theorem CalendarCanonicalActionPreservedReasonable_refuted :
    ¬ CalendarCanonicalActionPreservedReasonable := by
  intro h
  have bad := h (i 737484) ⟨i 1, i (-12)⟩ (by decide) (by decide) (by decide)
  exact (by decide : applyCalendar (i 737484) (canonicalCalendar ⟨i 1, i (-12)⟩) ≠
    applyCalendar (i 737484) ⟨i 1, i (-12)⟩) bad

def CalendarCanonicalDurationWhenRepresentable : Prop := ∀ p : CalendarPeriod,
    -9223372036854775808 ≤ p.years.val + p.months.val.tdiv 12 →
    p.years.val + p.months.val.tdiv 12 ≤ 9223372036854775807 →
    calendarMonths (canonicalCalendar p) = calendarMonths p

def CalendarCanonicalIdempotent : Prop := ∀ p : CalendarPeriod,
    canonicalCalendar (canonicalCalendar p) = canonicalCalendar p

def CalendarCanonicalMonthSmall : Prop := ∀ p : CalendarPeriod,
    -12 < (canonicalCalendar p).months.val ∧ (canonicalCalendar p).months.val < 12

theorem qrem12_bounds (v : I) :
    -12 < (qrem v 12).val ∧ (qrem v 12).val < 12 := by
  have hlo := Int.lt_tmod_of_pos v.val (by decide : (0:Int) < 12)
  have hhi := Int.tmod_lt_of_pos v.val (by decide : (0:Int) < 12)
  have hv : (qrem v 12).val = v.val.tmod 12 := by
    change wrapInt .i64 (v.val.tmod 12) = v.val.tmod 12
    apply wrapInt_of_inRange
    change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807
    omega
  omega

theorem signedMod12_bounds (v : I) :
    -12 < (signedMod v 12).val ∧ (signedMod v 12).val < 12 := by
  have hlo := Int.emod_nonneg v.val (by decide : (12:Int) ≠ 0)
  have hhi := Int.emod_lt_of_pos v.val (by decide : (0:Int) < 12)
  have hv : (signedMod v 12).val = v.val % 12 := by
    change wrapInt .i64 (v.val % 12) = v.val % 12
    apply wrapInt_of_inRange
    change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807
    omega
  omega

theorem signedModNeg12_bounds (v : I) :
    -12 < (signedMod v (-12)).val ∧ (signedMod v (-12)).val < 12 := by
  have hlo := Int.emod_nonneg (-v.val) (by decide : (12:Int) ≠ 0)
  have hhi := Int.emod_lt_of_pos (-v.val) (by decide : (0:Int) < 12)
  have hv : (signedMod v (-12)).val = -((-v.val) % 12) := by
    change wrapInt .i64 (-((-v.val) % 12)) = -((-v.val) % 12)
    apply wrapInt_of_inRange
    change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807
    omega
  omega

theorem calendarCanonicalMonthSmall : CalendarCanonicalMonthSmall := by
  intro p
  let m := qrem p.months 12
  let y := p.years+qdiv (p.months-m) 12
  let s : Int := if y.val < 0 then -1 else if y.val > 0 then 1
    else if m.val < 0 then -1 else if m.val > 0 then 1 else 0
  have hs : s = -1 ∨ s = 0 ∨ s = 1 := by
    by_cases hn : y.val < 0
    · exact Or.inl (by simp [s, hn])
    · by_cases hp : y.val > 0
      · exact Or.inr (Or.inr (by simp [s, hn, hp]))
      · by_cases hmn : m.val < 0
        · exact Or.inl (by simp [s, hn, hp, hmn])
        · by_cases hmp : m.val > 0
          · exact Or.inr (Or.inr (by simp [s, hn, hp, hmn, hmp]))
          · exact Or.inr (Or.inl (by simp [s, hn, hp, hmn, hmp]))
  have hout : (canonicalCalendar p).months =
      if s = 0 then m else signedMod m (12*s) := by
    change (if s = 0 then (⟨y,m⟩ : CalendarPeriod)
      else ⟨y+qdiv (m-signedMod m (12*s)) 12,signedMod m (12*s)⟩).months = _
    split <;> rfl
  rw [hout]
  rcases hs with hn | hz | hp
  · simpa [hn] using signedModNeg12_bounds m
  · simpa [hz] using qrem12_bounds p.months
  · simpa [hp] using signedMod12_bounds m

def CalendarCanonicalSignCoherence : Prop := ∀ p : CalendarPeriod,
    0 ≤ (canonicalCalendar p).years.val * (canonicalCalendar p).months.val

def CalendarYearAlreadyCanonical : Prop := ∀ y : I,
    canonicalCalendar ⟨y, i 0⟩ = ⟨y, i 0⟩

theorem calendarYearAlreadyCanonical : CalendarYearAlreadyCanonical := by
  intro y
  have hr : qrem (i 0) 12 = i 0 := by decide
  have hd : qdiv (i 0) 12 = i 0 := by decide
  have hmpos : signedMod (i 0) 12 = i 0 := by decide
  have hmneg : signedMod (i 0) (-12) = i 0 := by decide
  unfold canonicalCalendar
  simp only [hr, int64_sub_self, hd, int64_add_zero]
  by_cases hn : y.val < 0
  · simp [hn, hmneg, hd]
  · by_cases hp : y.val > 0
    · simp [hn, hp, hmpos, hd]
    · simp [hn, hp]

theorem calendarCanonicalZero :
    canonicalCalendar ⟨i 0, i 0⟩ = ⟨i 0, i 0⟩ := by decide

private theorem qrem12_value (v : I) :
    (qrem v 12).val = v.val.tmod 12 := by
  have hlo := Int.lt_tmod_of_pos v.val (by decide : (0 : Int) < 12)
  have hhi := Int.tmod_lt_of_pos v.val (by decide : (0 : Int) < 12)
  change wrapInt .i64 (v.val.tmod 12) = v.val.tmod 12
  apply wrapInt_of_inRange
  change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807
  omega

private theorem qdiv12_value (v : I) :
    (qdiv v 12).val = v.val.tdiv 12 := by
  have hv := int64_bounds v
  have hlo := Int.lt_tmod_of_pos v.val (by decide : (0 : Int) < 12)
  have hhi := Int.tmod_lt_of_pos v.val (by decide : (0 : Int) < 12)
  have hqr := Int.tmod_add_mul_tdiv v.val 12
  change wrapInt .i64 (v.val.tdiv 12) = v.val.tdiv 12
  apply wrapInt_of_inRange
  change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807
  omega

private theorem carry12_value (v : I) :
    (qdiv (v - qrem v 12) 12).val = v.val.tdiv 12 := by
  have hv := int64_bounds v
  have hlo := Int.lt_tmod_of_pos v.val (by decide : (0 : Int) < 12)
  have hhi := Int.tmod_lt_of_pos v.val (by decide : (0 : Int) < 12)
  have hqr := Int.tmod_add_mul_tdiv v.val 12
  have hb :
      -9223372036854775808 ≤ v.val - (qrem v 12).val ∧
      v.val - (qrem v 12).val ≤ 9223372036854775807 := by
    rw [qrem12_value]
    by_cases hn : 0 ≤ v.val
    · have hr := Int.tmod_nonneg 12 hn
      omega
    · have hr := Int.tmod_nonneg 12 (by omega : 0 ≤ -v.val)
      rw [Int.neg_tmod] at hr
      omega
  rw [qdiv12_value, int64_sub_val _ _ hb, qrem12_value]
  apply Int.tdiv_eq_of_eq_mul_right (by decide : (12 : Int) ≠ 0)
  omega

private theorem signedMod12_value (v : I) :
    (signedMod v 12).val = v.val % 12 := by
  have hlo := Int.emod_nonneg v.val (by decide : (12 : Int) ≠ 0)
  have hhi := Int.emod_lt_of_pos v.val (by decide : (0 : Int) < 12)
  change wrapInt .i64 (v.val % 12) = v.val % 12
  apply wrapInt_of_inRange
  change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807
  omega

private theorem signedModNeg12_value (v : I) :
    (signedMod v (-12)).val = -((-v.val) % 12) := by
  have hlo := Int.emod_nonneg (-v.val) (by decide : (12 : Int) ≠ 0)
  have hhi := Int.emod_lt_of_pos (-v.val) (by decide : (0 : Int) < 12)
  change wrapInt .i64 (-((-v.val) % 12)) = -((-v.val) % 12)
  apply wrapInt_of_inRange
  change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807
  omega

private theorem positive_adjustment (m : I)
    (hlo : -12 < m.val) (hhi : m.val < 12) :
    (signedMod m 12).val = (if m.val < 0 then m.val + 12 else m.val) ∧
    (qdiv (m - signedMod m 12) 12).val = (if m.val < 0 then -1 else 0) := by
  have hm : (signedMod m 12).val =
      (if m.val < 0 then m.val + 12 else m.val) := by
    rw [signedMod12_value]
    split <;> omega
  refine ⟨hm, ?_⟩
  have hb :
      -9223372036854775808 ≤ m.val - (signedMod m 12).val ∧
      m.val - (signedMod m 12).val ≤ 9223372036854775807 := by
    rw [hm]
    split <;> omega
  rw [qdiv12_value, int64_sub_val _ _ hb, hm]
  by_cases hn : m.val < 0
  · simp only [if_pos hn]
    have he : m.val - (m.val + 12) = (-12 : Int) := by omega
    rw [he]
    decide
  · simp only [if_neg hn]
    simp

private theorem negative_adjustment (m : I)
    (hlo : -12 < m.val) (hhi : m.val < 12) :
    (signedMod m (-12)).val = (if 0 < m.val then m.val - 12 else m.val) ∧
    (qdiv (m - signedMod m (-12)) 12).val = (if 0 < m.val then 1 else 0) := by
  have hm : (signedMod m (-12)).val =
      (if 0 < m.val then m.val - 12 else m.val) := by
    rw [signedModNeg12_value]
    split <;> omega
  refine ⟨hm, ?_⟩
  have hb :
      -9223372036854775808 ≤ m.val - (signedMod m (-12)).val ∧
      m.val - (signedMod m (-12)).val ≤ 9223372036854775807 := by
    rw [hm]
    split <;> omega
  rw [qdiv12_value, int64_sub_val _ _ hb, hm]
  by_cases hp : 0 < m.val
  · simp only [if_pos hp]
    have he : m.val - (m.val - 12) = (12 : Int) := by omega
    rw [he]
    decide
  · simp only [if_neg hp]
    simp

private theorem negative_adjustment_facts (y m : I)
    (hlo : -12 < m.val) (hhi : m.val < 12)
    (hy : y.val ≤ 0) (hstart : 0 < m.val → y.val < 0) :
    let out : CalendarPeriod :=
      ⟨y + qdiv (m - signedMod m (-12)) 12, signedMod m (-12)⟩
    (12 * out.years.val + out.months.val = 12 * y.val + m.val) ∧
      out.years.val ≤ 0 ∧ out.months.val ≤ 0 := by
  have ha := negative_adjustment m hlo hhi
  have hyb := int64_bounds y
  have hb :
      -9223372036854775808 ≤ y.val + (qdiv (m - signedMod m (-12)) 12).val ∧
      y.val + (qdiv (m - signedMod m (-12)) 12).val ≤ 9223372036854775807 := by
    rw [ha.2]
    split <;> omega
  have hsum := int64_add_val y (qdiv (m - signedMod m (-12)) 12) hb
  dsimp only
  rw [hsum, ha.1, ha.2]
  by_cases hp : 0 < m.val
  · simp only [if_pos hp]
    have hys := hstart hp
    constructor
    · omega
    · constructor <;> omega
  · simp only [if_neg hp]
    constructor
    · omega
    · constructor <;> omega

private theorem positive_adjustment_facts (y m : I)
    (hlo : -12 < m.val) (hhi : m.val < 12)
    (hy : 0 ≤ y.val) (hstart : m.val < 0 → 0 < y.val) :
    let out : CalendarPeriod :=
      ⟨y + qdiv (m - signedMod m 12) 12, signedMod m 12⟩
    (12 * out.years.val + out.months.val = 12 * y.val + m.val) ∧
      0 ≤ out.years.val ∧ 0 ≤ out.months.val := by
  have ha := positive_adjustment m hlo hhi
  have hyb := int64_bounds y
  have hb :
      -9223372036854775808 ≤ y.val + (qdiv (m - signedMod m 12) 12).val ∧
      y.val + (qdiv (m - signedMod m 12) 12).val ≤ 9223372036854775807 := by
    rw [ha.2]
    split <;> omega
  have hsum := int64_add_val y (qdiv (m - signedMod m 12) 12) hb
  dsimp only
  rw [hsum, ha.1, ha.2]
  by_cases hn : m.val < 0
  · simp only [if_pos hn]
    have hys := hstart hn
    constructor
    · omega
    · constructor <;> omega
  · simp only [if_neg hn]
    constructor
    · omega
    · constructor <;> omega

private theorem second_pass_facts (y m : I)
    (hlo : -12 < m.val) (hhi : m.val < 12) :
    let s : Int := if y.val < 0 then -1 else if y.val > 0 then 1
      else if m.val < 0 then -1 else if m.val > 0 then 1 else 0
    let out : CalendarPeriod := if s = 0 then ⟨y, m⟩
      else ⟨y + qdiv (m - signedMod m (12 * s)) 12, signedMod m (12 * s)⟩
    (12 * out.years.val + out.months.val = 12 * y.val + m.val) ∧
      ((0 ≤ out.years.val ∧ 0 ≤ out.months.val) ∨
       (out.years.val ≤ 0 ∧ out.months.val ≤ 0)) := by
  let s : Int := if y.val < 0 then -1 else if y.val > 0 then 1
    else if m.val < 0 then -1 else if m.val > 0 then 1 else 0
  let out : CalendarPeriod := if s = 0 then ⟨y, m⟩
    else ⟨y + qdiv (m - signedMod m (12 * s)) 12, signedMod m (12 * s)⟩
  change (12 * out.years.val + out.months.val = 12 * y.val + m.val) ∧
    ((0 ≤ out.years.val ∧ 0 ≤ out.months.val) ∨
     (out.years.val ≤ 0 ∧ out.months.val ≤ 0))
  by_cases hyn : y.val < 0
  · have hs : s = -1 := by simp [s, hyn]
    have he : out =
        ⟨y + qdiv (m - signedMod m (-12)) 12, signedMod m (-12)⟩ := by
      simp [out, hs]
    rw [he]
    have h := negative_adjustment_facts y m hlo hhi (by omega) (fun _ => hyn)
    exact ⟨h.1, Or.inr h.2⟩
  · by_cases hyp : y.val > 0
    · have hs : s = 1 := by simp [s, hyn, hyp]
      have he : out =
          ⟨y + qdiv (m - signedMod m 12) 12, signedMod m 12⟩ := by
        simp [out, hs]
      rw [he]
      have h := positive_adjustment_facts y m hlo hhi (by omega) (fun _ => hyp)
      exact ⟨h.1, Or.inl h.2⟩
    · by_cases hmn : m.val < 0
      · have hs : s = -1 := by simp [s, hyn, hyp, hmn]
        have he : out =
            ⟨y + qdiv (m - signedMod m (-12)) 12, signedMod m (-12)⟩ := by
          simp [out, hs]
        rw [he]
        have h := negative_adjustment_facts y m hlo hhi (by omega)
          (by intro hp; omega)
        exact ⟨h.1, Or.inr h.2⟩
      · by_cases hmp : m.val > 0
        · have hs : s = 1 := by simp [s, hyn, hyp, hmn, hmp]
          have he : out =
              ⟨y + qdiv (m - signedMod m 12) 12, signedMod m 12⟩ := by
            simp [out, hs]
          rw [he]
          have h := positive_adjustment_facts y m hlo hhi (by omega)
            (by intro hn; omega)
          exact ⟨h.1, Or.inl h.2⟩
        · have hs : s = 0 := by simp [s, hyn, hyp, hmn, hmp]
          have he : out = ⟨y, m⟩ := by simp [out, hs]
          rw [he]
          exact ⟨rfl, Or.inl ⟨by change 0 ≤ y.val; omega, by change 0 ≤ m.val; omega⟩⟩

private theorem calendar_stage_facts (p : CalendarPeriod) :
    let m := qrem p.months 12
    let y := p.years + qdiv (p.months - m) 12
    (12 * (canonicalCalendar p).years.val + (canonicalCalendar p).months.val =
      12 * y.val + m.val) ∧
    ((0 ≤ (canonicalCalendar p).years.val ∧ 0 ≤ (canonicalCalendar p).months.val) ∨
     ((canonicalCalendar p).years.val ≤ 0 ∧ (canonicalCalendar p).months.val ≤ 0)) := by
  exact second_pass_facts
    (p.years + qdiv (p.months - qrem p.months 12) 12) (qrem p.months 12)
    (qrem12_bounds p.months).1 (qrem12_bounds p.months).2

private theorem qrem12_fixed (v : I) (hlo : -12 < v.val) (hhi : v.val < 12) :
    qrem v 12 = v := by
  apply Subtype.ext
  rw [qrem12_value]
  by_cases hn : 0 ≤ v.val
  · exact Int.tmod_eq_of_lt hn hhi
  · have h : (-v.val).tmod 12 = -v.val :=
      Int.tmod_eq_of_lt (by omega) (by omega)
    rw [Int.neg_tmod] at h
    omega

private theorem signedMod12_fixed (v : I) (hlo : 0 ≤ v.val) (hhi : v.val < 12) :
    signedMod v 12 = v := by
  apply Subtype.ext
  rw [signedMod12_value]
  exact Int.emod_eq_of_lt hlo hhi

private theorem signedModNeg12_fixed (v : I) (hlo : -12 < v.val) (hhi : v.val ≤ 0) :
    signedMod v (-12) = v := by
  apply Subtype.ext
  rw [signedModNeg12_value]
  have h : (-v.val) % 12 = -v.val := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h]
  omega

private theorem calendar_fixed (p : CalendarPeriod)
    (hlo : -12 < p.months.val) (hhi : p.months.val < 12)
    (hs : (0 ≤ p.years.val ∧ 0 ≤ p.months.val) ∨
      (p.years.val ≤ 0 ∧ p.months.val ≤ 0)) :
    canonicalCalendar p = p := by
  have hr := qrem12_fixed p.months hlo hhi
  have hd : qdiv (i 0) 12 = i 0 := by decide
  unfold canonicalCalendar
  simp only [hr, int64_sub_self, hd, int64_add_zero]
  by_cases hyn : p.years.val < 0
  · have hmn : p.months.val ≤ 0 := by rcases hs with hs | hs <;> omega
    have hm := signedModNeg12_fixed p.months hlo hmn
    simp [hyn, hm, int64_sub_self, hd, int64_add_zero]
  · by_cases hyp : p.years.val > 0
    · have hmp : 0 ≤ p.months.val := by rcases hs with hs | hs <;> omega
      have hm := signedMod12_fixed p.months hmp hhi
      simp [hyn, hyp, hm, int64_sub_self, hd, int64_add_zero]
    · by_cases hmn : p.months.val < 0
      · have hm := signedModNeg12_fixed p.months hlo (by omega)
        simp [hyn, hyp, hmn, hm, int64_sub_self, hd, int64_add_zero]
      · by_cases hmp : p.months.val > 0
        · have hm := signedMod12_fixed p.months (by omega) hhi
          simp [hyn, hyp, hmn, hmp, hm, int64_sub_self, hd, int64_add_zero]
        · simp [hyn, hyp, hmn, hmp]

private theorem calendar_duration (p : CalendarPeriod)
    (hlo : -9223372036854775808 ≤ p.years.val + p.months.val.tdiv 12)
    (hhi : p.years.val + p.months.val.tdiv 12 ≤ 9223372036854775807) :
    calendarMonths (canonicalCalendar p) = calendarMonths p := by
  have hs := (calendar_stage_facts p).1
  have hc := carry12_value p.months
  have hb :
      -9223372036854775808 ≤ p.years.val +
        (qdiv (p.months - qrem p.months 12) 12).val ∧
      p.years.val + (qdiv (p.months - qrem p.months 12) 12).val ≤
        9223372036854775807 := by
    rw [hc]
    exact ⟨hlo, hhi⟩
  rw [int64_add_val _ _ hb, hc, qrem12_value] at hs
  have hqr := Int.tmod_add_mul_tdiv p.months.val 12
  unfold calendarMonths
  omega

private theorem calendar_sign (p : CalendarPeriod) :
    0 ≤ (canonicalCalendar p).years.val * (canonicalCalendar p).months.val := by
  rcases (calendar_stage_facts p).2 with hp | hn
  · exact Int.mul_nonneg hp.1 hp.2
  · exact Int.mul_nonneg_of_nonpos_of_nonpos hn.1 hn.2

private theorem calendar_idempotent (p : CalendarPeriod) :
    canonicalCalendar (canonicalCalendar p) = canonicalCalendar p := by
  exact calendar_fixed (canonicalCalendar p)
    (calendarCanonicalMonthSmall p).1 (calendarCanonicalMonthSmall p).2
    (calendar_stage_facts p).2

def CalendarCanonicalDurationPreservedReasonable : Prop :=
  ∀ p : CalendarPeriod, ReasonableJInt p.years → ReasonableJInt p.months →
    calendarMonths (canonicalCalendar p) = calendarMonths p

theorem CalendarCanonicalDurationPreservedReasonable_weaken :
    CalendarCanonicalDurationPreserved → CalendarCanonicalDurationPreservedReasonable :=
  fun h p _ _ => h p

theorem CalendarCanonicalDurationPreservedReasonable_proven :
    CalendarCanonicalDurationPreservedReasonable := by
  intro p hy hm
  have hy' : p.years.val.natAbs ≤ 2147483648 := hy
  have hm' : p.months.val.natAbs ≤ 2147483648 := hm
  have hqr := Int.tmod_add_mul_tdiv p.months.val 12
  have hlo := Int.lt_tmod_of_pos p.months.val (by decide : (0 : Int) < 12)
  have hhi := Int.tmod_lt_of_pos p.months.val (by decide : (0 : Int) < 12)
  exact calendar_duration p (by omega) (by omega)

def CalendarCanonicalDurationWhenRepresentableReasonable : Prop :=
  ∀ p : CalendarPeriod,
    ReasonableJInt p.years → ReasonableJInt p.months →
    -9223372036854775808 ≤ p.years.val + p.months.val.tdiv 12 →
    p.years.val + p.months.val.tdiv 12 ≤ 9223372036854775807 →
    calendarMonths (canonicalCalendar p) = calendarMonths p

theorem CalendarCanonicalDurationWhenRepresentableReasonable_weaken :
    CalendarCanonicalDurationWhenRepresentable →
      CalendarCanonicalDurationWhenRepresentableReasonable := by
  intro h p _ _ hlo hhi
  apply h p hlo hhi

theorem CalendarCanonicalDurationWhenRepresentableReasonable_proven :
    CalendarCanonicalDurationWhenRepresentableReasonable := by
  intro p _ _ hlo hhi
  exact calendar_duration p hlo hhi

theorem calendarCanonicalDurationWhenRepresentable_proven :
    CalendarCanonicalDurationWhenRepresentable := by
  intro p hlo hhi
  exact calendar_duration p hlo hhi

def CalendarCanonicalIdempotentReasonable : Prop :=
  ∀ p : CalendarPeriod,
    ReasonableJInt p.years → ReasonableJInt p.months →
    canonicalCalendar (canonicalCalendar p) = canonicalCalendar p

theorem CalendarCanonicalIdempotentReasonable_weaken :
    CalendarCanonicalIdempotent → CalendarCanonicalIdempotentReasonable := by
  intro h p _ _
  apply h

theorem CalendarCanonicalIdempotentReasonable_proven :
    CalendarCanonicalIdempotentReasonable := by
  intro p _ _
  exact calendar_idempotent p

theorem calendarCanonicalIdempotent_proven : CalendarCanonicalIdempotent := by
  intro p
  exact calendar_idempotent p

def CalendarCanonicalSignCoherenceReasonable : Prop :=
  ∀ p : CalendarPeriod,
    ReasonableJInt p.years → ReasonableJInt p.months →
    0 ≤ (canonicalCalendar p).years.val * (canonicalCalendar p).months.val

theorem CalendarCanonicalSignCoherenceReasonable_weaken :
    CalendarCanonicalSignCoherence → CalendarCanonicalSignCoherenceReasonable := by
  intro h p _ _
  apply h

theorem CalendarCanonicalSignCoherenceReasonable_proven :
    CalendarCanonicalSignCoherenceReasonable := by
  intro p _ _
  exact calendar_sign p

theorem calendarCanonicalSignCoherence_proven : CalendarCanonicalSignCoherence := by
  intro p
  exact calendar_sign p

def entries : List Registry.Entry := [
  { id := "dates-periods-empty-identity", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["+(Date,CompoundPeriod)"], statement := "The empty calendar compound leaves every Date instant unchanged.", source := "invariant; periods.jl:361-366", status := .proven, prop := ``CompoundEmptyIdentity, thm := some ``compoundEmptyIdentity },
  { id := "dates-periods-merge-commutative", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["CompoundPeriod"], statement := "Merging the Year/Month counts of two compounds is independent of their order.", source := "CompoundPeriod constructor docstring: all periods of the same type are added together; periods.jl:144-147,179-182", status := .proven, prop := ``CompoundMergeCommutative, thm := some ``compoundMergeCommutative },
  { id := "dates-periods-merge-zero", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["CompoundPeriod"], statement := "Adding zero counts to the Year/Month compound does not change it.", source := "invariant; periods.jl:144-155", status := .proven, prop := ``CompoundMergeZeroIdentity, thm := some ``compoundMergeZeroIdentity },
  { id := "dates-periods-calendar-duration", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["canonicalize"], statement := "Calendar canonicalization preserves the unbounded total count of months.", source := "canonicalize docstring: reduces the period into canonical form; periods.jl:209-218", status := .refuted, refutationEvidence := .runtime, prop := ``CalendarCanonicalDurationPreserved, thm := some ``calendarCanonicalDurationPreserved_refuted, rprop := some ``CalendarCanonicalDurationPreservedReasonable, rweaken := some ``CalendarCanonicalDurationPreservedReasonable_weaken, rstatus := .proven, rthm := some ``CalendarCanonicalDurationPreservedReasonable_proven, issue := "not searched", notes := "Year(typemax(Int64))+Month(12) becomes Year(typemin(Int64)); integer overflow limitation." },
  { id := "dates-periods-calendar-action", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["canonicalize", "+(Date,CompoundPeriod)"], statement := "Calendar canonicalization preserves the result of applying a compound to any Date.", source := "stronger consistency candidate relating canonicalize docstring and periods.jl:361-366", status := .refuted, refutationEvidence := .runtime, prop := ``CalendarCanonicalActionPreserved, thm := some ``calendarCanonicalActionPreserved_refuted, issue := "not searched", notes := "2020-02-29 + (Year(1),Month(-12)) becomes 2020-02-28; its canonical empty compound leaves 2020-02-29. Calendar clamping is documented; no bug claim."
    rprop := some ``CalendarCanonicalActionPreservedReasonable, rweaken := some ``CalendarCanonicalActionPreservedReasonable_weaken
    rstatus := .refuted, rthm := some ``CalendarCanonicalActionPreservedReasonable_refuted },
  { id := "dates-periods-calendar-duration-bounded", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["canonicalize"], statement := "Calendar canonicalization preserves duration if its first Year carry is representable.", source := "invariant; periods.jl:236-316", status := .proven, prop := ``CalendarCanonicalDurationWhenRepresentable, thm := some ``calendarCanonicalDurationWhenRepresentable_proven, rprop := some ``CalendarCanonicalDurationWhenRepresentableReasonable, rweaken := some ``CalendarCanonicalDurationWhenRepresentableReasonable_weaken, rstatus := .proven, rthm := some ``CalendarCanonicalDurationWhenRepresentableReasonable_proven, notes := "The exact nonoverflowing carry precondition removes the observed boundary failure." },
  { id := "dates-periods-calendar-idempotent", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["canonicalize"], statement := "Canonicalizing the Year/Month compound twice equals canonicalizing it once.", source := "canonicalize canonical-form invariant; periods.jl:236-316", status := .proven, prop := ``CalendarCanonicalIdempotent, thm := some ``calendarCanonicalIdempotent_proven, rprop := some ``CalendarCanonicalIdempotentReasonable, rweaken := some ``CalendarCanonicalIdempotentReasonable_weaken, rstatus := .proven, rthm := some ``CalendarCanonicalIdempotentReasonable_proven },
  { id := "dates-periods-calendar-month-small", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["canonicalize"], statement := "The canonical Month remainder has absolute value strictly less than twelve.", source := "canonicalize docstring: coarser periods absorb large values; periods.jl:209-218", status := .proven, prop := ``CalendarCanonicalMonthSmall, thm := some ``calendarCanonicalMonthSmall },
  { id := "dates-periods-calendar-sign", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["canonicalize"], statement := "Canonical Year and Month counts never have opposite nonzero signs.", source := "canonicalize docstring: periods with opposite signs combine when possible; periods.jl:216-218", status := .proven, prop := ``CalendarCanonicalSignCoherence, thm := some ``calendarCanonicalSignCoherence_proven, rprop := some ``CalendarCanonicalSignCoherenceReasonable, rweaken := some ``CalendarCanonicalSignCoherenceReasonable_weaken, rstatus := .proven, rthm := some ``CalendarCanonicalSignCoherenceReasonable_proven },
  { id := "dates-periods-calendar-year", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["canonicalize"], statement := "Every Year-only compound is already canonical, including both Int64 endpoints.", source := "invariant; coarserperiod at periods.jl:109 and canonicalize at236-316", status := .proven, prop := ``CalendarYearAlreadyCanonical, thm := some ``calendarYearAlreadyCanonical }
]

end JuliaLean.Proofs.Search.dates.Periods



/-!
Source extensions for the arithmetic overloads absent from the supplied
minimal Dates slice. The finite period tags stand for Julia's eleven built-in
period types. Errors from unsupported dispatch are kept separate from counts.
-/

namespace JuliaLean.Proofs.Search.dates.ArithmeticPeriods
open JuliaLean JuliaLean.Dates
open JuliaLean.Reasonable

/-- stdlib/Dates/src/types.jl:52-63:
`for T in (:Year, :Quarter, :Month, :Week, :Day)`
`    @eval struct $T <: DatePeriod`
`        value::Int64`
`        $T(v::Number) = new(v)`
`    end`
`end`
`for T in (:Hour, :Minute, :Second, :Millisecond, :Microsecond, :Nanosecond)`
`    @eval struct $T <: TimePeriod`
`        value::Int64`
`        $T(v::Number) = new(v)`
`    end`
`end`
These tags encode dispatch; each arithmetic method receives its Int64 count.
-/
inductive PeriodKind where
  | year | quarter | month | week | day | hour | minute | second
  | millisecond | microsecond | nanosecond
  deriving Repr, DecidableEq, BEq

def allPeriodKinds : List PeriodKind :=
  [.year,.quarter,.month,.week,.day,.hour,.minute,.second,
    .millisecond,.microsecond,.nanosecond]

/-- base/div.jl:326-341,409-413, positive even divisor specialization:
`(q, r) = divrem(x, y)`
`if x >= 0`
`    if y >= 0`
`        r >= (y÷2) + (isodd(y) | iseven(q)) ? (q+true, r-y) : (q, r)`
`else`
`    if y >= 0`
`        r <= -signed(y÷2) - (isodd(y) | iseven(q)) ? (q-true, r+y) : (q, r)`
`divrem(x, y, rnd)[1]`
Only the two positive even divisors 1000 and 1000000 are used below.
-/
def nearestEvenPositive (n : I) (f : Int) : I :=
  let q := qdiv n f
  let r := qrem n f
  let tie : Int := if f.tmod 2 ≠ 0 ∨ q.val.tmod 2 = 0 then 1 else 0
  if n.val ≥ 0 then
    if r.val ≥ f.tdiv 2 + tie then q+i 1 else q
  else if r.val ≤ -(f.tdiv 2)-tie then q-i 1 else q

/-- stdlib/Dates/src/periods.jl:454-461,472-473:
`toms(c::Nanosecond)  = div(value(c), 1000000, RoundNearest)`
`toms(c::Microsecond) = div(value(c), 1000, RoundNearest)`
`toms(c::Millisecond) = value(c)`
`toms(c::Second)      = 1000 * value(c)`
`toms(c::Minute)      = 60000 * value(c)`
`toms(c::Hour)        = 3600000 * value(c)`
`toms(c::Period)      = 86400000 * days(c)`
`days(c::Day)         = value(c)`
`days(c::Week)        = 7 * value(c)`
Calendar types are handled by their more-specific DateTime overloads, so
this helper returns none for those three dispatch tags.
-/
def fixedMilliseconds (k : PeriodKind) (n : I) : Option I :=
  match k with
  | .week => some (i 86400000*(i 7*n))
  | .day => some (i 86400000*n)
  | .hour => some (i 3600000*n)
  | .minute => some (i 60000*n)
  | .second => some (i 1000*n)
  | .millisecond => some n
  | .microsecond => some (nearestEvenPositive n 1000)
  | .nanosecond => some (nearestEvenPositive n 1000000)
  | _ => none

/-- stdlib/Dates/src/periods.jl:462-464:
`tons(x)              = toms(x) * 1000000`
`tons(x::Microsecond) = value(x) * 1000`
`tons(x::Nanosecond)  = value(x)`
The TimePeriod dispatch in arithmetic.jl:85-86 excludes calendar and day types.
-/
def timeNanoseconds (k : PeriodKind) (n : I) : Option I :=
  match k with
  | .hour => some ((i 3600000*n)*i 1000000)
  | .minute => some ((i 60000*n)*i 1000000)
  | .second => some ((i 1000*n)*i 1000000)
  | .millisecond => some (n*i 1000000)
  | .microsecond => some (n*i 1000)
  | .nanosecond => some n
  | _ => none

/-- stdlib/Dates/src/periods.jl:395-420, Quarter-to-Month specialization:
`N *= nc`
`vmax = typemax(Int64) ÷ N`
`vmin = typemin(Int64) ÷ N`
`$vmin ≤ value(x) ≤ $vmax || throw(InexactError(:convert, $T, x))`
`return $T(value(x) * $N)`
`define_conversions([(:Year, 4), (:Quarter, 3), (:Month, 1)])`
-/
def quarterMonths (n : I) : Jl I :=
  if -3074457345618258602 ≤ n.val ∧ n.val ≤ 3074457345618258602 then
    pure (n*i 3)
  else throw (.inexactError "convert")

/-- stdlib/Dates/src/arithmetic.jl:37-40:
`function (-)(dt::Date,y::Year)`
`    oy, m, d = yearmonthday(dt); ny = oy - value(y); ld = daysinmonth(ny, m)`
`    return Date(ny, m, d <= ld ? d : ld)`
`end`
-/
def subtractYear (d n : I) : Jl I := do
  let c := yearmonthday d
  let ny := c.y-n
  let ld ← daysinmonth ny c.m
  date ⟨ny,c.m,if c.d ≤ ld then c.d else ld⟩

/-- stdlib/Dates/src/arithmetic.jl:29-31,56-61,75,79,81:
`(+)(x::Date, y::Quarter) = x + Month(y)`
`(+)(x::Date, y::Week) = return Date(UTD(value(x) + 7 * value(y)))`
`(+)(x::Date, y::Day)  = return Date(UTD(value(x) + value(y)))`
Year and Month call the supplied source mirrors. No Date+TimePeriod method
exists in the pinned source, so those tags produce MethodError.
-/
def dateAddPeriod (d : I) (k : PeriodKind) (n : I) : Jl I := do
  match k with
  | .year => addYear d n
  | .quarter => addMonth d (← quarterMonths n)
  | .month => addMonth d n
  | .week => pure (d+i 7*n)
  | .day => pure (d+n)
  | _ => throw (.methodError "+")

/-- stdlib/Dates/src/arithmetic.jl:37-40,69-74,76,80,82:
`(-)(x::Date, y::Quarter) = x - Month(y)`
`(-)(x::Date, y::Week) = return Date(UTD(value(x) - 7 * value(y)))`
`(-)(x::Date, y::Day)  = return Date(UTD(value(x) - value(y)))`
-/
def dateSubPeriod (d : I) (k : PeriodKind) (n : I) : Jl I := do
  match k with
  | .year => subtractYear d n
  | .quarter => subMonth d (← quarterMonths n)
  | .month => subMonth d n
  | .week => pure (d-i 7*n)
  | .day => pure (d-n)
  | _ => throw (.methodError "-")

/-- stdlib/Dates/src/accessors.jl:143-146:
`hour(dt::DateTime)   = mod(fld(value(dt), 3600000), 24)`
`minute(dt::DateTime) = mod(fld(value(dt), 60000), 60)`
`second(dt::DateTime) = mod(fld(value(dt), 1000), 60)`
`millisecond(dt::DateTime) = mod(value(dt), 1000)`
-/
def clockOfDateTime (d : I) : Clock :=
  { h := qmod (qfld d 3600000) 24, mi := qmod (qfld d 60000) 60,
    s := qmod (qfld d 1000) 60, ms := qmod d 1000 }

/-- stdlib/Dates/src/arithmetic.jl:25-27,49-53,77,83; accessors.jl:132:
`days(dt::DateTime) = fld(value(dt), 86400000)`
`oy, m, d = yearmonthday(dt); ny = oy + value(y); ld = daysinmonth(ny, m)`
`return DateTime(ny, m, d <= ld ? d : ld, hour(dt), minute(dt), second(dt), millisecond(dt))`
`ny = yearwrap(y, m, value(z))`
`mm = monthwrap(m, value(z)); ld = daysinmonth(ny, mm)`
`return DateTime(ny, mm, d <= ld ? d : ld, hour(dt), minute(dt), second(dt), millisecond(dt))`
`(+)(x::DateTime, y::Quarter) = x + Month(y)`
`(+)(x::DateTime, y::Period) = return DateTime(UTM(value(x) + toms(y)))`
-/
def dateTimeAddPeriod (d : I) (k : PeriodKind) (n : I) : Jl I := do
  let c := yearmonthday (qfld d 86400000)
  match k with
  | .year => datetime (← yearParts c n) (clockOfDateTime d)
  | .quarter => datetime (← monthParts c (← quarterMonths n)) (clockOfDateTime d)
  | .month => datetime (← monthParts c n) (clockOfDateTime d)
  | _ =>
    match fixedMilliseconds k n with
    | some delta => pure (d+delta)
    | none => throw (.methodError "+")

/-- stdlib/Dates/src/arithmetic.jl:33-35,63-67,78,84:
`oy, m, d = yearmonthday(dt); ny = oy - value(y); ld = daysinmonth(ny, m)`
`return DateTime(ny, m, d <= ld ? d : ld, hour(dt), minute(dt), second(dt), millisecond(dt))`
`ny = yearwrap(y, m, -value(z))`
`mm = monthwrap(m, -value(z)); ld = daysinmonth(ny, mm)`
`return DateTime(ny, mm, d <= ld ? d : ld, hour(dt), minute(dt), second(dt), millisecond(dt))`
`(-)(x::DateTime, y::Quarter) = x - Month(y)`
`(-)(x::DateTime, y::Period) = return DateTime(UTM(value(x) - toms(y)))`
-/
def dateTimeSubPeriod (d : I) (k : PeriodKind) (n : I) : Jl I := do
  let c := yearmonthday (qfld d 86400000)
  match k with
  | .year =>
    let ny := c.y-n
    let ld ← daysinmonth ny c.m
    datetime ⟨ny,c.m,if c.d ≤ ld then c.d else ld⟩ (clockOfDateTime d)
  | .quarter => datetime (← monthParts c (-(← quarterMonths n))) (clockOfDateTime d)
  | .month => datetime (← monthParts c (-n)) (clockOfDateTime d)
  | _ =>
    match fixedMilliseconds k n with
    | some delta => pure (d-delta)
    | none => throw (.methodError "-")

/-- stdlib/Dates/src/arithmetic.jl:85:
`(+)(x::Time, y::TimePeriod) = return Time(Nanosecond(value(x) + tons(y)))`
-/
def timeAddPeriod (d : I) (k : PeriodKind) (n : I) : Jl I :=
  match timeNanoseconds k n with
  | some delta => pure (timeOfNs (d+delta))
  | none => throw (.methodError "+")

/-- stdlib/Dates/src/arithmetic.jl:86:
`(-)(x::Time, y::TimePeriod) = return Time(Nanosecond(value(x) - tons(y)))`
-/
def timeSubPeriod (d : I) (k : PeriodKind) (n : I) : Jl I :=
  match timeNanoseconds k n with
  | some delta => pure (timeOfNs (d-delta))
  | none => throw (.methodError "-")

/-- stdlib/Dates/src/periods.jl:75-77:
`for op in (:+, :-, :lcm, :gcd)`
`    @eval ($op)(x::P, y::P) where {P<:Period} = P(($op)(value(x), value(y)))`
`end`
The kind is retained by construction.
-/
def periodAdd (k : PeriodKind) (a b : I) : PeriodKind × I := (k,a+b)

/-- stdlib/Dates/src/periods.jl:75-77, the subtraction instance:
`for op in (:+, :-, :lcm, :gcd)`
`    @eval ($op)(x::P, y::P) where {P<:Period} = P(($op)(value(x), value(y)))`
`end`
-/
def periodSub (k : PeriodKind) (a b : I) : PeriodKind × I := (k,a-b)

def AllPeriodCancellation : Prop := ∀ k a b,
    periodSub k (periodAdd k a b).2 b = (k,a)
theorem allPeriodCancellation : AllPeriodCancellation := by
  intro k a b
  simp only [periodAdd,periodSub,int64_add_sub_cancel]

def WeekCancellation : Prop := ∀ d n out,
    dateAddPeriod d .week n = .ok out → dateSubPeriod out .week n = .ok d
theorem weekCancellation : WeekCancellation := by
  intro d n out h
  simp only [dateAddPeriod,jl_pure,Except.ok.injEq] at h
  subst out
  simp only [dateSubPeriod,jl_pure,int64_add_sub_cancel]

def AllTimePeriodsNormalized : Prop := ∀ d k n out,
    timeAddPeriod d k n = .ok out →
    0 ≤ out.val ∧ out.val < 86400000000000
theorem allTimePeriodsNormalized : AllTimePeriodsNormalized := by
  intro d k n out h
  unfold timeAddPeriod at h
  cases he : timeNanoseconds k n with
  | none => simp [he] at h
  | some delta =>
    simp [he] at h
    subst out
    exact qmod_bounds_of_pos (d+delta) 86400000000000 (by decide) (by decide)

def FixedDateTimeCancellation : Prop := ∀ d k n out,
    k ≠ .year → k ≠ .quarter → k ≠ .month →
    dateTimeAddPeriod d k n = .ok out → dateTimeSubPeriod out k n = .ok d
theorem fixedDateTimeCancellation : FixedDateTimeCancellation := by
  intro d k n out hy hq hm h
  cases k <;> simp_all [dateTimeAddPeriod,dateTimeSubPeriod,fixedMilliseconds]
  all_goals
    subst out
    exact int64_add_sub_cancel _ _

def MicrosecondRoundingErrorBound : Prop := ∀ n : I,
    -500 ≤ 1000*(nearestEvenPositive n 1000).val-n.val ∧
    1000*(nearestEvenPositive n 1000).val-n.val ≤ 500

def NanosecondRoundingErrorBound : Prop := ∀ n : I,
    -500000 ≤ 1000000*(nearestEvenPositive n 1000000).val-n.val ∧
    1000000*(nearestEvenPositive n 1000000).val-n.val ≤ 500000

def MicrosecondTiesEven : Prop := ∀ n : I,
    n.val.tmod 1000 = 500 ∨ n.val.tmod 1000 = -500 →
    (nearestEvenPositive n 1000).val.tmod 2 = 0

def NanosecondTiesEven : Prop := ∀ n : I,
    n.val.tmod 1000000 = 500000 ∨ n.val.tmod 1000000 = -500000 →
    (nearestEvenPositive n 1000000).val.tmod 2 = 0

theorem nearestEvenPositive_facts (n : I) (f : Int)
    (hf : f = 1000 ∨ f = 1000000) :
    (-(f/2) ≤ f*(nearestEvenPositive n f).val-n.val ∧
      f*(nearestEvenPositive n f).val-n.val ≤ f/2) ∧
    ((n.val.tmod f = f/2 ∨ n.val.tmod f = -(f/2)) →
      (nearestEvenPositive n f).val.tmod 2 = 0) := by
  let q := n.val.tdiv f
  let r := n.val.tmod f
  have hfpos : 0 < f := by omega
  have hfmax : f ≤ 1000000 := by omega
  have hn := int64_bounds n
  have hlo : -f < r := Int.lt_tmod_of_pos n.val hfpos
  have hhi : r < f := Int.tmod_lt_of_pos n.val hfpos
  have hqr : r+f*q = n.val := Int.tmod_add_mul_tdiv n.val f
  have hq : -9223372036854775807 ≤ q ∧ q ≤ 9223372036854775806 := by
    rcases hf with hf | hf <;> subst f <;> omega
  have hqv : (qdiv n f).val = q := by
    change wrapInt .i64 q = q
    apply wrapInt_of_inRange
    change -9223372036854775808 ≤ q ∧ q ≤ 9223372036854775807
    omega
  have hrv : (qrem n f).val = r := by
    change wrapInt .i64 r = r
    apply wrapInt_of_inRange
    change -9223372036854775808 ≤ r ∧ r ≤ 9223372036854775807
    omega
  have hone : (i 1).val = 1 := by decide
  have hplus : (qdiv n f+i 1).val = q+1 := by
    rw [int64_add_val _ _ (by rw [hqv,hone]; omega),hqv,hone]
  have hminus : (qdiv n f-i 1).val = q-1 := by
    rw [int64_sub_val _ _ (by rw [hqv,hone]; omega),hqv,hone]
  have hfEven : f.tmod 2 = 0 := by
    rcases hf with hf | hf <;> rw [hf] <;> decide
  have hhalf : f.tdiv 2 = f/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have parity (z : Int) : z.tmod 2 = 0 ↔ z % 2 = 0 := by
    rw [← Int.dvd_iff_tmod_eq_zero,Int.dvd_iff_emod_eq_zero]
  have hrpos : 0 ≤ n.val → 0 ≤ r := fun h => Int.tmod_nonneg f h
  have hrneg : n.val < 0 → r ≤ 0 := by
    intro h
    have hm := Int.tmod_nonneg f (by omega : 0 ≤ -n.val)
    rw [Int.neg_tmod] at hm
    change 0 ≤ -r at hm
    omega
  unfold nearestEvenPositive
  simp only [hqv,hrv,hfEven,hhalf,parity]
  by_cases hs : 0 ≤ n.val
  · have hrs := hrpos hs
    by_cases he : q % 2 = 0
    · simp [hs,he]
      split
      all_goals
        simp only [hplus,hqv]
        rcases hf with hf | hf <;> subst f <;> omega
    · simp [hs,he]
      split
      all_goals
        simp only [hplus,hqv]
        rcases hf with hf | hf <;> subst f <;> omega
  · have hrs := hrneg (by omega)
    by_cases he : q % 2 = 0
    · simp [hs,he]
      split
      all_goals
        simp only [hminus,hqv]
        rcases hf with hf | hf <;> subst f <;> omega
    · simp [hs,he]
      split
      all_goals
        simp only [hminus,hqv]
        rcases hf with hf | hf <;> subst f <;> omega

theorem microsecondRoundingErrorBound : MicrosecondRoundingErrorBound := by
  intro n
  exact (nearestEvenPositive_facts n 1000 (Or.inl rfl)).1

theorem nanosecondRoundingErrorBound : NanosecondRoundingErrorBound := by
  intro n
  exact (nearestEvenPositive_facts n 1000000 (Or.inr rfl)).1

theorem microsecondTiesEven : MicrosecondTiesEven := by
  intro n h
  exact (nearestEvenPositive_facts n 1000 (Or.inl rfl)).2 h

theorem nanosecondTiesEven : NanosecondTiesEven := by
  intro n h
  exact (nearestEvenPositive_facts n 1000000 (Or.inr rfl)).2 h

def DateTimeCalendarPreservesClock : Prop := ∀ d k n out,
    k = .year ∨ k = .quarter ∨ k = .month →
    dateTimeAddPeriod d k n = .ok out →
    clockOfDateTime out = clockOfDateTime d

theorem dateTimeCalendarPreservesClock_refuted : ¬ DateTimeCalendarPreservesClock := by
  intro h
  have bad := h (i 63082413296789) .year (i 9223372036854775807)
    (i 63050915312789) (Or.inl rfl) (by decide)
  exact (by decide : clockOfDateTime (i 63050915312789) ≠
    clockOfDateTime (i 63082413296789)) bad

def DateTimeCalendarPreservesClockReasonable : Prop := ∀ d k n out,
    ReasonableJInt d → ReasonableJInt n →
    k = .year ∨ k = .quarter ∨ k = .month →
    dateTimeAddPeriod d k n = .ok out →
    clockOfDateTime out = clockOfDateTime d

theorem DateTimeCalendarPreservesClockReasonable_weaken :
    DateTimeCalendarPreservesClock → DateTimeCalendarPreservesClockReasonable :=
  fun h d k n out _ _ hk he => h d k n out hk he

theorem DateTimeCalendarPreservesClockReasonable_refuted :
    ¬ DateTimeCalendarPreservesClockReasonable := by
  intro h
  let d := i 86400000
  let n := i 300000000
  let out := i (-8979658473623151616)
  have hadd : dateTimeAddPeriod d .year n = .ok out := by decide +kernel
  have hclock : clockOfDateTime out ≠ clockOfDateTime d := by decide +kernel
  exact hclock (h d .year n out (by decide) (by decide) (.inl rfl) hadd)

def entries : List Registry.Entry := [
  { id := "dates-arithmetic-every-period-cancellation", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["+(P,P)","-(P,P)"], statement := "Same-type addition and subtraction cancel for all eleven built-in period types and all Int64 counts.", source := "invariant; periods.jl:75-77", status := .proven, prop := ``AllPeriodCancellation, thm := some ``allPeriodCancellation },
  { id := "dates-arithmetic-week-cancellation", juliaFile := "stdlib/Dates/src/arithmetic.jl", juliaFns := ["+(Date,Week)","-(Date,Week)"], statement := "Week addition and subtraction cancel, including wrapped conversions and all Int64 endpoints.", source := "invariant; arithmetic.jl:79-80", status := .proven, prop := ``WeekCancellation, thm := some ``weekCancellation },
  { id := "dates-arithmetic-every-time-period-normalized", juliaFile := "stdlib/Dates/src/arithmetic.jl", juliaFns := ["+(Time,TimePeriod)"], statement := "Every successful built-in TimePeriod addition produces a normalized time of day.", source := "invariant; arithmetic.jl:85", status := .proven, prop := ``AllTimePeriodsNormalized, thm := some ``allTimePeriodsNormalized },
  { id := "dates-arithmetic-fixed-datetime-cancellation", juliaFile := "stdlib/Dates/src/arithmetic.jl", juliaFns := ["+(DateTime,Period)","-(DateTime,Period)"], statement := "Addition and subtraction cancel for all eight fixed-period types, including submillisecond rounding and Int64 endpoints.", source := "invariant; arithmetic.jl:83-84", status := .proven, prop := ``FixedDateTimeCancellation, thm := some ``fixedDateTimeCancellation },
  { id := "dates-arithmetic-microsecond-error", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["toms(Microsecond)"], statement := "Millisecond conversion differs from a Microsecond count by at most 500 microseconds over all Int64 inputs.", source := "periods.jl:455 RoundNearest call", status := .proven, prop := ``MicrosecondRoundingErrorBound, thm := some ``microsecondRoundingErrorBound },
  { id := "dates-arithmetic-nanosecond-error", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["toms(Nanosecond)"], statement := "Millisecond conversion differs from a Nanosecond count by at most 500000 nanoseconds over all Int64 inputs.", source := "periods.jl:454 RoundNearest call", status := .proven, prop := ``NanosecondRoundingErrorBound, thm := some ``nanosecondRoundingErrorBound },
  { id := "dates-arithmetic-microsecond-ties", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["toms(Microsecond)"], statement := "Microsecond half-millisecond ties round to the even millisecond count.", source := "periods.jl:455; base/div.jl:326-341 RoundNearest", status := .proven, prop := ``MicrosecondTiesEven, thm := some ``microsecondTiesEven },
  { id := "dates-arithmetic-nanosecond-ties", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["toms(Nanosecond)"], statement := "Nanosecond half-millisecond ties round to the even millisecond count.", source := "periods.jl:454; base/div.jl:326-341 RoundNearest", status := .proven, prop := ``NanosecondTiesEven, thm := some ``nanosecondTiesEven },
  { id := "dates-arithmetic-calendar-clock", juliaFile := "stdlib/Dates/src/arithmetic.jl", juliaFns := ["+(DateTime,Year)","+(DateTime,Quarter)","+(DateTime,Month)"], statement := "Successful calendar additions preserve DateTime clock fields.", source := "invariant; arithmetic.jl:25-27,49-53,77", status := .refuted, refutationEvidence := .runtime, prop := ``DateTimeCalendarPreservesClock, thm := some ``dateTimeCalendarPreservesClock_refuted, issue := "not searched",
    rprop := some ``DateTimeCalendarPreservesClockReasonable, rweaken := some ``DateTimeCalendarPreservesClockReasonable_weaken,
    rstatus := .refuted, rthm := some ``DateTimeCalendarPreservesClockReasonable_refuted,
    notes := "DateTime(1,1,1)+Year(300_000_000) shifts midnight to 09:34:08.384 because DateTime reconstruction overflows." }
]

end JuliaLean.Proofs.Search.dates.ArithmeticPeriods



/-!
The Year/Quarter subdomain of CompoundPeriod is a second independent source
slice. Counts have already been merged by type. A zero field represents an
omitted vector entry, exactly as in the supplied Year/Month slice.

The absence of a Quarter specialization in coarserperiod is observable. Both
Year and Quarter use the generic factor-one method, so neither pass carries
between these types. This file retains the factor-one branches explicitly.
-/

namespace JuliaLean.Proofs.Search.dates.PeriodsQuarter
open JuliaLean JuliaLean.Dates

/-- stdlib/Dates/src/periods.jl:131-164, the same normalized two-field vector
representation as CalendarPeriod, with Quarter replacing Month.
`sort!(p, rev = true, by = tons ∘ oneunit)`
`while k <= n && typeof(p[j]) == typeof(p[k])`
`    p[j] += p[k]`
`    k += 1`
`end`
`if !iszero(p[j])`
`    p[i] = p[j]`
`    i += 1`
`end`
-/
structure YearQuarterPeriod where
  years : I
  quarters : I
  deriving Repr, DecidableEq

/-- stdlib/Dates/src/periods.jl:109,251-257,299-305:
`coarserperiod(::Type{P}) where {P<:Period} = (P, 1)`
`v0 = f == 1 ? v : rem(v, f)`
`v0 != 0 && push!(pc, P(v0))`
`if v != v0`
`    P = Pc`
`    v = div(v - v0, f)`
`v0 = f == 1 ? v : mod(v, f * s)`
`v0 != 0 && push!(pc, P(v0))`
`if v != v0`
`    P = Pc`
`    v = div(v - v0, f)`
For a factor-one type, both carry conditions are false. A zero value stands
for no vector entry. The second-pass group contains only this one type.
-/
def canonicalTerminalCount (v : I) : I :=
  let first := if (1 : Int) = 1 then v else qrem v 1
  let s : Int := if first.val < 0 then -1 else if first.val > 0 then 1 else 0
  if (1 : Int) = 1 then first else signedMod first (1*s)

/-- stdlib/Dates/src/periods.jl:109-117,236-316. The generic coarserperiod
method applies to both Year and Quarter; the listed specializations cover
Nanosecond through Day and Month only.
`coarserperiod(::Type{P}) where {P<:Period} = (P, 1)`
`coarserperiod(::Type{Month}) = (Year, 12)`
`return CompoundPeriod(p)`
The two factor-one groups therefore run independently in the two passes.
-/
def canonicalYearQuarter (p : YearQuarterPeriod) : YearQuarterPeriod :=
  ⟨canonicalTerminalCount p.years,canonicalTerminalCount p.quarters⟩

def QuarterCanonicalRemainderSmall : Prop := ∀ p : YearQuarterPeriod,
    -4 < (canonicalYearQuarter p).quarters.val ∧
    (canonicalYearQuarter p).quarters.val < 4
theorem quarterCanonicalRemainderSmall_refuted : ¬ QuarterCanonicalRemainderSmall := by
  intro h
  have bad := h ⟨i 0,i 4⟩
  exact (by decide : ¬ (-4 < (canonicalYearQuarter ⟨i 0,i 4⟩).quarters.val ∧
    (canonicalYearQuarter ⟨i 0,i 4⟩).quarters.val < 4)) bad

def YearQuarterCanonicalSignsCombined : Prop := ∀ p : YearQuarterPeriod,
    0 ≤ (canonicalYearQuarter p).years.val * (canonicalYearQuarter p).quarters.val
theorem yearQuarterCanonicalSignsCombined_refuted : ¬ YearQuarterCanonicalSignsCombined := by
  intro h
  have bad := h ⟨i 1,i (-4)⟩
  exact (by decide : ¬ (0 ≤ (canonicalYearQuarter ⟨i 1,i (-4)⟩).years.val *
    (canonicalYearQuarter ⟨i 1,i (-4)⟩).quarters.val)) bad

def QuarterCanonicalRemainderSmallReasonable : Prop := ∀ p : YearQuarterPeriod,
    JuliaLean.Reasonable.ReasonableJInt p.years → JuliaLean.Reasonable.ReasonableJInt p.quarters →
    -4 < (canonicalYearQuarter p).quarters.val ∧
    (canonicalYearQuarter p).quarters.val < 4

theorem QuarterCanonicalRemainderSmallReasonable_weaken (h : QuarterCanonicalRemainderSmall) :
    QuarterCanonicalRemainderSmallReasonable :=
  fun p _ _ => h p

theorem QuarterCanonicalRemainderSmallReasonable_refuted :
    ¬ QuarterCanonicalRemainderSmallReasonable := by
  intro h
  have bad := h ⟨i 0, i 4⟩ (by decide) (by decide)
  exact (by decide : ¬ (-4 < (canonicalYearQuarter ⟨i 0, i 4⟩).quarters.val ∧
    (canonicalYearQuarter ⟨i 0, i 4⟩).quarters.val < 4)) bad

def YearQuarterCanonicalSignsCombinedReasonable : Prop := ∀ p : YearQuarterPeriod,
    JuliaLean.Reasonable.ReasonableJInt p.years → JuliaLean.Reasonable.ReasonableJInt p.quarters →
    0 ≤ (canonicalYearQuarter p).years.val * (canonicalYearQuarter p).quarters.val

theorem YearQuarterCanonicalSignsCombinedReasonable_weaken (h : YearQuarterCanonicalSignsCombined) :
    YearQuarterCanonicalSignsCombinedReasonable :=
  fun p _ _ => h p

theorem YearQuarterCanonicalSignsCombinedReasonable_refuted :
    ¬ YearQuarterCanonicalSignsCombinedReasonable := by
  intro h
  have bad := h ⟨i 1, i (-4)⟩ (by decide) (by decide)
  exact (by decide : ¬ (0 ≤ (canonicalYearQuarter ⟨i 1, i (-4)⟩).years.val *
    (canonicalYearQuarter ⟨i 1, i (-4)⟩).quarters.val)) bad

def YearQuarterCanonicalIdempotent : Prop := ∀ p : YearQuarterPeriod,
    canonicalYearQuarter (canonicalYearQuarter p) = canonicalYearQuarter p
theorem yearQuarterCanonicalIdempotent : YearQuarterCanonicalIdempotent := by
  intro p
  rfl

def YearQuarterDurationPreserved : Prop := ∀ p : YearQuarterPeriod,
    4*(canonicalYearQuarter p).years.val + (canonicalYearQuarter p).quarters.val =
    4*p.years.val + p.quarters.val
theorem yearQuarterDurationPreserved : YearQuarterDurationPreserved := by
  intro p
  rfl

def entries : List Registry.Entry := [
  { id := "dates-periods-quarter-coarsening", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["canonicalize(Quarter)","canonicalize(CompoundPeriod)"], statement := "Canonicalization leaves fewer than four residual quarters when years and quarters are the only types.", source := "canonicalize docstring periods.jl:209-218 says any sufficiently large period is partly expressed in a coarser one; Year/Quarter conversion factors are explicit at395-420", status := .refuted, refutationEvidence := .runtime, prop := ``QuarterCanonicalRemainderSmall, thm := some ``quarterCanonicalRemainderSmall_refuted, issue := "not searched", notes := "Quarter(4) remains four quarters although Year(Quarter(4)) succeeds with one year. No documented Quarter exception located in the pinned docstring. This is a documentation-versus-implementation candidate."
    rprop := some ``QuarterCanonicalRemainderSmallReasonable, rweaken := some ``QuarterCanonicalRemainderSmallReasonable_weaken
    rstatus := .refuted, rthm := some ``QuarterCanonicalRemainderSmallReasonable_refuted },
  { id := "dates-periods-quarter-signs", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["canonicalize(CompoundPeriod)"], statement := "Canonicalization combines opposite Year and Quarter signs when these convertible units occur together.", source := "canonicalize docstring periods.jl:216-218: periods with opposite signs will be combined when possible; conversion chain at420", status := .refuted, refutationEvidence := .runtime, prop := ``YearQuarterCanonicalSignsCombined, thm := some ``yearQuarterCanonicalSignsCombined_refuted, issue := "not searched", notes := "Year(1)+Quarter(-4) remains mixed-sign instead of becoming empty. Generic coarserperiod(Quarter) has factor1."
    rprop := some ``YearQuarterCanonicalSignsCombinedReasonable, rweaken := some ``YearQuarterCanonicalSignsCombinedReasonable_weaken
    rstatus := .refuted, rthm := some ``YearQuarterCanonicalSignsCombinedReasonable_refuted },
  { id := "dates-periods-quarter-idempotent", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["canonicalize(CompoundPeriod)"], statement := "Canonicalization is idempotent on the complete Year/Quarter slice.", source := "canonical-form invariant; periods.jl:236-316", status := .proven, prop := ``YearQuarterCanonicalIdempotent, thm := some ``yearQuarterCanonicalIdempotent },
  { id := "dates-periods-quarter-duration", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["canonicalize(CompoundPeriod)"], statement := "Canonicalization preserves the unbounded total number of quarters on the complete Year/Quarter slice.", source := "canonicalize preservation invariant; periods.jl:236-316", status := .proven, prop := ``YearQuarterDurationPreserved, thm := some ``yearQuarterDurationPreserved }
]

end JuliaLean.Proofs.Search.dates.PeriodsQuarter



namespace JuliaLean.Proofs.Search.dates.PeriodsCompound
open JuliaLean JuliaLean.Dates
open JuliaLean.Reasonable
open JuliaLean.Proofs.Search.dates.ArithmeticPeriods

/-- stdlib/Dates/src/types.jl:52-63:
`@eval struct $T <: DatePeriod`
`    value::Int64`
`@eval struct $T <: TimePeriod`
`    value::Int64`
An element of the constructor's `Vector{Period}`, restricted to the eleven
built-in types. Storage aliasing is outside this immutable value model.
-/
structure BuiltinPeriod where
  kind : PeriodKind
  count : I
  deriving Repr, DecidableEq, BEq

/-- stdlib/Dates/src/periods.jl:139-140,454-475:
`sort!(p, rev = true, by = tons ∘ oneunit)`
`days(c::Year)        = 365.2425 * value(c)`
`days(c::Quarter)     = 91.310625 * value(c)`
`days(c::Month)       = 30.436875 * value(c)`
`days(c::Week)        = 7 * value(c)`
`days(c::Day)         = value(c)`
`tons(x)              = toms(x) * 1000000`
The fixed ranks encode the ordering of these positive one-unit durations;
the rounding of the calendar averages cannot change any adjacent comparison.
-/
def kindRank : PeriodKind → Nat
  | .year => 10 | .quarter => 9 | .month => 8 | .week => 7 | .day => 6
  | .hour => 5 | .minute => 4 | .second => 3 | .millisecond => 2
  | .microsecond => 1 | .nanosecond => 0

/-- stdlib/Dates/src/periods.jl:142-156:
`i = j = 1`
`while j <= n`
`    k = j + 1`
`    while k <= n && typeof(p[j]) == typeof(p[k])`
`        p[j] += p[k]`
`        k += 1`
`    end`
`    if !iszero(p[j])`
`        p[i] = p[j]`
`        i += 1`
`    end`
`    j = k`
`end`
`n = i - 1`
`p = resize!(p, n)`
Structural recursion consumes exactly the next element read by k or j.
-/
def mergeRuns (current : BuiltinPeriod) : List BuiltinPeriod → List BuiltinPeriod
  | [] => if current.count.val = 0 then [] else [current]
  | next::rest =>
    if current.kind = next.kind then
      mergeRuns ⟨current.kind,current.count+next.count⟩ rest
    else if current.count.val = 0 then mergeRuns next rest
    else current :: mergeRuns next rest

/-- stdlib/Dates/src/periods.jl:133-164:
`function CompoundPeriod(p::Vector{Period})`
`    n = length(p)`
`    if n > 1`
`        sort!(p, rev = true, by = tons ∘ oneunit)`
`    elseif n == 1 && value(p[1]) == 0`
`        p = Period[]`
`    end`
`    return new(p)`
The merge loop is the preceding source mirror. List.mergeSort is the sorting
callee's value model; ties are equal types and their merged sum wraps.
-/
def builtinCompound (ps : List BuiltinPeriod) : List BuiltinPeriod :=
  let sorted := ps.mergeSort (fun p q => decide (kindRank p.kind ≥ kindRank q.kind))
  match sorted with
  | [] => []
  | first::rest => mergeRuns first rest

/-- Exact per-kind aggregate in the wrapping storage algebra. This is an
independent specification used to compare input and output vectors. -/
def countOf (kind : PeriodKind) (ps : List BuiltinPeriod) : I :=
  ps.foldl (fun total p => if p.kind = kind then total+p.count else total) (i 0)

theorem mergeRuns_nonzero (tail : List BuiltinPeriod) (current : BuiltinPeriod) :
    ∀ p, p ∈ mergeRuns current tail → p.count.val ≠ 0 := by
  induction tail generalizing current with
  | nil =>
    intro p hp
    by_cases hz : current.count.val = 0
    · simp [mergeRuns,hz] at hp
    · simp [mergeRuns,hz] at hp
      subst p
      exact hz
  | cons next rest ih =>
    intro p hp
    by_cases hk : current.kind = next.kind
    · simp only [mergeRuns,hk,ite_true] at hp
      exact ih _ p hp
    · by_cases hz : current.count.val = 0
      · simp only [mergeRuns,hk,hz,ite_false,ite_true] at hp
        exact ih _ p hp
      · simp only [mergeRuns,hk,hz,ite_false,List.mem_cons] at hp
        rcases hp with h | h
        · subst p
          exact hz
        · exact ih _ p h

def CompoundHasNoZero : Prop := ∀ ps : List BuiltinPeriod,
    ∀ p, p ∈ builtinCompound ps → p.count.val ≠ 0
theorem compoundHasNoZero : CompoundHasNoZero := by
  intro ps p hp
  unfold builtinCompound at hp
  cases he : ps.mergeSort (fun p q => decide (kindRank p.kind ≥ kindRank q.kind)) with
  | nil => simp [he] at hp
  | cons first rest =>
    simp only [he] at hp
    exact mergeRuns_nonzero rest first p hp

def CompoundUniqueKinds : Prop := ∀ ps : List BuiltinPeriod,
    (builtinCompound ps).Pairwise (fun p q => p.kind ≠ q.kind)

def CompoundDescendingKinds : Prop := ∀ ps : List BuiltinPeriod,
    (builtinCompound ps).Pairwise (fun p q => kindRank q.kind < kindRank p.kind)

def CompoundPreservesCounts : Prop := ∀ ps : List BuiltinPeriod, ∀ k,
    countOf k (builtinCompound ps) = countOf k ps

def CompoundIdempotent : Prop := ∀ ps : List BuiltinPeriod,
    builtinCompound (builtinCompound ps) = builtinCompound ps

private theorem rank_injective (a b : PeriodKind)
    (h : kindRank a = kindRank b) : a = b := by
  cases a <;> cases b <;> simp_all [kindRank]

private theorem mergeRuns_kind_property (tail : List BuiltinPeriod)
    (current : BuiltinPeriod) (P : PeriodKind → Prop)
    (hc : P current.kind) (ht : ∀ q, q ∈ tail → P q.kind) :
    ∀ q, q ∈ mergeRuns current tail → P q.kind := by
  revert hc ht
  induction tail generalizing current with
  | nil =>
    intro hc ht q hq
    by_cases hz : current.count.val = 0
    · simp [mergeRuns, hz] at hq
    · have he : q = current := by simpa [mergeRuns, hz] using hq
      simpa [he] using hc
  | cons next rest ih =>
    intro hc ht
    have hn : P next.kind := ht next (by simp)
    have hr : ∀ q, q ∈ rest → P q.kind := by
      intro q hq
      exact ht q (by simp [hq])
    by_cases hk : current.kind = next.kind
    · simpa only [mergeRuns, hk, ite_true] using
        ih ⟨current.kind, current.count + next.count⟩ hc hr
    · by_cases hz : current.count.val = 0
      · simpa only [mergeRuns, hk, hz, ite_false, ite_true] using ih next hn hr
      · intro q hq
        simp only [mergeRuns, hk, hz, ite_false, List.mem_cons] at hq
        rcases hq with he | hq
        · simpa [he] using hc
        · exact ih next hn hr q hq

private theorem mergeRuns_strict (tail : List BuiltinPeriod)
    (current : BuiltinPeriod)
    (hs : (current :: tail).Pairwise
      (fun p q => kindRank q.kind ≤ kindRank p.kind)) :
    (mergeRuns current tail).Pairwise
      (fun p q => kindRank q.kind < kindRank p.kind) := by
  revert hs
  induction tail generalizing current with
  | nil =>
    intro hs
    by_cases hz : current.count.val = 0 <;> simp [mergeRuns, hz]
  | cons next rest ih =>
    intro hs
    rcases List.pairwise_cons.mp hs with ⟨hcurrent, htail⟩
    rcases List.pairwise_cons.mp htail with ⟨hnext, hrest⟩
    by_cases hk : current.kind = next.kind
    · have hmerged :
          ((⟨current.kind, current.count + next.count⟩ : BuiltinPeriod) :: rest).Pairwise
            (fun p q => kindRank q.kind ≤ kindRank p.kind) := by
        apply List.pairwise_cons.mpr
        refine ⟨?_, hrest⟩
        intro q hq
        exact hcurrent q (by simp [hq])
      simpa only [mergeRuns, hk, ite_true] using ih _ hmerged
    · have hlt : kindRank next.kind < kindRank current.kind := by
        have hle := hcurrent next (by simp)
        have hne : kindRank current.kind ≠ kindRank next.kind := by
          intro he
          exact hk (rank_injective _ _ he)
        omega
      have hsorted := ih next htail
      by_cases hz : current.count.val = 0
      · simpa only [mergeRuns, hk, hz, ite_false, ite_true] using hsorted
      · simp only [mergeRuns, hk, hz, ite_false]
        apply List.pairwise_cons.mpr
        refine ⟨?_, hsorted⟩
        apply mergeRuns_kind_property rest next
          (fun k => kindRank k < kindRank current.kind) hlt
        intro q hq
        have hle := hnext q hq
        omega

private theorem compound_strict (ps : List BuiltinPeriod) :
    (builtinCompound ps).Pairwise
      (fun p q => kindRank q.kind < kindRank p.kind) := by
  have hs :
      (ps.mergeSort (fun p q => decide (kindRank p.kind ≥ kindRank q.kind))).Pairwise
        (fun p q => kindRank q.kind ≤ kindRank p.kind) := by
    have h := List.pairwise_mergeSort
      (le := fun p q : BuiltinPeriod => decide (kindRank p.kind ≥ kindRank q.kind))
      (by
        intro a b c hab hbc
        simp only [decide_eq_true_eq] at hab hbc ⊢
        omega)
      (by
        intro a b
        by_cases h : kindRank a.kind ≥ kindRank b.kind
        · simp [h]
        · have h' : kindRank b.kind ≥ kindRank a.kind := by omega
          simp [h']) ps
    simpa only [decide_eq_true_eq] using h
  cases he : ps.mergeSort (fun p q => decide (kindRank p.kind ≥ kindRank q.kind)) with
  | nil => simp [builtinCompound, he]
  | cons first rest =>
    simp only [he] at hs
    simpa only [builtinCompound, he] using mergeRuns_strict rest first hs

private theorem compound_unique (ps : List BuiltinPeriod) :
    (builtinCompound ps).Pairwise (fun p q => p.kind ≠ q.kind) := by
  apply List.Pairwise.imp (R := fun p q : BuiltinPeriod =>
    kindRank q.kind < kindRank p.kind) ?_ (compound_strict ps)
  intro p q hpq he
  rw [he] at hpq
  exact Nat.lt_irrefl _ hpq

private theorem mergeRuns_fixed (tail : List BuiltinPeriod)
    (current : BuiltinPeriod)
    (hs : (current :: tail).Pairwise
      (fun p q => kindRank q.kind < kindRank p.kind))
    (hn : ∀ p, p ∈ current :: tail → p.count.val ≠ 0) :
    mergeRuns current tail = current :: tail := by
  revert hs hn
  induction tail generalizing current with
  | nil =>
    intro hs hn
    have hz := hn current (by simp)
    simp [mergeRuns, hz]
  | cons next rest ih =>
    intro hs hn
    rcases List.pairwise_cons.mp hs with ⟨hcurrent, htail⟩
    have hk : current.kind ≠ next.kind := by
      intro he
      have hlt := hcurrent next (by simp)
      rw [he] at hlt
      exact Nat.lt_irrefl _ hlt
    have hz := hn current (by simp)
    have hrest : ∀ p, p ∈ next :: rest → p.count.val ≠ 0 := by
      intro p hp
      exact hn p (by simp only [List.mem_cons] at hp ⊢; exact Or.inr hp)
    simp only [mergeRuns, hk, hz, ite_false, ih next htail hrest]

private theorem compound_idempotent (ps : List BuiltinPeriod) :
    builtinCompound (builtinCompound ps) = builtinCompound ps := by
  have hs := compound_strict ps
  have hsort :
      (builtinCompound ps).mergeSort
        (fun p q => decide (kindRank p.kind ≥ kindRank q.kind)) =
      builtinCompound ps := by
    apply List.mergeSort_of_pairwise
    apply List.Pairwise.imp (R := fun p q : BuiltinPeriod =>
      kindRank q.kind < kindRank p.kind) ?_ hs
    intro p q hpq
    simp only [decide_eq_true_eq]
    omega
  change (match (builtinCompound ps).mergeSort
      (fun p q => decide (kindRank p.kind ≥ kindRank q.kind)) with
    | [] => []
    | first :: rest => mergeRuns first rest) = builtinCompound ps
  rw [hsort]
  cases he : builtinCompound ps with
  | nil => rfl
  | cons first rest =>
    simp only [he] at hs
    apply mergeRuns_fixed rest first hs
    intro p hp
    apply compoundHasNoZero ps p
    simpa only [he] using hp

private theorem wrapping_add_comm (a b : I) : a + b = b + a := by
  apply Subtype.ext
  change wrapInt .i64 (a.val + b.val) = wrapInt .i64 (b.val + a.val)
  rw [Int.add_comm]

private theorem wrapping_add_assoc (a b c : I) : (a + b) + c = a + (b + c) := by
  apply Subtype.ext
  change wrapInt .i64 (wrapInt .i64 (a.val + b.val) + c.val) =
    wrapInt .i64 (a.val + wrapInt .i64 (b.val + c.val))
  rw [JuliaLean.Proofs.base.int.wrapInt_add_left, JuliaLean.Proofs.base.int.wrapInt_add_right,
    Int.add_assoc]

private theorem mergeRuns_fold (tail : List BuiltinPeriod)
    (current : BuiltinPeriod) (k : PeriodKind) (initial : I) :
    (mergeRuns current tail).foldl
      (fun total p => if p.kind = k then total + p.count else total) initial =
    (current :: tail).foldl
      (fun total p => if p.kind = k then total + p.count else total) initial := by
  induction tail generalizing current initial with
  | nil =>
    by_cases hz : current.count.val = 0
    · have he : current.count = i 0 := by
        apply Subtype.ext
        change current.count.val = 0
        exact hz
      by_cases hk : current.kind = k <;>
        simp [mergeRuns, hz, hk, he, int64_add_zero]
    · simp [mergeRuns, hz]
  | cons next rest ih =>
    by_cases hk : current.kind = next.kind
    · simp only [mergeRuns, hk, ite_true]
      rw [ih]
      simp only [List.foldl_cons]
      by_cases hcurrent : current.kind = k
      · have hnext : next.kind = k := hk.symm.trans hcurrent
        simp only [hcurrent, hnext, ite_true, wrapping_add_assoc]
      · have hnext : next.kind ≠ k := by
          intro hn
          exact hcurrent (hk.trans hn)
        simp only [hcurrent, hnext, ite_false]
    · by_cases hz : current.count.val = 0
      · have he : current.count = i 0 := by
          apply Subtype.ext
          change current.count.val = 0
          exact hz
        simp only [mergeRuns, hk, hz, ite_false, ite_true]
        rw [ih]
        by_cases hcurrent : current.kind = k <;>
          simp only [List.foldl_cons, hcurrent, ite_true, ite_false, he, int64_add_zero]
      · simp only [mergeRuns, hk, hz, ite_false, List.foldl_cons]
        rw [ih]
        rfl

private theorem compound_counts (ps : List BuiltinPeriod) (k : PeriodKind) :
    countOf k (builtinCompound ps) = countOf k ps := by
  have hm : countOf k (builtinCompound ps) =
      countOf k (ps.mergeSort (fun p q => decide (kindRank p.kind ≥ kindRank q.kind))) := by
    cases he : ps.mergeSort (fun p q => decide (kindRank p.kind ≥ kindRank q.kind)) with
    | nil => simp [builtinCompound, he]
    | cons first rest =>
      simpa only [builtinCompound, he, countOf] using
        mergeRuns_fold rest first k (i 0)
  rw [hm]
  unfold countOf
  refine (List.mergeSort_perm ps _).foldl_eq' ?_ (i 0)
  intro p _ q _ total
  by_cases hp : p.kind = k <;> by_cases hq : q.kind = k
  · simp only [hp, hq, ite_true]
    rw [wrapping_add_assoc, wrapping_add_assoc, wrapping_add_comm p.count q.count]
  · simp only [hp, hq, ite_true, ite_false]
  · simp only [hp, hq, ite_true, ite_false]
  · simp only [hp, hq, ite_false]

def CompoundUniqueKindsReasonable : Prop :=
  ∀ ps : List BuiltinPeriod,
    ReasonableInt (ps.length : Int) →
    (∀ p, p ∈ ps → ReasonableJInt p.count) →
    (builtinCompound ps).Pairwise (fun p q => p.kind ≠ q.kind)

theorem CompoundUniqueKindsReasonable_weaken :
    CompoundUniqueKinds → CompoundUniqueKindsReasonable := by
  intro h ps _ _
  apply h

theorem CompoundUniqueKindsReasonable_proven : CompoundUniqueKindsReasonable := by
  intro ps _ _
  exact compound_unique ps

theorem compoundUniqueKinds_proven : CompoundUniqueKinds := by
  intro ps
  exact compound_unique ps

def CompoundDescendingKindsReasonable : Prop :=
  ∀ ps : List BuiltinPeriod,
    ReasonableInt (ps.length : Int) →
    (∀ p, p ∈ ps → ReasonableJInt p.count) →
    (builtinCompound ps).Pairwise (fun p q => kindRank q.kind < kindRank p.kind)

theorem CompoundDescendingKindsReasonable_weaken :
    CompoundDescendingKinds → CompoundDescendingKindsReasonable := by
  intro h ps _ _
  apply h

theorem CompoundDescendingKindsReasonable_proven : CompoundDescendingKindsReasonable := by
  intro ps _ _
  exact compound_strict ps

theorem compoundDescendingKinds_proven : CompoundDescendingKinds := by
  intro ps
  exact compound_strict ps

def CompoundPreservesCountsReasonable : Prop :=
  ∀ ps : List BuiltinPeriod, ∀ k,
    ReasonableInt (ps.length : Int) →
    (∀ p, p ∈ ps → ReasonableJInt p.count) →
    countOf k (builtinCompound ps) = countOf k ps

theorem CompoundPreservesCountsReasonable_weaken :
    CompoundPreservesCounts → CompoundPreservesCountsReasonable := by
  intro h ps k _ _
  apply h

theorem CompoundPreservesCountsReasonable_proven : CompoundPreservesCountsReasonable := by
  intro ps k _ _
  exact compound_counts ps k

theorem compoundPreservesCounts_proven : CompoundPreservesCounts := by
  intro ps k
  exact compound_counts ps k

def CompoundIdempotentReasonable : Prop :=
  ∀ ps : List BuiltinPeriod,
    ReasonableInt (ps.length : Int) →
    (∀ p, p ∈ ps → ReasonableJInt p.count) →
    builtinCompound (builtinCompound ps) = builtinCompound ps

theorem CompoundIdempotentReasonable_weaken :
    CompoundIdempotent → CompoundIdempotentReasonable := by
  intro h ps _ _
  apply h

theorem CompoundIdempotentReasonable_proven : CompoundIdempotentReasonable := by
  intro ps _ _
  exact compound_idempotent ps

theorem compoundIdempotent_proven : CompoundIdempotent := by
  intro ps
  exact compound_idempotent ps

def entries : List Registry.Entry := [
  { id := "dates-periods-compound-no-zero", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["CompoundPeriod"], statement := "Every output component of any built-in-period compound has a nonzero count.", source := "constructor invariant, periods.jl:119-121,148-159", status := .proven, prop := ``CompoundHasNoZero, thm := some ``compoundHasNoZero },
  { id := "dates-periods-compound-unique", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["CompoundPeriod"], statement := "The compound constructor emits at most one component of each built-in period type.", source := "constructor docstring, periods.jl:179-182", status := .proven, prop := ``CompoundUniqueKinds, thm := some ``compoundUniqueKinds_proven, rprop := some ``CompoundUniqueKindsReasonable, rweaken := some ``CompoundUniqueKindsReasonable_weaken, rstatus := .proven, rthm := some ``CompoundUniqueKindsReasonable_proven, notes := "mergeRuns_nonzero is proved; sorted-run uniqueness remains." },
  { id := "dates-periods-compound-descending", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["CompoundPeriod"], statement := "Compound components have strictly descending type durations.", source := "invariant, periods.jl:119,135-140", status := .proven, prop := ``CompoundDescendingKinds, thm := some ``compoundDescendingKinds_proven, rprop := some ``CompoundDescendingKindsReasonable, rweaken := some ``CompoundDescendingKindsReasonable_weaken, rstatus := .proven, rthm := some ``CompoundDescendingKindsReasonable_proven },
  { id := "dates-periods-compound-counts", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["CompoundPeriod"], statement := "The compound constructor preserves the wrapping aggregate of every built-in period type.", source := "constructor docstring, periods.jl:179-182", status := .proven, prop := ``CompoundPreservesCounts, thm := some ``compoundPreservesCounts_proven, rprop := some ``CompoundPreservesCountsReasonable, rweaken := some ``CompoundPreservesCountsReasonable_weaken, rstatus := .proven, rthm := some ``CompoundPreservesCountsReasonable_proven },
  { id := "dates-periods-compound-idempotent", juliaFile := "stdlib/Dates/src/periods.jl", juliaFns := ["CompoundPeriod"], statement := "Reconstructing a built-in-period compound leaves its normalized component vector unchanged.", source := "constructor canonicalization invariant, periods.jl:119-164", status := .proven, prop := ``CompoundIdempotent, thm := some ``compoundIdempotent_proven, rprop := some ``CompoundIdempotentReasonable, rweaken := some ``CompoundIdempotentReasonable_weaken, rstatus := .proven, rthm := some ``CompoundIdempotentReasonable_proven }
]

end JuliaLean.Proofs.Search.dates.PeriodsCompound
