import JuliaLean.stdlib.Dates.src.arithmetic
import JuliaLean.Proofs.Search.dates.Helpers
import JuliaLean.Registry.Types

/-!
Contracts for the supplied Dates arithmetic models.  Cancellation is stated
separately for stored ticks and calendar operations: calendar clamping makes
the latter a useful, but deliberately stronger, consistency candidate.
-/

namespace JuliaLean.Proofs.Search.dates.Arithmetic
open JuliaLean JuliaLean.Dates
open JuliaLean.Reasonable

def DayCancellation : Prop := ∀ d n : I, (addDay d n) - n = d
theorem dayCancellation : DayCancellation := by
  intro d n
  exact int64_add_sub_cancel d n

def MillisecondCancellation : Prop := ∀ d n : I, (addMillisecond d n) - n = d
theorem millisecondCancellation : MillisecondCancellation := by
  intro d n
  exact int64_add_sub_cancel d n

def DayExactWhenRepresentable : Prop := ∀ d n : I,
    -9223372036854775808 ≤ d.val + n.val ∧
    d.val + n.val ≤ 9223372036854775807 →
    (addDay d n).val - d.val = n.val
theorem dayExactWhenRepresentable : DayExactWhenRepresentable := by
  intro d n h
  change (d+n).val - d.val = n.val
  rw [int64_add_val d n h]
  omega

def MillisecondExactWhenRepresentable : Prop := ∀ d n : I,
    -9223372036854775808 ≤ d.val + n.val ∧
    d.val + n.val ≤ 9223372036854775807 →
    (addMillisecond d n).val - d.val = n.val
theorem millisecondExactWhenRepresentable : MillisecondExactWhenRepresentable := by
  exact dayExactWhenRepresentable

def NonnegativeDaysMonotoneWhenRepresentable : Prop := ∀ d n : I,
    0 ≤ n.val → d.val + n.val ≤ 9223372036854775807 →
    d.val ≤ (addDay d n).val
theorem nonnegativeDaysMonotoneWhenRepresentable : NonnegativeDaysMonotoneWhenRepresentable := by
  intro d n hn hmax
  have hd := int64_bounds d
  change d.val ≤ (d+n).val
  rw [int64_add_val d n (by omega)]
  omega

def NonnegativeDaysAlwaysMonotone : Prop := ∀ d n : I,
    0 ≤ n.val → d.val ≤ (addDay d n).val
theorem nonnegativeDaysAlwaysMonotone_refuted : ¬ NonnegativeDaysAlwaysMonotone := by
  intro h
  have bad := h (i 730120) (i 9223372036854775807) (by decide)
  exact (by decide : ¬ (i 730120).val ≤
    (addDay (i 730120) (i 9223372036854775807)).val) bad

def NonnegativeDaysAlwaysMonotoneReasonable : Prop := ∀ d n : I,
    ReasonableJInt d → ReasonableJInt n →
    0 ≤ n.val → d.val ≤ (addDay d n).val

theorem NonnegativeDaysAlwaysMonotoneReasonable_weaken :
    NonnegativeDaysAlwaysMonotone → NonnegativeDaysAlwaysMonotoneReasonable :=
  fun h d n _ _ => h d n

theorem NonnegativeDaysAlwaysMonotoneReasonable_proven :
    NonnegativeDaysAlwaysMonotoneReasonable := by
  intro d n hd hn hnonneg
  have hdb := reasonable_int64_bounds d hd
  have hnb := reasonable_int64_bounds n hn
  exact nonnegativeDaysMonotoneWhenRepresentable d n hnonneg (by omega)

def MonthNumberValid : Prop := ∀ m n : I,
    1 ≤ (monthwrap m n).val ∧ (monthwrap m n).val ≤ 12
theorem monthNumberValid : MonthNumberValid := by
  intro m n
  have hb := qmod_bounds_of_pos (m+n) 12 (by decide) (by decide)
  unfold monthwrap mod1
  dsimp only
  by_cases hz : (qmod (m+n) 12).val = 0
  · simp [hz, i, JInt.lit, JInt.wrap, wrapInt, IntTy.signed, IntTy.bits]
  · simp only [hz, ite_false]
    have hn : ¬ (qmod (m+n) 12).val < 0 := by omega
    simp only [hn, ite_false]
    omega

def MonthClampingNeverIncreasesDay : Prop := ∀ c n out,
    monthParts c n = .ok out → out.d.val ≤ c.d.val
theorem monthClampingNeverIncreasesDay : MonthClampingNeverIncreasesDay := by
  intro c n out h
  unfold monthParts at h
  cases he : daysinmonth (yearwrap c.y c.m n) (monthwrap c.m n) with
  | error e => simp [he] at h
  | ok ld =>
    simp [he] at h
    subst out
    split
    · exact Int.le_refl _
    · rename_i hgt
      change ¬ c.d.val ≤ ld.val at hgt
      change ld.val ≤ c.d.val
      omega

def YearClampingNeverIncreasesDay : Prop := ∀ c n out,
    yearParts c n = .ok out → out.d.val ≤ c.d.val
theorem yearClampingNeverIncreasesDay : YearClampingNeverIncreasesDay := by
  intro c n out h
  unfold yearParts at h
  cases he : daysinmonth (c.y+n) c.m with
  | error e => simp [he] at h
  | ok ld =>
    simp [he] at h
    subst out
    split
    · exact Int.le_refl _
    · rename_i hgt
      change ¬ c.d.val ≤ ld.val at hgt
      change ld.val ≤ c.d.val
      omega

def YearPreservesMonth : Prop := ∀ c n out,
    yearParts c n = .ok out → out.m = c.m
theorem yearPreservesMonth : YearPreservesMonth := by
  intro c n out h
  unfold yearParts at h
  cases he : daysinmonth (c.y+n) c.m with
  | error e => simp [he] at h
  | ok ld => simp [he] at h; subst out; rfl

def MonthAdditionInverse : Prop := ∀ d n out,
    addMonth d n = .ok out → subMonth out n = .ok d
theorem monthAdditionInverse_refuted : ¬ MonthAdditionInverse := by
  intro h
  have bad := h (i 735629) (i 1) (i 735657) (by decide)
  exact (by decide : subMonth (i 735657) (i 1) ≠ .ok (i 735629)) bad

def MonthAdditionAssociative : Prop := ∀ d a b out,
    addMonth d a = .ok out → addMonth out b = addMonth d (a+b)
theorem monthAdditionAssociative_refuted : ¬ MonthAdditionAssociative := by
  intro h
  have bad := h (i 735627) (i 1) (i 1) (i 735657) (by decide)
  exact (by decide : addMonth (i 735657) (i 1) ≠
    addMonth (i 735627) (i 1+i 1)) bad

def MonthAdditionInverseReasonable : Prop := ∀ d n out,
    ReasonableJInt d → ReasonableJInt n →
    addMonth d n = .ok out → subMonth out n = .ok d

theorem MonthAdditionInverseReasonable_weaken (h : MonthAdditionInverse) :
    MonthAdditionInverseReasonable :=
  fun d n out _ _ => h d n out

theorem MonthAdditionInverseReasonable_refuted : ¬ MonthAdditionInverseReasonable := by
  intro h
  have bad := h (i 735629) (i 1) (i 735657) (by decide) (by decide) (by decide)
  exact (by decide : subMonth (i 735657) (i 1) ≠ .ok (i 735629)) bad

def MonthAdditionAssociativeReasonable : Prop := ∀ d a b out,
    ReasonableJInt d → ReasonableJInt a → ReasonableJInt b →
    addMonth d a = .ok out → addMonth out b = addMonth d (a+b)

theorem MonthAdditionAssociativeReasonable_weaken (h : MonthAdditionAssociative) :
    MonthAdditionAssociativeReasonable :=
  fun d a b out _ _ _ => h d a b out

theorem MonthAdditionAssociativeReasonable_refuted : ¬ MonthAdditionAssociativeReasonable := by
  intro h
  have bad := h (i 735627) (i 1) (i 1) (i 735657) (by decide) (by decide) (by decide) (by decide)
  exact (by decide : addMonth (i 735657) (i 1) ≠
    addMonth (i 735627) (i 1+i 1)) bad

def TimeAdditionNormalized : Prop := ∀ t n : I,
    0 ≤ (addNanosecond t n).val ∧ (addNanosecond t n).val < 86400000000000
theorem timeAdditionNormalized : TimeAdditionNormalized := by
  intro t n
  exact qmod_bounds_of_pos (t+n) 86400000000000 (by decide) (by decide)

def TimeAdditionInverse : Prop := ∀ t n : I,
    0 ≤ t.val → t.val < 86400000000000 →
    addNanosecond (addNanosecond t n) (-n) = t
theorem timeAdditionInverse_refuted : ¬ TimeAdditionInverse := by
  intro h
  have bad := h (i 3600000000000) (i 9223372036854775807) (by decide) (by decide)
  exact (by decide : addNanosecond
    (addNanosecond (i 3600000000000) (i 9223372036854775807))
    (-(i 9223372036854775807)) ≠ i 3600000000000) bad

def TimeAdditionModuloDayWhenRepresentable : Prop := ∀ t n : I,
    -9223372036854775808 ≤ t.val+n.val ∧
    t.val+n.val ≤ 9223372036854775807 →
    (addNanosecond t n).val = (t.val+n.val) % 86400000000000
theorem timeAdditionModuloDayWhenRepresentable : TimeAdditionModuloDayWhenRepresentable := by
  intro t n h
  unfold addNanosecond timeOfNs
  rw [qmod_val_of_pos _ _ (by decide) (by decide), int64_add_val t n h]

def TimeAdditionInverseReasonable : Prop := ∀ t n : I,
    ReasonableJInt t → ReasonableJInt n →
    0 ≤ t.val → t.val < 86400000000000 →
    addNanosecond (addNanosecond t n) (-n) = t

theorem TimeAdditionInverseReasonable_weaken :
    TimeAdditionInverse → TimeAdditionInverseReasonable :=
  fun h t n _ _ => h t n

theorem TimeAdditionInverseReasonable_proven : TimeAdditionInverseReasonable := by
  intro t n ht hn htlo hthi
  have hnb := reasonable_int64_bounds n hn
  have hneg : (-n).val = -n.val := by
    change (i (-n.val)).val = -n.val
    exact int64_lit_val _ (by omega)
  let v := addNanosecond t n
  have hv := timeAdditionModuloDayWhenRepresentable t n (by omega)
  have hvb := timeAdditionNormalized t n
  apply Subtype.ext
  change (addNanosecond v (-n)).val = t.val
  rw [timeAdditionModuloDayWhenRepresentable v (-n) (by
      dsimp [v]
      rw [hneg]
      omega), hneg]
  change ((addNanosecond t n).val + -n.val) % 86400000000000 = t.val
  rw [hv]
  omega

def MonthYearAgreement : Prop := ∀ d n : I,
    addMonth d (i 12*n) = addYear d n
theorem monthYearAgreement_refuted : ¬ MonthYearAgreement := by
  intro h
  have bad := h (i 730120) (i (-9223372036854775808))
  exact (by decide : addMonth (i 730120) (i 12*i (-9223372036854775808)) ≠
    addYear (i 730120) (i (-9223372036854775808))) bad

def MonthYearAgreementWhenRepresentable : Prop := ∀ d n : I,
    let c := yearmonthday d
    1 ≤ c.m.val → c.m.val ≤ 12 →
    -9223372036854775808 ≤ 12*n.val → 12*n.val ≤ 9223372036854775807 →
    -9223372036854775808 ≤ c.m.val+12*n.val-1 →
    c.m.val+12*n.val ≤ 9223372036854775807 →
    addMonth d (i 12*n) = addYear d n

theorem monthYearAgreementWhenRepresentable_proven : MonthYearAgreementWhenRepresentable := by
  intro d n
  let c := yearmonthday d
  change 1 ≤ c.m.val → c.m.val ≤ 12 →
    -9223372036854775808 ≤ 12*n.val → 12*n.val ≤ 9223372036854775807 →
    -9223372036854775808 ≤ c.m.val+12*n.val-1 →
    c.m.val+12*n.val ≤ 9223372036854775807 → _
  intro hmlo hmhi hnlo hnhi hslo hshi
  let p := i 12 * n
  have h12 : (i 12).val = 12 := by decide
  have h1 : (i 1).val = 1 := by decide
  have hp : p.val = 12 * n.val := by
    change (i 12 * n).val = _
    rw [int64_mul_val _ _ (by rw [h12]; omega), h12]
  have hs : (c.m + p).val = c.m.val + 12 * n.val := by
    rw [int64_add_val _ _ (by rw [hp]; omega), hp]
  have hsm : (c.m + p - i 1).val = c.m.val + 12 * n.val - 1 := by
    rw [int64_sub_val _ _ (by rw [hs, h1]; omega), hs, h1]
  have hq : qfld (c.m + p - i 1) 12 = n := by
    have hquot : (c.m.val + 12 * n.val - 1) / 12 = n.val := by omega
    change i ((c.m + p - i 1).val / 12) = n
    rw [hsm, hquot, int64_lit_self]
  have hmod : (qmod (c.m + p) 12).val = c.m.val % 12 := by
    rw [qmod_val_of_pos _ _ (by decide) (by decide), hs]
    omega
  have hm : monthwrap c.m p = c.m := by
    unfold monthwrap mod1
    dsimp only
    rw [hmod]
    split
    · have he : c.m = i 12 := by
        apply Subtype.ext
        rw [h12]
        omega
      rw [if_neg (by omega : ¬ (i 12).val < 0), he]
    · have hn : ¬ (qmod (c.m + p) 12).val < 0 := by rw [hmod]; omega
      rw [if_neg hn]
      apply Subtype.ext
      rw [hmod]
      omega
  have hy : yearwrap c.y c.m p = c.y + n := by simp [yearwrap, hq]
  change (monthParts c p >>= date) = (yearParts c n >>= date)
  rw [show monthParts c p = yearParts c n by simp [monthParts, yearParts, hm, hy]]

def MonthYearAgreementWhenRepresentableReasonable : Prop := ∀ d n : I,
    ReasonableJInt d → ReasonableJInt n →
    let c := yearmonthday d
    1 ≤ c.m.val → c.m.val ≤ 12 →
    -9223372036854775808 ≤ 12*n.val → 12*n.val ≤ 9223372036854775807 →
    -9223372036854775808 ≤ c.m.val+12*n.val-1 →
    c.m.val+12*n.val ≤ 9223372036854775807 →
    addMonth d (i 12*n) = addYear d n

theorem MonthYearAgreementWhenRepresentableReasonable_weaken :
    MonthYearAgreementWhenRepresentable → MonthYearAgreementWhenRepresentableReasonable :=
  fun h d n _ _ => h d n

theorem MonthYearAgreementWhenRepresentableReasonable_proven :
    MonthYearAgreementWhenRepresentableReasonable :=
  MonthYearAgreementWhenRepresentableReasonable_weaken monthYearAgreementWhenRepresentable_proven

private theorem reasonable_month_field (d : I) (hd : ReasonableJInt d) :
    1 ≤ (yearmonthday d).m.val ∧ (yearmonthday d).m.val ≤ 12 := by
  have hd' := reasonable_int64_bounds d hd
  let z := d + i 306
  let h := i 100 * z - i 25
  let a := qfld h 3652425
  let b := a - qfld a 4
  let y := qfld (i 100 * b + h) 36525
  let c := b + z - i 365 * y - qfld y 4
  let m := qdiv (i 5 * c + i 456) 153
  have h306 : (i 306).val = 306 := by decide
  have h25 : (i 25).val = 25 := by decide
  have h100 : (i 100).val = 100 := by decide
  have h365 : (i 365).val = 365 := by decide
  have h5 : (i 5).val = 5 := by decide
  have h456 : (i 456).val = 456 := by decide
  have h12 : (i 12).val = 12 := by decide
  have hz : z.val = d.val + 306 := by
    change (d + i 306).val = _
    rw [int64_add_val _ _ (by rw [h306]; omega), h306]
  have hh₀ : (i 100 * z).val = 100 * z.val := by
    rw [int64_mul_val _ _ (by rw [h100]; omega), h100]
  have hh : h.val = 100 * z.val - 25 := by
    change (i 100 * z - i 25).val = _
    rw [int64_sub_val _ _ (by rw [hh₀, h25]; omega), hh₀, h25]
  have ha : a.val = h.val / 3652425 := by
    change (i (h.val / 3652425)).val = _
    exact int64_lit_val _ (by omega)
  have ha₄ : (qfld a 4).val = a.val / 4 := by
    change (i (a.val / 4)).val = _
    exact int64_lit_val _ (by omega)
  have hb : b.val = a.val - a.val / 4 := by
    change (a - qfld a 4).val = _
    rw [int64_sub_val _ _ (by rw [ha₄]; omega), ha₄]
  have hby₀ : (i 100 * b).val = 100 * b.val := by
    rw [int64_mul_val _ _ (by rw [h100]; omega), h100]
  have hby : (i 100 * b + h).val = 100 * b.val + h.val := by
    rw [int64_add_val _ _ (by rw [hby₀]; omega), hby₀]
  have hy : y.val = (100 * b.val + h.val) / 36525 := by
    change (i ((i 100 * b + h).val / 36525)).val = _
    rw [hby, int64_lit_val _ (by omega)]
  have hy₄ : (qfld y 4).val = y.val / 4 := by
    change (i (y.val / 4)).val = _
    exact int64_lit_val _ (by omega)
  have hy₃₆₅ : (i 365 * y).val = 365 * y.val := by
    rw [int64_mul_val _ _ (by rw [h365]; omega), h365]
  have hbz : (b + z).val = b.val + z.val := int64_add_val _ _ (by omega)
  have hcb : (b + z - i 365 * y).val = b.val + z.val - 365 * y.val := by
    rw [int64_sub_val _ _ (by rw [hbz, hy₃₆₅]; omega), hbz, hy₃₆₅]
  have hc : c.val = b.val + z.val - 365 * y.val - y.val / 4 := by
    change (b + z - i 365 * y - qfld y 4).val = _
    rw [int64_sub_val _ _ (by rw [hcb, hy₄]; omega), hcb, hy₄]
  have hc' : 1 ≤ c.val ∧ c.val ≤ 366 := by omega
  have hcm₀ : (i 5 * c).val = 5 * c.val := by
    rw [int64_mul_val _ _ (by rw [h5]; omega), h5]
  have hcm : (i 5 * c + i 456).val = 5 * c.val + 456 := by
    rw [int64_add_val _ _ (by rw [hcm₀, h456]; omega), hcm₀, h456]
  have hm : m.val = (5 * c.val + 456) / 153 := by
    change (i ((i 5 * c + i 456).val.tdiv 153)).val = _
    rw [hcm, Int.tdiv_eq_ediv_of_nonneg (by omega), int64_lit_val _ (by omega)]
  have hm' : 3 ≤ m.val ∧ m.val ≤ 14 := by omega
  change 1 ≤ (if m.val > 12 then (⟨y + i 1, m - i 12, _⟩ : Civil) else ⟨y, m, _⟩).m.val ∧
    (if m.val > 12 then (⟨y + i 1, m - i 12, _⟩ : Civil) else ⟨y, m, _⟩).m.val ≤ 12
  by_cases he : m.val > 12
  · simp only [if_pos he]
    rw [int64_sub_val _ _ (by rw [h12]; omega), h12]
    omega
  · simp only [if_neg he]
    omega

def MonthYearAgreementReasonable : Prop := ∀ d n : I,
    ReasonableJInt d → ReasonableJInt n →
    addMonth d (i 12*n) = addYear d n

theorem MonthYearAgreementReasonable_weaken : MonthYearAgreement → MonthYearAgreementReasonable :=
  fun h d n _ _ => h d n

theorem MonthYearAgreementReasonable_proven : MonthYearAgreementReasonable := by
  intro d n hd hn
  obtain ⟨hmlo, hmhi⟩ := reasonable_month_field d hd
  have hnb := reasonable_int64_bounds n hn
  exact monthYearAgreementWhenRepresentable_proven d n hmlo hmhi
    (by omega) (by omega) (by omega) (by omega)

def entries : List Registry.Entry := [
  { id := "dates-arithmetic-day-cancellation", juliaFile := "stdlib/Dates/src/arithmetic.jl", juliaFns := ["+(Date,Day)", "-(Date,Day)"], statement := "Day addition then subtraction cancels for every stored Int64 instant and count.", source := "invariant; arithmetic.jl:81-82", status := .proven, prop := ``DayCancellation, thm := some ``dayCancellation },
  { id := "dates-arithmetic-ms-cancellation", juliaFile := "stdlib/Dates/src/arithmetic.jl", juliaFns := ["+(DateTime,Millisecond)", "-(DateTime,Millisecond)"], statement := "Millisecond addition then subtraction cancels on all stored Int64 instants.", source := "invariant; arithmetic.jl:83-84 and periods.jl:456", status := .proven, prop := ``MillisecondCancellation, thm := some ``millisecondCancellation },
  { id := "dates-arithmetic-day-exact", juliaFile := "stdlib/Dates/src/arithmetic.jl", juliaFns := ["+(Date,Day)"], statement := "Representable Day sums change the day count by exactly the supplied count.", source := "invariant; arithmetic.jl:81", status := .proven, prop := ``DayExactWhenRepresentable, thm := some ``dayExactWhenRepresentable },
  { id := "dates-arithmetic-ms-exact", juliaFile := "stdlib/Dates/src/arithmetic.jl", juliaFns := ["+(DateTime,Millisecond)"], statement := "Representable Millisecond sums change the stored instant by exactly the supplied count.", source := "invariant; arithmetic.jl:83 and periods.jl:456", status := .proven, prop := ``MillisecondExactWhenRepresentable, thm := some ``millisecondExactWhenRepresentable },
  { id := "dates-arithmetic-day-monotone-bounded", juliaFile := "stdlib/Dates/src/arithmetic.jl", juliaFns := ["+(Date,Day)"], statement := "Nonnegative Day addition is monotone whenever the sum is representable.", source := "invariant; arithmetic.jl:81", status := .proven, prop := ``NonnegativeDaysMonotoneWhenRepresentable, thm := some ``nonnegativeDaysMonotoneWhenRepresentable },
  { id := "dates-arithmetic-day-monotone", juliaFile := "stdlib/Dates/src/arithmetic.jl", juliaFns := ["+(Date,Day)"], statement := "Nonnegative Day addition is monotone without a representability condition.", source := "stronger monotonicity candidate; arithmetic.jl:81", status := .refuted, refutationEvidence := .runtime, prop := ``NonnegativeDaysAlwaysMonotone, thm := some ``nonnegativeDaysAlwaysMonotone_refuted, issue := "not searched",
    notes := "Date(2000,1,1)+Day(typemax(Int64)) wraps; machine-integer overflow is allowed."
    rprop := some ``NonnegativeDaysAlwaysMonotoneReasonable,
    rweaken := some ``NonnegativeDaysAlwaysMonotoneReasonable_weaken,
    rstatus := .proven, rthm := some ``NonnegativeDaysAlwaysMonotoneReasonable_proven },
  { id := "dates-arithmetic-month-number", juliaFile := "stdlib/Dates/src/arithmetic.jl", juliaFns := ["monthwrap"], statement := "Month arithmetic always produces a month number between one and twelve.", source := "comment arithmetic.jl:43: monthwrap adds two months with wraparound behavior", status := .proven, prop := ``MonthNumberValid, thm := some ``monthNumberValid },
  { id := "dates-arithmetic-month-clamp", juliaFile := "stdlib/Dates/src/arithmetic.jl", juliaFns := ["+(Date,Month)", "+(DateTime,Month)"], statement := "Month-end clamping never raises the day-of-month.", source := "invariant; arithmetic.jl:49-61", status := .proven, prop := ``MonthClampingNeverIncreasesDay, thm := some ``monthClampingNeverIncreasesDay },
  { id := "dates-arithmetic-year-clamp", juliaFile := "stdlib/Dates/src/arithmetic.jl", juliaFns := ["+(Date,Year)", "+(DateTime,Year)"], statement := "Year clamping never raises the day-of-month.", source := "invariant; arithmetic.jl:25-31", status := .proven, prop := ``YearClampingNeverIncreasesDay, thm := some ``yearClampingNeverIncreasesDay },
  { id := "dates-arithmetic-year-month", juliaFile := "stdlib/Dates/src/arithmetic.jl", juliaFns := ["+(Date,Year)", "+(DateTime,Year)"], statement := "Year arithmetic preserves the month field before reconstruction.", source := "invariant; arithmetic.jl:25-31", status := .proven, prop := ``YearPreservesMonth, thm := some ``yearPreservesMonth },
  { id := "dates-arithmetic-month-inverse", juliaFile := "stdlib/Dates/src/arithmetic.jl", juliaFns := ["+(Date,Month)", "-(Date,Month)"], statement := "Month addition followed by subtraction recovers the starting Date.", source := "stronger consistency candidate; calendar clamping explicitly allows failure", status := .refuted, refutationEvidence := .runtime, prop := ``MonthAdditionInverse, thm := some ``monthAdditionInverse_refuted, issue := "not searched", notes := "2015-01-31 -> 2015-02-28 -> 2015-01-28; documented clamping, not a bug claim."
    rprop := some ``MonthAdditionInverseReasonable, rweaken := some ``MonthAdditionInverseReasonable_weaken
    rstatus := .refuted, rthm := some ``MonthAdditionInverseReasonable_refuted },
  { id := "dates-arithmetic-month-associative", juliaFile := "stdlib/Dates/src/arithmetic.jl", juliaFns := ["+(Date,Month)"], statement := "Sequential Month additions equal addition of their sum.", source := "stronger consistency candidate; Dates manual explicitly explains lost associativity", status := .refuted, refutationEvidence := .runtime, prop := ``MonthAdditionAssociative, thm := some ``monthAdditionAssociative_refuted, issue := "not searched", notes := "2015-01-29 + Month(1) + Month(1) is 2015-03-28, while +Month(2) is 2015-03-29; documented allowed."
    rprop := some ``MonthAdditionAssociativeReasonable, rweaken := some ``MonthAdditionAssociativeReasonable_weaken
    rstatus := .refuted, rthm := some ``MonthAdditionAssociativeReasonable_refuted },
  { id := "dates-arithmetic-time-normalized", juliaFile := "stdlib/Dates/src/arithmetic.jl", juliaFns := ["+(Time,Nanosecond)"], statement := "Every nanosecond addition returns a time in the half-open daily range.", source := "invariant; arithmetic.jl:85 and types.jl Time normalization", status := .proven, prop := ``TimeAdditionNormalized, thm := some ``timeAdditionNormalized },
  { id := "dates-arithmetic-time-inverse", juliaFile := "stdlib/Dates/src/arithmetic.jl", juliaFns := ["+(Time,Nanosecond)", "-(Time,Nanosecond)"], statement := "Nanosecond addition and subtraction cancel for every valid Time and period count.", source := "stronger reversibility candidate; arithmetic.jl:85-86", status := .refuted, refutationEvidence := .runtime, prop := ``TimeAdditionInverse, thm := some ``timeAdditionInverse_refuted, issue := "not searched",
    notes := "Time(1) with typemax(Int64) nanoseconds returns 5126290448384 ns after add/sub, due to wrap before modulo-day."
    rprop := some ``TimeAdditionInverseReasonable, rweaken := some ``TimeAdditionInverseReasonable_weaken,
    rstatus := .proven, rthm := some ``TimeAdditionInverseReasonable_proven },
  { id := "dates-arithmetic-time-modulo-bounded", juliaFile := "stdlib/Dates/src/arithmetic.jl", juliaFns := ["+(Time,Nanosecond)"], statement := "Representable nanosecond sums agree with unbounded addition modulo one day.", source := "invariant; arithmetic.jl:85", status := .proven, prop := ``TimeAdditionModuloDayWhenRepresentable, thm := some ``timeAdditionModuloDayWhenRepresentable },
  { id := "dates-arithmetic-month-year-consistency", juliaFile := "stdlib/Dates/src/arithmetic.jl", juliaFns := ["+(Date,Month)", "+(Date,Year)"], statement := "Adding twelve months per year agrees with adding years over all stored counts.", source := "stronger cross-unit consistency candidate; arithmetic.jl:25-61", status := .refuted, refutationEvidence := .runtime, prop := ``MonthYearAgreement, thm := some ``monthYearAgreement_refuted, issue := "not searched",
    rprop := some ``MonthYearAgreementReasonable, rweaken := some ``MonthYearAgreementReasonable_weaken,
    rstatus := .proven, rthm := some ``MonthYearAgreementReasonable_proven,
    notes := "For Date(2000,1,1) and typemin(Int64), multiplying the year count by12 wraps to zero; adding Year(typemin) instead returns raw day count6986704317918222795. Machine overflow is allowed." },
  { id := "dates-arithmetic-month-year-bounded", juliaFile := "stdlib/Dates/src/arithmetic.jl", juliaFns := ["+(Date,Month)", "+(Date,Year)"], statement := "Twelve months per year agrees with Year addition when the calendar month is valid and all month-index intermediates fit Int64.", source := "invariant; arithmetic.jl:25-61", status := .proven, prop := ``MonthYearAgreementWhenRepresentable, thm := some ``monthYearAgreementWhenRepresentable_proven,
    rprop := some ``MonthYearAgreementWhenRepresentableReasonable,
    rweaken := some ``MonthYearAgreementWhenRepresentableReasonable_weaken,
    rstatus := .proven, rthm := some ``MonthYearAgreementWhenRepresentableReasonable_proven,
    notes := "Preconditions describe exact source intermediate representability." }
]

end JuliaLean.Proofs.Search.dates.Arithmetic
