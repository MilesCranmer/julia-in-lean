import JuliaLean.Proofs.Search.dates.CalendarBridge

/-!
Constructor/accessor consistency over the advertised Date year interval.
These supporting lemmas connect the source model to the independent
Gregorian specification; no restriction is made to a test grid.
-/
namespace JuliaLean.Proofs.Search.dates.CalendarConstruct
open JuliaLean JuliaLean.Dates CalendarMath CalendarInverse CalendarBridge

theorem totaldays_formula (c : Civil)
    (hy : -252522163911150 ≤ c.y.val ∧ c.y.val ≤ 252522163911149)
    (hm : 1 ≤ c.m.val ∧ c.m.val ≤ 12) :
    totaldays c = .ok (i (marchDays (shiftedYear c.y.val c.m.val)
      (monthOffset c.m.val + c.d.val) - 306)) := by
  generalize hyval : c.y.val = y at *
  generalize hdval : c.d.val = d at *
  have cy : c.y = i y := by rw [← hyval]; exact (int64_lit_self c.y).symm
  have cd : c.d = i d := by rw [← hdval]; exact (int64_lit_self c.d).symm
  have q0 (k : Int) : qfld (i y) k = i (y/k) :=
    literal_fld _ _ (by omega)
  have q1 (k : Int) : qfld (i (y-1)) k = i ((y-1)/k) :=
    literal_fld _ _ (by omega)
  have casesM := month_cases c.m.val hm
  rcases casesM with h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp [totaldays, h, cy, cd, shiftedYear, monthOffset, q0, q1, marchDays,
      literal_add, literal_sub, literal_scale365]
  all_goals
    congr 1
    omega

theorem civil_formula_inverse (c : Civil)
    (hy : -252522163911150 ≤ c.y.val ∧ c.y.val ≤ 252522163911149)
    (hm : 1 ≤ c.m.val ∧ c.m.val ≤ 12)
    (hd : 1 ≤ c.d.val ∧ c.d.val ≤ specMonthDays c.y.val c.m.val) :
    yearmonthday (i (marchDays (shiftedYear c.y.val c.m.val)
      (monthOffset c.m.val+c.d.val)-306)) = c := by
  have hz : -252522163911151 ≤ shiftedYear c.y.val c.m.val ∧
      shiftedYear c.y.val c.m.val ≤ 252522163911149 := by
    unfold shiftedYear
    split <;> omega
  have hvalid := shifted_day_valid c.y.val c.m.val c.d.val hm hd
  have hlow : shiftedYear c.y.val c.m.val = -252522163911151 →
      307 ≤ monthOffset c.m.val+c.d.val := by
    intro hzmin
    unfold shiftedYear at hzmin
    split at hzmin
    · have h12 : c.m.val = 1 ∨ c.m.val = 2 := by omega
      rcases h12 with h | h <;> simp [monthOffset, h] <;> omega
    · omega
  have hr := shifted_month_inverse c.y.val c.m.val c.d.val hm hd
  rw [model_march_inverse _ _ hz hvalid hlow]
  dsimp only at hr ⊢
  split
  · rename_i hgt
    simp only [hgt, ite_true] at hr
    rcases hr with ⟨hyout, hmout, hdout⟩
    rw [hdout, hyout, hmout, int64_lit_self, int64_lit_self, int64_lit_self]
  · rename_i hle
    simp only [hle, ite_false] at hr
    rcases hr with ⟨hyout, hmout, hdout⟩
    rw [hdout, hyout, hmout, int64_lit_self, int64_lit_self, int64_lit_self]

end JuliaLean.Proofs.Search.dates.CalendarConstruct
