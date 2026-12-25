import JuliaLean.Proofs.Search.dates.CalendarInverse

/-!
Supporting bridge from mathematical Gregorian conversion to the supplied
wrapping Int64 accessor. Arithmetic identities are mathematical lemmas;
no supplied definition is changed.
-/
namespace JuliaLean.Proofs.Search.dates.CalendarBridge
open JuliaLean JuliaLean.Dates CalendarMath CalendarInverse

theorem literal_add (a b : Int) : i a + i b = i (a+b) := by
  apply Subtype.ext
  change wrapInt .i64 (wrapInt .i64 a + wrapInt .i64 b) = wrapInt .i64 (a+b)
  simp [wrapInt, IntTy.signed, IntTy.bits]
  omega

theorem literal_sub (a b : Int) : i a - i b = i (a-b) := by
  apply Subtype.ext
  change wrapInt .i64 (wrapInt .i64 a - wrapInt .i64 b) = wrapInt .i64 (a-b)
  simp [wrapInt, IntTy.signed, IntTy.bits]
  omega

theorem literal_scale (k n : Int) (hk : k = 5 ∨ k = 100 ∨ k = 153 ∨ k = 365) :
    i k * i n = i (k*n) := by
  apply Subtype.ext
  change wrapInt .i64 (wrapInt .i64 k * wrapInt .i64 n) = wrapInt .i64 (k*n)
  rcases hk with h | h | h | h <;> subst k <;>
    simp [wrapInt, IntTy.signed, IntTy.bits] <;> omega

theorem literal_scale5 (n : Int) : i 5 * i n = i (5*n) :=
  literal_scale _ _ (by omega)
theorem literal_scale100 (n : Int) : i 100 * i n = i (100*n) :=
  literal_scale _ _ (by omega)
theorem literal_scale153 (n : Int) : i 153 * i n = i (153*n) :=
  literal_scale _ _ (by omega)
theorem literal_scale365 (n : Int) : i 365 * i n = i (365*n) :=
  literal_scale _ _ (by omega)

theorem literal_fld (n k : Int)
    (hn : -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807) :
    qfld (i n) k = i (n/k) := by
  unfold qfld
  rw [int64_lit_val n hn]
  rfl

theorem literal_div_nonnegative (n k : Int)
    (hn : 0 ≤ n ∧ n ≤ 9223372036854775807) :
    qdiv (i n) k = i (n/k) := by
  unfold qdiv
  rw [int64_lit_val n (by omega), Int.tdiv_eq_ediv_of_nonneg hn.1]
  rfl

theorem model_march_inverse (z c : Int)
    (hz : -252522163911151 ≤ z ∧ z ≤ 252522163911149)
    (hc : MarchDayValid z c)
    (hlow : z = -252522163911151 → 307 ≤ c) :
    yearmonthday (i (marchDays z c - 306)) =
      let m := (5*c+456)/153
      if m > 12 then
        ⟨i (z+1), i (m-12), i (c-(153*m-457)/5)⟩
      else ⟨i z, i m, i (c-(153*m-457)/5)⟩ := by
  let n := marchDays z c
  let b := z/100-z/400
  have hcBounds : 1 ≤ c ∧ c ≤ 366 := by
    unfold MarchDayValid at hc
    split at hc <;> omega
  have hNumerator : 100*b+(100*n-25) = 36525*z+100*c-25-25*(z%4) := by
    dsimp [b, n, marchDays]
    omega
  have hNumeratorBounds :
      -9223372036854775808 ≤ 100*b+(100*n-25) ∧
      100*b+(100*n-25) ≤ 9223372036854775807 := by
    rw [hNumerator]
    by_cases hzmin : z = -252522163911151
    · have := hlow hzmin
      omega
    · omega
  have hFirstBounds : -9223372036854775808 ≤ 100*n-25 ∧
      100*n-25 ≤ 9223372036854775807 := by
    by_cases hz0 : 0 ≤ z
    · have hb0 : 0 ≤ b := by dsimp [b]; omega
      have hn0 : 0 ≤ n := by dsimp [n, marchDays]; omega
      omega
    · have hb0 : b ≤ 0 := by dsimp [b]; omega
      have hn0 : n ≤ 366 := by dsimp [n, marchDays]; omega
      omega
  have hzBounds : -9223372036854775808 ≤ z ∧ z ≤ 9223372036854775807 := by omega
  have haBounds : -9223372036854775808 ≤ z/100 ∧ z/100 ≤ 9223372036854775807 := by omega
  have ha : qfld (i (100*n-25)) 3652425 = i (z/100) := by
    rw [literal_fld _ _ hFirstBounds, century_extraction z c hc]
  have hb : qfld (i (z/100)) 4 = i (z/400) := by
    rw [literal_fld _ _ haBounds]
    congr 1
    omega
  have hy : qfld (i (100*(z/100-z/400)+(100*n-25))) 36525 = i z := by
    rw [literal_fld _ _ hNumeratorBounds]
    congr 1
    have hm := shifted_year_extraction z c hc
    have hcentury := century_extraction z c hc
    have hdiv : z/100/4 = z/400 := by omega
    simpa only [hcentury, hdiv] using hm
  have hqz : qfld (i z) 4 = i (z/4) := literal_fld _ _ hzBounds
  have hday : (z/100-z/400)+n-365*z-z/4 = c := by
    dsimp [n, marchDays]
    omega
  let m := (5*c+456)/153
  have hmBounds : 3 ≤ m ∧ m ≤ 14 := by dsimp [m]; omega
  have hm : qdiv (i (5*c+456)) 153 = i m := by
    exact literal_div_nonnegative _ _ (by omega)
  have hd : qdiv (i (153*m-457)) 5 = i ((153*m-457)/5) := by
    exact literal_div_nonnegative _ _ (by omega)
  have hmVal : (i m).val = m := int64_lit_val _ (by omega)
  change yearmonthday (i (n-306)) = _
  simp only [yearmonthday, literal_add, literal_sub, literal_scale100,
    literal_scale365, literal_scale5, literal_scale153, Int.sub_add_cancel,
    ha, hb, hy, hqz, hday, hm, hd, hmVal]
  rfl

end JuliaLean.Proofs.Search.dates.CalendarBridge
