import JuliaLean.stdlib.Dates.src.types
import JuliaLean.Reasonable
import JuliaLean.stdlib.Dates.src.parse

/-!
Arithmetic lemmas for the supplied Int64 representation. These are supporting
lemmas, not new Julia models or registered behavioural properties.
-/

namespace JuliaLean.Proofs.Search.dates
open JuliaLean JuliaLean.Dates

@[simp] theorem jl_bind_ok {α β : Type} (a : α) (f : α → Jl β) :
    (Except.ok a >>= f) = f a := rfl

@[simp] theorem jl_bind_error {α β : Type} (e : JlError) (f : α → Jl β) :
    ((Except.error e : Jl α) >>= f) = .error e := rfl

@[simp] theorem jl_pure {α : Type} (a : α) : (pure a : Jl α) = .ok a := rfl

@[simp] theorem jl_throw {α : Type} (e : JlError) : (throw e : Jl α) = .error e := rfl

@[simp] theorem jl_map_ok {α β : Type} (f : α → β) (a : α) :
    f <$> (Except.ok a : Jl α) = .ok (f a) := rfl

@[simp] theorem jl_map_error {α β : Type} (f : α → β) (e : JlError) :
    f <$> (Except.error e : Jl α) = .error e := rfl

/-- Independent proleptic Gregorian divisibility rule. -/
def GregorianLeap (y : Int) : Prop := 4 ∣ y ∧ (¬ 100 ∣ y ∨ 400 ∣ y)

instance (y : Int) : Decidable (GregorianLeap y) :=
  inferInstanceAs (Decidable (4 ∣ y ∧ (¬ 100 ∣ y ∨ 400 ∣ y)))

theorem leap_matches_divisibility (y : I) :
    isleapyear y = true ↔ GregorianLeap y.val := by
  simp [isleapyear, GregorianLeap, Int.dvd_iff_tmod_eq_zero]

/-- Civil calendar month length, independent of the indexed model table. -/
def specMonthDays (y m : Int) : Int :=
  if m = 2 then (if GregorianLeap y then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

theorem specMonthDays_bounds (y m : Int) :
    28 ≤ specMonthDays y m ∧ specMonthDays y m ≤ 31 := by
  simp only [specMonthDays]
  split <;> split <;> omega

theorem int64_bounds (x : I) :
    -9223372036854775808 ≤ x.val ∧ x.val ≤ 9223372036854775807 := by
  simpa [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] using x.property

theorem reasonable_int64_bounds (x : I) (h : JuliaLean.Reasonable.ReasonableJInt x) :
    -2147483648 ≤ x.val ∧ x.val ≤ 2147483648 := by
  change x.val.natAbs ≤ 2147483648 at h
  by_cases hx : 0 ≤ x.val
  · have he := Int.natAbs_of_nonneg hx
    omega
  · have he := Int.ofNat_natAbs_of_nonpos (show x.val ≤ 0 by omega)
    omega

@[simp] theorem int64_lit_val (n : Int)
    (h : -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807) :
    (i n).val = n := by
  change wrapInt .i64 n = n
  apply wrapInt_of_inRange
  simpa [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] using h

theorem int64_lit_self (x : I) : i x.val = x := by
  apply Subtype.ext
  exact int64_lit_val x.val (int64_bounds x)

theorem int64_add_val (x y : I)
    (h : -9223372036854775808 ≤ x.val + y.val ∧
      x.val + y.val ≤ 9223372036854775807) :
    (x + y).val = x.val + y.val := by
  change wrapInt .i64 (x.val + y.val) = x.val + y.val
  apply wrapInt_of_inRange
  simpa [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] using h

theorem int64_sub_val (x y : I)
    (h : -9223372036854775808 ≤ x.val - y.val ∧
      x.val - y.val ≤ 9223372036854775807) :
    (x - y).val = x.val - y.val := by
  change wrapInt .i64 (x.val - y.val) = x.val - y.val
  apply wrapInt_of_inRange
  simpa [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] using h

theorem int64_mul_val (x y : I)
    (h : -9223372036854775808 ≤ x.val * y.val ∧
      x.val * y.val ≤ 9223372036854775807) :
    (x * y).val = x.val * y.val := by
  change wrapInt .i64 (x.val * y.val) = x.val * y.val
  apply wrapInt_of_inRange
  simpa [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] using h

@[simp] theorem int64_add_zero (x : I) : x + i 0 = x := by
  apply Subtype.ext
  change wrapInt .i64 (x.val + 0) = x.val
  simpa only [Int.add_zero] using wrapInt_of_inRange .i64 x.val x.property

@[simp] theorem int64_zero_add (x : I) : i 0 + x = x := by
  apply Subtype.ext
  change wrapInt .i64 (0 + x.val) = x.val
  simpa only [Int.zero_add] using wrapInt_of_inRange .i64 x.val x.property

@[simp] theorem int64_sub_zero (x : I) : x - i 0 = x := by
  apply Subtype.ext
  change wrapInt .i64 (x.val - 0) = x.val
  simpa only [Int.sub_zero] using wrapInt_of_inRange .i64 x.val x.property

@[simp] theorem int64_sub_self (x : I) : x - x = i 0 := by
  apply Subtype.ext
  change wrapInt .i64 (x.val - x.val) = 0
  simp [wrapInt, IntTy.signed, IntTy.bits]

theorem int64_add_sub_cancel (x y : I) : (x + y) - y = x := by
  apply Subtype.ext
  change wrapInt .i64 (wrapInt .i64 (x.val + y.val) - y.val) = x.val
  have hx := int64_bounds x
  simp [wrapInt, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at *
  omega

theorem int64_sub_add_cancel (x y : I) : (x - y) + y = x := by
  apply Subtype.ext
  change wrapInt .i64 (wrapInt .i64 (x.val - y.val) + y.val) = x.val
  have hx := int64_bounds x
  simp [wrapInt, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at *
  omega

theorem qmod_val_of_pos (x : I) (n : Int)
    (hn : 0 < n) (hmax : n ≤ 9223372036854775807) :
    (qmod x n).val = x.val % n := by
  have hlo := Int.emod_nonneg x.val (by omega : n ≠ 0)
  have hhi := Int.emod_lt_of_pos x.val hn
  change wrapInt .i64 (x.val % n) = x.val % n
  apply wrapInt_of_inRange
  simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]
  omega

theorem qmod_bounds_of_pos (x : I) (n : Int)
    (hn : 0 < n) (hmax : n ≤ 9223372036854775807) :
    0 ≤ (qmod x n).val ∧ (qmod x n).val < n := by
  rw [qmod_val_of_pos x n hn hmax]
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hn⟩

/-! ### Decimal printer inverse

`Dates.decimal` (io.jl:193-195) delegates to the integer printer at
base/intfuncs.jl:983-1018 and 1101-1119. The lemmas below show that, for a
positive pad, it emits an optional minus sign followed by the zero-padded
ASCII decimal digits of `abs(x)`. -/

/-- ASCII decimal digits of `m mod 10^k`, most significant first, zero padded to `k`. -/
def decDigitsLow : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, m => decDigitsLow k (m / 10) ++ [48 + m % 10]

theorem decDigitsLow_length (k m : Nat) : (decDigitsLow k m).length = k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    have e : decDigitsLow (k + 1) m = decDigitsLow k (m / 10) ++ [48 + m % 10] := rfl
    simp [e, ih]

theorem decDigitsLow_isDigit (k m : Nat) :
    ∀ d ∈ decDigitsLow k m, JuliaLean.Dates.isDigit d = true := by
  induction k generalizing m with
  | zero =>
    intro d hd
    exact absurd hd List.not_mem_nil
  | succ k ih =>
    intro d hd
    have e : decDigitsLow (k + 1) m = decDigitsLow k (m / 10) ++ [48 + m % 10] := rfl
    rw [e, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | hd
    · exact ih (m / 10) d hd
    · subst hd
      show decide (48 ≤ 48 + m % 10 ∧ 48 + m % 10 ≤ 57) = true
      exact decide_eq_true ⟨by omega, by omega⟩

theorem decDigitsLow_value (k m : Nat) (h : m < 10 ^ k) :
    (decDigitsLow k m).foldl (fun (acc : Int) (d : Nat) => acc * 10 + (d : Int) - 48) 0 =
      (m : Int) := by
  induction k generalizing m with
  | zero =>
    have hm : m = 0 := by
      rw [Nat.pow_zero] at h
      omega
    subst hm
    rfl
  | succ k ih =>
    have hq : m / 10 < 10 ^ k := by
      rw [Nat.pow_succ] at h
      omega
    have e : decDigitsLow (k + 1) m = decDigitsLow k (m / 10) ++ [48 + m % 10] := rfl
    rw [e, List.foldl_append, ih (m / 10) hq]
    show ((m / 10 : Nat) : Int) * 10 + ((48 + m % 10 : Nat) : Int) - 48 = (m : Int)
    omega

theorem decDigitsLow_head (k m : Nat) : ∃ c, decDigitsLow (k + 1) m = c :: decDigitsLow k m := by
  induction k generalizing m with
  | zero => exact ⟨48 + m % 10, rfl⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih (m / 10)
    refine ⟨c, ?_⟩
    show decDigitsLow (k + 1) (m / 10) ++ [48 + m % 10] =
      c :: (decDigitsLow k (m / 10) ++ [48 + m % 10])
    rw [hc, List.cons_append]

theorem decDigitsLow_two (k Y : Nat) (S : List Nat) :
    decDigitsLow k (Y / 100) ++
        ParsePrint.IntPrint.d100lo (Y % 100) :: ParsePrint.IntPrint.d100hi (Y % 100) :: S =
      decDigitsLow (k + 1 + 1) Y ++ S := by
  have e : decDigitsLow (k + 1 + 1) Y =
      decDigitsLow k (Y / 10 / 10) ++ [48 + Y / 10 % 10] ++ [48 + Y % 10] := rfl
  have h1 : Y / 10 / 10 = Y / 100 := by omega
  have h2 : 48 + Y / 10 % 10 = ParsePrint.IntPrint.d100lo (Y % 100) := by
    show 48 + Y / 10 % 10 = 48 + Y % 100 / 10
    omega
  have h3 : 48 + Y % 10 = ParsePrint.IntPrint.d100hi (Y % 100) := by
    show 48 + Y % 10 = 48 + Y % 100 % 10
    omega
  rw [e, h1, h2, h3]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem decU64_bounds (y : JInt .u64) : 0 ≤ y.val ∧ y.val ≤ 18446744073709551615 := by
  simpa [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] using y.property

theorem decU64_wrap (v : Int) (h0 : 0 ≤ v) (h1 : v ≤ 18446744073709551615) :
    wrapInt .u64 v = v := by
  apply wrapInt_of_inRange
  simpa [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] using And.intro h0 h1

theorem decI64_wrap (v : Int) (h0 : -9223372036854775808 ≤ v) (h1 : v ≤ 9223372036854775807) :
    wrapInt .i64 v = v :=
  int64_lit_val v ⟨h0, h1⟩

theorem decI64_small_sub (N b : Int) (h0 : 0 ≤ N) (h1 : N ≤ 100) (hb : b = 0 ∨ b = 1) :
    wrapInt .i64 (N - wrapInt .i64 b) = N - b := by
  have hbw : wrapInt .i64 b = b := decI64_wrap b (by omega) (by omega)
  rw [hbw]
  exact decI64_wrap _ (by omega) (by omega)

theorem decU64_rem_self (x : JInt .u64) : (JInt.rem .u64 x).val = x.val := by
  have hb := decU64_bounds x
  exact decU64_wrap x.val hb.1 hb.2

theorem decU64_udiv100 (y : JInt .u64) :
    (ParsePrint.udivLit y 100).val.toNat = y.val.toNat / 100 := by
  have hb := decU64_bounds y
  have h : (ParsePrint.udivLit y 100).val = ((y.val.toNat / 100 : Nat) : Int) := by
    show wrapInt .u64 ((y.val.toNat / 100 : Nat) : Int) = _
    exact decU64_wrap _ (by omega) (by omega)
  omega

theorem decU64_rem100 (y : JInt .u64) :
    (y - ParsePrint.udivLit y 100 * JInt.lit .u64 100).val.toNat = y.val.toNat % 100 := by
  have hb := decU64_bounds y
  have hd : (ParsePrint.udivLit y 100).val = ((y.val.toNat / 100 : Nat) : Int) := by
    show wrapInt .u64 ((y.val.toNat / 100 : Nat) : Int) = _
    exact decU64_wrap _ (by omega) (by omega)
  have hl : (JInt.lit .u64 100).val = 100 := by
    show wrapInt .u64 100 = 100
    exact decU64_wrap 100 (by omega) (by omega)
  have hp : (ParsePrint.udivLit y 100 * JInt.lit .u64 100).val =
      ((y.val.toNat / 100 : Nat) : Int) * 100 := by
    show wrapInt .u64 ((ParsePrint.udivLit y 100).val * (JInt.lit .u64 100).val) = _
    rw [hd, hl]
    exact decU64_wrap _ (by omega) (by omega)
  have hs : (y - ParsePrint.udivLit y 100 * JInt.lit .u64 100).val =
      y.val - ((y.val.toNat / 100 : Nat) : Int) * 100 := by
    show wrapInt .u64 (y.val - (ParsePrint.udivLit y 100 * JInt.lit .u64 100).val) = _
    rw [hp]
    exact decU64_wrap _ (by omega) (by omega)
  omega

theorem decSetRepLast (k : Nat) (S : List Nat) (v : Nat) :
    (List.replicate (k + 1) 0 ++ S).set k v = List.replicate k 0 ++ v :: S := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show 0 :: (List.replicate (k + 1) 0 ++ S).set k v = 0 :: (List.replicate k 0 ++ v :: S)
    rw [ih]

theorem decStoreRep (k : Nat) (S : List Nat) (v : Nat) (i : Int)
    (hi : i = ((k + 1 : Nat) : Int)) :
    ParsePrint.IntPrint.store (List.replicate (k + 1) 0 ++ S) i v =
      List.replicate k 0 ++ v :: S := by
  subst hi
  show (List.replicate (k + 1) 0 ++ S).set ((((k + 1 : Nat) : Int) - 1).toNat) v = _
  rw [show (((k + 1 : Nat) : Int) - 1).toNat = k by omega]
  exact decSetRepLast k S v

theorem decChunkLoop_u64 (f : Nat) (buf : List Nat) (x : JInt .u64) (j : Int) :
    ParsePrint.IntPrint.decChunkLoop f (buf, x, j) = (buf, x, j) := by
  cases f with
  | zero => rfl
  | succ f =>
    have hx := (decU64_bounds x).2
    have hmax : IntTy.max .u64 = 18446744073709551615 := by decide
    show (if j > 9 ∧ x.val > IntTy.max .u64 then _ else (buf, x, j)) = (buf, x, j)
    rw [if_neg]
    intro h
    have h2 := h.2
    omega

theorem decPairLoop_succ (f : Nat) (buf : List Nat) (y : JInt .u64) (j : Int) :
    ParsePrint.IntPrint.decPairLoop (f + 1) (buf, y, j) =
      if j ≥ 2 then
        ParsePrint.IntPrint.decPairLoop f
          (ParsePrint.IntPrint.store
            (ParsePrint.IntPrint.store buf j
              (ParsePrint.IntPrint.d100hi
                (y - ParsePrint.udivLit y 100 * JInt.lit .u64 100).val.toNat))
            (j - 1)
            (ParsePrint.IntPrint.d100lo
              (y - ParsePrint.udivLit y 100 * JInt.lit .u64 100).val.toNat),
           ParsePrint.udivLit y 100, j - 2)
      else (buf, y, j) := rfl

theorem decPairStep (f k : Nat) (S : List Nat) (y : JInt .u64) :
    ParsePrint.IntPrint.decPairLoop (f + 1)
        (List.replicate (k + 1 + 1) 0 ++ S, y, ((k + 1 + 1 : Nat) : Int)) =
      ParsePrint.IntPrint.decPairLoop f
        (List.replicate k 0 ++ ParsePrint.IntPrint.d100lo (y.val.toNat % 100) ::
            ParsePrint.IntPrint.d100hi (y.val.toNat % 100) :: S,
          ParsePrint.udivLit y 100, (k : Int)) := by
  rw [decPairLoop_succ, if_pos (show ((k + 1 + 1 : Nat) : Int) ≥ 2 by omega), decU64_rem100,
    decStoreRep (k + 1) S _ ((k + 1 + 1 : Nat) : Int) rfl,
    decStoreRep k _ _ (((k + 1 + 1 : Nat) : Int) - 1) (by omega),
    show ((k + 1 + 1 : Nat) : Int) - 2 = (k : Int) by omega]

/-- Loop invariant of the two-digit writer: the unwritten zero prefix of length `j`,
followed by the low `j` digits of the remaining quotient, spells the target. -/
theorem decPairLoop_spec (f : Nat) : ∀ (j : Nat) (S T : List Nat) (y : JInt .u64),
    j < 2 * f + 2 → decDigitsLow j y.val.toNat ++ S = T →
    ∃ (r : Nat) (S' : List Nat) (y' : JInt .u64), r < 2 ∧
      ParsePrint.IntPrint.decPairLoop f (List.replicate j 0 ++ S, y, (j : Int)) =
        (List.replicate r 0 ++ S', y', (r : Int)) ∧
      decDigitsLow r y'.val.toNat ++ S' = T := by
  induction f with
  | zero =>
    intro j S T y hj hT
    exact ⟨j, S, y, by omega, rfl, hT⟩
  | succ f ih =>
    intro j S T y hj hT
    by_cases hj2 : j < 2
    · refine ⟨j, S, y, hj2, ?_, hT⟩
      rw [decPairLoop_succ, if_neg (show ¬ (j : Int) ≥ 2 by omega)]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 + 1 := ⟨j - 2, by omega⟩
      obtain ⟨r, S', y', hr, h1, h2⟩ := ih k
        (ParsePrint.IntPrint.d100lo (y.val.toNat % 100) ::
          ParsePrint.IntPrint.d100hi (y.val.toNat % 100) :: S)
        T (ParsePrint.udivLit y 100) (by omega)
        (by rw [decU64_udiv100, decDigitsLow_two, hT])
      exact ⟨r, S', y', hr, (decPairStep f k S y).trans h1, h2⟩

theorem decPairLoop_newBuf (f k : Nat) (y : JInt .u64) (hk : k < 2 * f + 2) :
    ∃ (r : Nat) (S' : List Nat) (y' : JInt .u64), r < 2 ∧
      ParsePrint.IntPrint.decPairLoop f (ParsePrint.IntPrint.newBuf (k : Int), y, (k : Int)) =
        (List.replicate r 0 ++ S', y', (r : Int)) ∧
      decDigitsLow r y'.val.toNat ++ S' = decDigitsLow k y.val.toNat := by
  obtain ⟨r, S', y', hr, h1, h2⟩ :=
    decPairLoop_spec f k [] (decDigitsLow k y.val.toNat) y hk (List.append_nil _)
  have e : ParsePrint.IntPrint.newBuf (k : Int) = List.replicate k 0 ++ [] :=
    (List.append_nil (List.replicate k 0)).symm
  exact ⟨r, S', y', hr, by rw [e]; exact h1, h2⟩

set_option maxRecDepth 100000 in
/-- `1233/4096` brackets `log10 2` closely enough for every UInt64 bit length. -/
theorem decimal64_table (L : Nat) (h : L < 64) :
    2 ^ (L + 1) ≤ 10 ^ (1233 * (L + 1) / 4096 + 1) ∧
      10 ^ (1233 * (L + 1) / 4096 - 1) ≤ 2 ^ L := by
  have hcases :
      L = 0 ∨ L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨
      L = 8 ∨ L = 9 ∨ L = 10 ∨ L = 11 ∨ L = 12 ∨ L = 13 ∨ L = 14 ∨ L = 15 ∨
      L = 16 ∨ L = 17 ∨ L = 18 ∨ L = 19 ∨ L = 20 ∨ L = 21 ∨ L = 22 ∨ L = 23 ∨
      L = 24 ∨ L = 25 ∨ L = 26 ∨ L = 27 ∨ L = 28 ∨ L = 29 ∨ L = 30 ∨ L = 31 ∨
      L = 32 ∨ L = 33 ∨ L = 34 ∨ L = 35 ∨ L = 36 ∨ L = 37 ∨ L = 38 ∨ L = 39 ∨
      L = 40 ∨ L = 41 ∨ L = 42 ∨ L = 43 ∨ L = 44 ∨ L = 45 ∨ L = 46 ∨ L = 47 ∨
      L = 48 ∨ L = 49 ∨ L = 50 ∨ L = 51 ∨ L = 52 ∨ L = 53 ∨ L = 54 ∨ L = 55 ∨
      L = 56 ∨ L = 57 ∨ L = 58 ∨ L = 59 ∨ L = 60 ∨ L = 61 ∨ L = 62 ∨ L = 63 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide


private theorem bitLength_u64 (x : JInt .u64) (hx : x.val ≠ 0) (h : x.val.toNat.log2 < 64) :
    IntArith.PowersDigits.topSetBit x = x.val.toNat.log2 + 1 := by
  have hr : (JInt.rem IntTy.u64 x).val = x.val := decU64_rem_self x
  change 64 - (64 - (JInt.rem IntTy.u64 x).val.toNat.log2 -
    (if x.val = 0 then 0 else 1)) = x.val.toNat.log2 + 1
  rw [hr, if_neg hx]
  omega

private theorem decimal64_count (x : JInt .u64) (b : Nat)
    (h : IntArith.PowersDigits.topSetBit x = b) (hb : b ≤ 64) :
    let q := 1233 * b / 4096
    (IntArith.PowersDigits.decimal64 x).val =
      if x.val < (10 : Int) ^ q then (q : Int) else ((q + 1 : Nat) : Int) := by
  let q := 1233 * b / 4096
  have hq : q ≤ 20 := by dsimp only [q]; omega
  let z := JInt.lit .i64 (IntArith.PowersDigits.topSetBit x : Int)
  let nd := JInt.wrap .i64 (((JInt.lit .i64 1233 * z).val / 4096) + 1)
  have hz : z.val = (b : Int) := by
    change wrapInt .i64 (IntArith.PowersDigits.topSetBit x : Int) = _
    rw [h]
    exact decI64_wrap _ (by omega) (by omega)
  have hp : (JInt.lit .i64 1233 * z).val = 1233 * (b : Int) := by
    change wrapInt .i64 ((JInt.lit .i64 1233).val * z.val) = _
    rw [hz, show (JInt.lit .i64 1233).val = 1233 by decide]
    exact decI64_wrap _ (by omega) (by omega)
  have hn : nd.val = ((q + 1 : Nat) : Int) := by
    change wrapInt .i64 (((JInt.lit .i64 1233 * z).val / 4096) + 1) = _
    rw [hp]
    have he : 1233 * (b : Int) / 4096 + 1 = ((q + 1 : Nat) : Int) := by
      dsimp only [q]
      omega
    rw [he]
    exact decI64_wrap _ (by omega) (by omega)
  have he : nd.val.toNat - 1 = q := by rw [hn]; omega
  change wrapInt .i64 (nd.val - wrapInt .i64
    (if x.val < (10 : Int)^(nd.val.toNat - 1) then 1 else 0)) =
      if x.val < (10 : Int)^q then (q : Int) else ((q + 1 : Nat) : Int)
  rw [he, hn]
  by_cases hc : x.val < (10 : Int)^q
  · rw [if_pos hc, if_pos hc, decI64_small_sub _ 1 (by omega) (by omega) (Or.inr rfl)]
    omega
  · rw [if_neg hc, if_neg hc, decI64_small_sub _ 0 (by omega) (by omega) (Or.inl rfl)]
    simp

/-- base/intfuncs.jl:725-729 returns the exact decimal digit count of a nonzero UInt64. -/
theorem decimal64_spec (x : JInt .u64) (hx : x.val ≠ 0) :
    ∃ c : Nat, (IntArith.PowersDigits.decimal64 x).val = (c : Int) ∧
      x.val.toNat < 10 ^ c ∧ 0 < c ∧ 10 ^ (c - 1) ≤ x.val.toNat := by
  have hb := decU64_bounds x
  have hm0 : x.val.toNat ≠ 0 := by omega
  have h64 : x.val.toNat < 2 ^ 64 := by
    rw [show (2 : Nat) ^ 64 = 18446744073709551616 by decide]
    omega
  let l := x.val.toNat.log2
  have hl : l < 64 := (Nat.log2_lt hm0).2 h64
  have hlo : 2 ^ l ≤ x.val.toNat := Nat.log2_self_le hm0
  have hhi : x.val.toNat < 2 ^ (l + 1) := Nat.lt_log2_self
  have bits := bitLength_u64 x hx hl
  let q := 1233 * (l + 1) / 4096
  obtain ⟨t1, t2⟩ := decimal64_table l hl
  change 2 ^ (l + 1) ≤ 10 ^ (q + 1) at t1
  change 10 ^ (q - 1) ≤ 2 ^ l at t2
  have hv := decimal64_count x (l + 1) bits (by omega)
  change (IntArith.PowersDigits.decimal64 x).val =
    if x.val < (10 : Int)^q then (q : Int) else ((q + 1 : Nat) : Int) at hv
  have hp : (10 : Int)^q = ((10 ^ q : Nat) : Int) := (Int.natCast_pow 10 q).symm
  rw [hp] at hv
  by_cases hc : x.val.toNat < 10 ^ q
  · rw [if_pos (show x.val < (((10 : Nat)^q : Nat) : Int) by omega)] at hv
    have hpos : 0 < q := by
      by_cases hzero : q = 0
      · rw [hzero, Nat.pow_zero] at hc
        omega
      · omega
    exact ⟨q, hv, hc, hpos, Nat.le_trans t2 hlo⟩
  · rw [if_neg (show ¬ x.val < (((10 : Nat)^q : Nat) : Int) by omega)] at hv
    exact ⟨q + 1, hv, Nat.lt_of_lt_of_le hhi t1, by omega,
      by simpa only [Nat.add_sub_cancel] using Nat.le_of_not_lt hc⟩
theorem ndigits0z_ten_zero (x : JInt .u64) (hx : x.val = 0) :
    IntArith.PowersDigits.ndigits0z x (JInt.lit .i64 10) = .ok (JInt.lit .i64 0) := by
  unfold IntArith.PowersDigits.ndigits0z
  rw [if_neg (show ¬ (JInt.lit .i64 10).val < -1 by decide),
    if_pos (show (JInt.lit .i64 10).val > 1 by decide)]
  unfold IntArith.PowersDigits.ndigits0zpb
  rw [if_pos hx]
  try rfl

theorem ndigits0z_ten_ne (x : JInt .u64) (hx : x.val ≠ 0) :
    IntArith.PowersDigits.ndigits0z x (JInt.lit .i64 10) =
      .ok (IntArith.PowersDigits.decimal64 (JInt.rem .u64 (if x.val < 0 then -x else x))) := by
  unfold IntArith.PowersDigits.ndigits0z
  rw [if_neg (show ¬ (JInt.lit .i64 10).val < -1 by decide),
    if_pos (show (JInt.lit .i64 10).val > 1 by decide)]
  unfold IntArith.PowersDigits.ndigits0zpb
  rw [if_neg hx]
  try rfl

theorem ndigits_ten_zero (x : JInt .u64) (pad : JInt .i64) (hx : x.val = 0) :
    IntArith.PowersDigits.ndigits x (JInt.lit .i64 10) pad =
      .ok (if pad.val ≥ (JInt.lit .i64 0).val then pad else JInt.lit .i64 0) := by
  unfold IntArith.PowersDigits.ndigits
  rw [ndigits0z_ten_zero x hx]
  try rfl

theorem ndigits_ten_ne (x : JInt .u64) (pad : JInt .i64) (hx : x.val ≠ 0) :
    IntArith.PowersDigits.ndigits x (JInt.lit .i64 10) pad =
      .ok (if pad.val ≥ (IntArith.PowersDigits.decimal64 x).val then pad
        else IntArith.PowersDigits.decimal64 x) := by
  have hb := decU64_bounds x
  have hu : JInt.rem .u64 (if x.val < 0 then -x else x) = x := by
    rw [if_neg (show ¬ x.val < 0 by omega)]
    exact Subtype.ext (decU64_rem_self x)
  unfold IntArith.PowersDigits.ndigits
  rw [ndigits0z_ten_ne x hx, hu]
  try rfl

/-- The body of `IntPrint.dec` after its digit count, base/intfuncs.jl:986-1017. -/
def decTailModel (n : Int) (x : JInt .u64) (neg : Bool) : Jl ParsePrint.IntPrint.Buf := do
  let (buf, x, i) :=
    ParsePrint.IntPrint.decChunkLoop (n.toNat / 9 + 1) (ParsePrint.IntPrint.newBuf n, x, n)
  let y : JInt .u64 := JInt.rem .u64 x
  let (buf, y, i) := ParsePrint.IntPrint.decPairLoop (n.toNat / 2 + 1) (buf, y, i)
  let buf := if i > (if neg then 1 else 0) then
      ParsePrint.IntPrint.store buf i (48 + (y.val.toNat % 10) % 256) else buf
  pure (ParsePrint.IntPrint.signed neg buf)

theorem dec_unfold (x : JInt .u64) (pad : JInt .i64) (neg : Bool) :
    ParsePrint.IntPrint.dec x pad neg =
      (IntArith.PowersDigits.ndigits x (JInt.lit .i64 10) pad >>= fun nd =>
        decTailModel ((if neg then 1 else 0) + nd.val) x neg) := rfl

theorem decTailModel_spec (n : Int) (k D : Nat) (x : JInt .u64) (neg : Bool)
    (hn : n = (k : Int)) (hk : k = D + (if neg then 1 else 0)) :
    decTailModel n x neg = .ok ((if neg then [45] else []) ++ decDigitsLow D x.val.toNat) := by
  subst hn
  unfold decTailModel
  rw [decChunkLoop_u64]
  dsimp only
  obtain ⟨r, S', y', hr, hloop, hdig⟩ :=
    decPairLoop_newBuf (((k : Nat) : Int).toNat / 2 + 1) k (JInt.rem .u64 x) (by omega)
  rw [hloop]
  have hr2 : r = 0 ∨ r = 1 := by omega
  have hrx := decU64_rem_self x
  cases neg with
  | false =>
    have hkD : k = D := hk
    rcases hr2 with rfl | rfl
    · have hS : S' = decDigitsLow k (JInt.rem .u64 x).val.toNat := hdig
      show Except.ok S' = Except.ok (decDigitsLow D x.val.toNat)
      rw [hS, hkD, hrx]
    · have hS : (48 + y'.val.toNat % 10) :: S' = decDigitsLow k (JInt.rem .u64 x).val.toNat :=
        hdig
      have h256 : y'.val.toNat % 10 % 256 = y'.val.toNat % 10 := by omega
      show Except.ok ((48 + y'.val.toNat % 10 % 256) :: S') =
        Except.ok (decDigitsLow D x.val.toNat)
      rw [h256, hS, hkD, hrx]
  | true =>
    have hkD : k = D + 1 := hk
    obtain ⟨c, hc⟩ := decDigitsLow_head D (JInt.rem .u64 x).val.toNat
    rcases hr2 with rfl | rfl
    · have hS : S' = decDigitsLow k (JInt.rem .u64 x).val.toNat := hdig
      rw [hkD, hc] at hS
      show Except.ok (S'.set 0 45) = Except.ok (45 :: decDigitsLow D x.val.toNat)
      rw [hS, hrx, List.set_cons_zero]
    · have hS : (48 + y'.val.toNat % 10) :: S' = decDigitsLow k (JInt.rem .u64 x).val.toNat :=
        hdig
      rw [hkD, hc] at hS
      show Except.ok (45 :: S') = Except.ok (45 :: decDigitsLow D x.val.toNat)
      rw [(List.cons.inj hS).2, hrx]

/-- `dec(x, pad, neg)` for a nonnegative pad writes `pad`-padded decimal digits. -/
theorem intPrintDec_spec (x : JInt .u64) (pad : JInt .i64) (neg : Bool) (hpad : 0 ≤ pad.val) :
    ∃ D : Nat, ParsePrint.IntPrint.dec x pad neg =
        .ok ((if neg then [45] else []) ++ decDigitsLow D x.val.toNat) ∧
      pad.val ≤ (D : Int) ∧ x.val.toNat < 10 ^ D ∧
      (∀ w : Nat, (w : Int) = pad.val → x.val.toNat < 10 ^ w → D = w) := by
  obtain ⟨nd, hnd, c, hc0, hc1, hc2⟩ : ∃ nd : JInt .i64,
      IntArith.PowersDigits.ndigits x (JInt.lit .i64 10) pad = .ok nd ∧
      ∃ c : Nat, nd.val = max pad.val (c : Int) ∧ x.val.toNat < 10 ^ c ∧
        (0 < c → 10 ^ (c - 1) ≤ x.val.toNat) := by
    by_cases hx : x.val = 0
    · have h0 : (JInt.lit .i64 0).val = 0 := decI64_wrap 0 (by omega) (by omega)
      refine ⟨_, ndigits_ten_zero x pad hx, 0, ?_, ?_, ?_⟩
      · rw [if_pos (show pad.val ≥ (JInt.lit .i64 0).val by omega)]
        omega
      · rw [Nat.pow_zero]
        omega
      · intro h
        omega
    · obtain ⟨c, hcv, hc1, _, hc3⟩ := decimal64_spec x hx
      refine ⟨_, ndigits_ten_ne x pad hx, c, ?_, hc1, fun _ => hc3⟩
      by_cases hp : pad.val ≥ (IntArith.PowersDigits.decimal64 x).val
      · rw [if_pos hp]
        omega
      · rw [if_neg hp]
        omega
  have hcD : c ≤ (max pad.val (c : Int)).toNat := by omega
  refine ⟨(max pad.val (c : Int)).toNat, ?_, by omega,
    Nat.lt_of_lt_of_le hc1 (Nat.pow_le_pow_right (by omega) hcD), ?_⟩
  · have hn : (if neg then (1 : Int) else 0) + nd.val =
        (((max pad.val (c : Int)).toNat + (if neg then 1 else 0) : Nat) : Int) := by
      cases neg
      · show (0 : Int) + nd.val = (((max pad.val (c : Int)).toNat + 0 : Nat) : Int)
        omega
      · show (1 : Int) + nd.val = (((max pad.val (c : Int)).toNat + 1 : Nat) : Int)
        omega
    rw [dec_unfold, hnd]
    show decTailModel ((if neg then 1 else 0) + nd.val) x neg = _
    exact decTailModel_spec _ _ _ x neg hn rfl
  · intro w hw hmw
    have hcw : c ≤ w := by
      by_cases hlt : w < c
      · have h1 := hc2 (by omega)
        have h2 : 10 ^ w ≤ 10 ^ (c - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · omega
    omega

theorem decimal_eq_dec (x : I) (width : Nat) :
    JuliaLean.Dates.decimal x width =
      ParsePrint.IntPrint.dec (JInt.rem .u64 (if x.val < 0 then -x else x))
        (JInt.wrap .i64 (min (max (width : Int) (IntTy.min .i64)) (IntTy.max .i64)))
        (decide (x.val < 0)) := by
  first
  | rfl
  | (have h10 : (i 10).val = 10 := int64_lit_val 10 ⟨by omega, by omega⟩
     simp only [JuliaLean.Dates.decimal, ParsePrint.IntPrint.string,
       ParsePrint.IntPrint.splitSign, h10]
     try rfl)

/-- io.jl:193-195 with any positive width prints an optional sign and then
zero-padded decimal digits whose value is `abs(x)`. -/
theorem decimalDigits_inverse_general (x : I) (width : Nat) (hw0 : 0 < width)
    (hwmax : width ≤ 9223372036854775807) :
    ∃ ds : Bytes, ds ≠ [] ∧
      JuliaLean.Dates.decimal x width = .ok ((if x.val < 0 then [45] else []) ++ ds) ∧
      (∀ d ∈ ds, JuliaLean.Dates.isDigit d = true) ∧
      ds.foldl (fun (acc : Int) (d : Nat) => acc * 10 + (d : Int) - 48) 0 =
        (x.val.natAbs : Int) ∧
      (x.val.natAbs < 10 ^ width → ds.length = width) := by
  have hpad : (JInt.wrap .i64 (min (max (width : Int) (IntTy.min .i64))
      (IntTy.max .i64))).val = (width : Int) := by
    have hmin : IntTy.min .i64 = -9223372036854775808 := by decide
    have hmax : IntTy.max .i64 = 9223372036854775807 := by decide
    have hmm : min (max (width : Int) (-9223372036854775808)) 9223372036854775807 =
        (width : Int) := by omega
    show wrapInt .i64 (min (max (width : Int) (IntTy.min .i64)) (IntTy.max .i64)) = _
    rw [hmin, hmax, hmm]
    exact decI64_wrap _ (by omega) (by omega)
  have hnp : (JInt.rem .u64 (if x.val < 0 then -x else x)).val.toNat = x.val.natAbs := by
    have hb := int64_bounds x
    by_cases h : x.val < 0
    · rw [if_pos h]
      show (wrapInt .u64 (wrapInt .i64 (-x.val))).toNat = _
      by_cases hm : x.val = -9223372036854775808
      · rw [hm]
        decide
      · rw [decI64_wrap (-x.val) (by omega) (by omega),
          decU64_wrap (-x.val) (by omega) (by omega)]
        omega
    · rw [if_neg h]
      show (wrapInt .u64 x.val).toNat = _
      rw [decU64_wrap x.val (by omega) (by omega)]
      omega
  obtain ⟨D, hdec, hDpad, hDlt, hDw⟩ := intPrintDec_spec
    (JInt.rem .u64 (if x.val < 0 then -x else x))
    (JInt.wrap .i64 (min (max (width : Int) (IntTy.min .i64)) (IntTy.max .i64)))
    (decide (x.val < 0)) (by omega)
  rw [hnp] at hdec hDlt hDw
  refine ⟨decDigitsLow D x.val.natAbs, ?_, ?_, decDigitsLow_isDigit D x.val.natAbs,
    decDigitsLow_value D x.val.natAbs hDlt, ?_⟩
  · apply List.ne_nil_of_length_pos
    rw [decDigitsLow_length]
    omega
  · rw [decimal_eq_dec, hdec]
    by_cases h : x.val < 0
    · rw [if_pos h, if_pos (decide_eq_true h)]
    · rw [if_neg h, if_neg (fun h' => h (of_decide_eq_true h'))]
  · intro hlt
    rw [decDigitsLow_length]
    exact hDw width (by omega) hlt

/-- Public interface for Dates field printing: widths one to four. -/
theorem decimalDigits_inverse (x : I) (width : Nat) (hw0 : 0 < width) (hw : width ≤ 4)
    (_hx : x.val.natAbs ≤ 252522163911150) :
    ∃ ds : Bytes, ds ≠ [] ∧
      JuliaLean.Dates.decimal x width = .ok ((if x.val < 0 then [45] else []) ++ ds) ∧
      (∀ d ∈ ds, JuliaLean.Dates.isDigit d = true) ∧
      ds.foldl (fun (acc : Int) (d : Nat) => acc * 10 + (d : Int) - 48) 0 =
        (x.val.natAbs : Int) ∧
      (x.val.natAbs < 10 ^ width → ds.length = width) :=
  decimalDigits_inverse_general x width hw0 (by omega)

end JuliaLean.Proofs.Search.dates
