import JuliaLean.Proofs.Search.printf.Common

/-!
Positional arithmetic lemmas for the independently defined digit reader.
The digit writer is the supplied Printf helper; no implementation is copied.
The arithmetic lemmas quantify over every natural magnitude and every supported radix.
The final formatting lemma uses the digit-count bound for all fixed-width carriers.
-/

namespace JuliaLean.Proofs.Search.printf

open JuliaLean JuliaLean.Printf

/-- Every supported hexadecimal digit is decoded to its mathematical value. -/
theorem digitValue_hexdig (upper : Bool) (d : Nat) (hd : d < 16) :
    digitValue (hexdig upper d) = some d := by
  by_cases h : d < 10
  · have hr : 48 ≤ 48 + d ∧ 48 + d ≤ 57 := by omega
    simp [hexdig, h, digitValue, hr, Nat.add_sub_cancel_left]
  · cases upper with
    | false =>
      have h1 : ¬ (48 ≤ 87 + d ∧ 87 + d ≤ 57) := by omega
      have h2 : 97 ≤ 87 + d ∧ 87 + d ≤ 102 := by omega
      simp [hexdig, h, digitValue, h1, h2, Nat.add_sub_cancel_left]
    | true =>
      have h1 : ¬ (48 ≤ 55 + d ∧ 55 + d ≤ 57) := by omega
      have h2 : ¬ (97 ≤ 55 + d ∧ 55 + d ≤ 102) := by omega
      have h3 : 65 ≤ 55 + d ∧ 55 + d ≤ 70 := by omega
      simp [hexdig, h, digitValue, h1, h2, h3, Nat.add_sub_cancel_left]

/-- Reading a concatenation carries the accumulated positional value forward. -/
theorem readDigits_append (b n : Nat) (xs ys : Bytes) :
    readDigits b n (xs ++ ys) = (readDigits b n xs).bind (fun m => readDigits b m ys) := by
  induction xs generalizing n with
  | nil => rfl
  | cons c xs ih =>
    cases h : digitValue c with
    | none => simp [readDigits, h]
    | some d =>
      by_cases hd : d < b <;> simp [readDigits, h, hd, ih]

/-- Writing exactly k positional digits always produces exactly k bytes. -/
theorem lowDigits_length (b : Nat) (upper : Bool) (k m : Nat) :
    (lowDigits b upper k m).length = k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp [lowDigits, ih]

/-- Fixed-length formatting preserves the complete value whenever k digits fit.
The statement includes arbitrary leading accumulator digits. -/
theorem read_lowDigits (b : Nat) (upper : Bool) (hb : 0 < b) (hbase : b ≤ 16)
    (k m n : Nat) (hm : m < b ^ k) :
    readDigits b n (lowDigits b upper k m) = some (n * b ^ k + m) := by
  induction k generalizing m n with
  | zero =>
    have hm0 : m = 0 := by simpa using hm
    subst m
    simp [lowDigits, readDigits]
  | succ k ih =>
    have hq : m / b < b ^ k := by
      exact (Nat.div_lt_iff_lt_mul hb).2 (by simpa [Nat.pow_succ] using hm)
    have hr : m % b < b := Nat.mod_lt m hb
    rw [lowDigits, readDigits_append, ih (m / b) n hq]
    simp only [Option.bind_some, readDigits, digitValue_hexdig upper (m % b) (by omega)]
    simp [hr]
    calc
      b * (n * b ^ k + m / b) + m % b =
          n * (b ^ k * b) + (b * (m / b) + m % b) := by
            simp [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm, Nat.add_assoc]
      _ = n * b ^ (k + 1) + m := by rw [Nat.div_add_mod, Nat.pow_succ]

/-- The source digit-count loop allocates enough places when its fuel covers m. -/
theorem ndig_covers (b : Nat) (hb : 2 ≤ b) (fuel m : Nat) (hm : m ≤ fuel) :
    m < b ^ ndig b fuel m := by
  induction fuel generalizing m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst m
    simp [ndig]
    omega
  | succ fuel ih =>
    by_cases hsmall : m < b
    · simp [ndig, hsmall]
    · have hpos : 0 < m := by omega
      have hq : m / b ≤ fuel := by
        have hlt := Nat.div_lt_self hpos hb
        omega
      have hr := ih (m / b) hq
      have hr' : m < b ^ ndig b fuel (m / b) * b :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).1 hr
      simpa [ndig, hsmall, Nat.add_comm 1, Nat.pow_succ] using hr'

/-- Digit counts are positive, including for zero. -/
theorem ndig_positive (b fuel m : Nat) : 0 < ndig b fuel m := by
  cases fuel with
  | zero => simp [ndig]
  | succ fuel => simp only [ndig]; split <;> omega

/-- A nonempty numeral generated for any natural magnitude decodes exactly.
This is the numeric part of every plain integer conversion, without a size cap. -/
theorem readUnsigned_digits (b : Nat) (upper : Bool) (hb : 2 ≤ b) (hbase : b ≤ 16)
    (m : Nat) : readUnsigned b (digits b upper m) = some m := by
  have hp : 0 < (digits b upper m).length := by
    simpa [digits, ndigits, lowDigits_length] using ndig_positive b m m
  have he : (digits b upper m).isEmpty = false := by
    cases h : digits b upper m with
    | nil => simp [h] at hp
    | cons a xs => rfl
  unfold readUnsigned
  rw [he]
  simp only [Bool.false_eq_true, ↓reduceIte, digits]
  have hh := read_lowDigits b upper (by omega) hbase (ndigits b m) m 0
    (ndig_covers b hb m m (Nat.le_refl m))
  simpa using hh


/-- A magnitude below b^k needs at most k digits, independently of loop fuel. -/
theorem ndig_le_of_lt_pow (b fuel m k : Nat) (hb : 2 ≤ b)
    (hk : 0 < k) (hm : m < b ^ k) : ndig b fuel m ≤ k := by
  induction fuel generalizing m k with
  | zero => simp only [ndig]; omega
  | succ fuel ih =>
    by_cases hsmall : m < b
    · simp only [ndig, hsmall, ↓reduceIte]; omega
    · cases k with
      | zero => omega
      | succ k =>
        have hk' : 0 < k := by
          by_cases hk0 : k = 0
          · subst k
            simp only [Nat.zero_add, Nat.pow_one] at hm
            omega
          · omega
        have hm' : m / b < b ^ k :=
          (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).2 (by simpa [Nat.pow_succ] using hm)
        have hi := ih (m / b) k hk' hm'
        simp only [ndig, hsmall, ↓reduceIte]
        omega

/-- All ten fixed-width integer carriers fit below 2^128 in magnitude. -/
theorem bitInteger_magnitude_lt (t : IntTy) (v : JInt t) :
    v.val.natAbs < 2 ^ 128 := by
  have hmin : -(2 ^ 128 : Int) < t.min := by cases t <;> decide +kernel
  have hmax : t.max < (2 ^ 128 : Int) := by cases t <;> decide +kernel
  have hlo := v.property.1
  have hhi := v.property.2
  have hbounds : -(2 ^ 128 : Int) < v.val ∧ v.val < (2 ^ 128 : Int) := by omega
  rcases v with ⟨x, hx⟩
  cases x <;> simp_all <;> omega

/-- Every supported radix needs at most 128 places for a fixed-width integer. -/
theorem bitInteger_ndigits_le (t : IntTy) (v : JInt t) (b : Nat) (hb : 2 ≤ b) :
    ndigits b v.val.natAbs ≤ 128 := by
  have hpow := Nat.pow_le_pow_left hb 128
  have hm := bitInteger_magnitude_lt t v
  exact ndig_le_of_lt_pow b v.val.natAbs v.val.natAbs 128 hb (by decide) (by omega)


/-- Generated digit bytes cannot be confused with signs or whitespace. -/
theorem hexdig_ge_48 (upper : Bool) (d : Nat) : 48 ≤ hexdig upper d := by
  cases upper <;> simp [hexdig] <;>
    split <;> omega

/-- A strictly positive supported digit never encodes as the zero digit. -/
theorem hexdig_ne_zero (upper : Bool) (d : Nat) (hd : 0 < d) : hexdig upper d ≠ 48 := by
  cases upper <;> simp [hexdig] <;>
    split <;> omega

/-- Appending a suffix preserves the first byte of a nonempty word. -/
theorem head_append_nonempty (xs ys : Bytes) (hxs : xs ≠ []) :
    (xs ++ ys).head? = xs.head? := by
  cases xs <;> simp_all

/-- Positive magnitudes begin with a nonzero digit when the digit counter's fuel suffices. -/
theorem ndig_head_ne_zero (b : Nat) (upper : Bool) (hb : 2 ≤ b)
    (fuel m : Nat) (hm : m ≤ fuel) (hpos : 0 < m) :
    (lowDigits b upper (ndig b fuel m) m).head? ≠ some 48 := by
  induction fuel generalizing m with
  | zero => omega
  | succ fuel ih =>
    by_cases hsmall : m < b
    · simpa [ndig, hsmall, lowDigits, Nat.mod_eq_of_lt hsmall] using hexdig_ne_zero upper m hpos
    · have hqpos : 0 < m / b := by
        apply Nat.div_pos <;> omega
      have hq : m / b ≤ fuel := by
        have hlt := Nat.div_lt_self hpos hb
        omega
      have hrec := ih (m / b) hq hqpos
      have hne : lowDigits b upper (ndig b fuel (m / b)) (m / b) ≠ [] := by
        intro he
        have hlen := lowDigits_length b upper (ndig b fuel (m / b)) (m / b)
        have hp := ndig_positive b fuel (m / b)
        rw [he] at hlen
        simp at hlen
        omega
      simpa only [ndig, hsmall, ↓reduceIte, Nat.add_comm 1, lowDigits,
        head_append_nonempty _ _ hne] using hrec

/-- Every non-singleton natural numeral begins with a nonzero digit. -/
theorem digits_canonical (b : Nat) (upper : Bool) (hb : 2 ≤ b) (m : Nat)
    (hlen : 1 < (digits b upper m).length) : (digits b upper m).head? ≠ some 48 := by
  by_cases hm : m = 0
  · subst m
    simp [digits, ndigits, ndig, lowDigits] at hlen
  · exact ndig_head_ne_zero b upper hb m m (Nat.le_refl _) (by omega)

/-- Every byte in a generated numeral lies at or above the ASCII zero digit. -/
theorem lowDigits_byte_ge (b : Nat) (upper : Bool) (k m c : Nat)
    (hc : c ∈ lowDigits b upper k m) : 48 ≤ c := by
  induction k generalizing m with
  | zero => simp [lowDigits] at hc
  | succ k ih =>
    simp only [lowDigits, List.mem_append, List.mem_singleton] at hc
    cases hc with
    | inl h => exact ih (m / b) h
    | inr h => subst c; exact hexdig_ge_48 upper (m % b)

/-- Signed decoding agrees with unsigned decoding for words made only of digit bytes. -/
theorem readInteger_of_digit_bytes (b : Nat) (cs : Bytes)
    (hc : ∀ c ∈ cs, 48 ≤ c) : readInteger b cs = (readUnsigned b cs).map Int.ofNat := by
  unfold readInteger
  split
  · have h := hc 45 (by simp)
    omega
  · have h := hc 43 (by simp)
    omega
  · rfl

/-- Unsigned digit output also decodes correctly through the signed reader. -/
theorem readInteger_digits (b : Nat) (upper : Bool) (hb : 2 ≤ b) (hbase : b ≤ 16)
    (m : Nat) : readInteger b (digits b upper m) = some (m : Int) := by
  rw [readInteger_of_digit_bytes b (digits b upper m) (fun c hc =>
    lowDigits_byte_ge b upper (ndigits b m) m c hc)]
  rw [readUnsigned_digits b upper hb hbase m]
  rfl

theorem wrapInt64_small (n : Int) (h : -1024 ≤ n ∧ n ≤ 1024) : wrapInt .i64 n = n := by
  apply wrapInt_of_inRange
  simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]
  omega

theorem i64_add_val (a b : I) : (a + b).val = wrapInt .i64 (a.val + b.val) := rfl
theorem ix_value (a : Int) : (ix a).val = wrapInt .i64 a := rfl

theorem result_bind_ok {α β : Type} (x : α) (f : α → Result β) :
    ((Except.ok x : Result α) >>= f) = f x := rfl
theorem result_map_ok {α β : Type} (x : α) (f : α → β) :
    f <$> (Except.ok x : Result α) = Except.ok (f x) := rfl

/-- A plain integer whose digit count fits every modelled bit type is emitted in full. -/
theorem fmtInt_plain_small (c : Nat) (v : IntegerValue) (hn : ndigits (base c) v.value.natAbs ≤ 128) :
    fmtInt {conv := c} v ⟨[], ndigits (base c) v.value.natAbs + 5⟩ =
      .ok ⟨(if v.value < 0 then [45] else []) ++
        digits (base c) (c != cx) v.value.natAbs,
        ndigits (base c) v.value.natAbs + 5⟩ := by
  generalize he : ndigits (base c) v.value.natAbs = n at hn ⊢
  have wn : wrapInt .i64 (n : Int) = n := wrapInt64_small n (by omega)
  have wn1 : wrapInt .i64 ((n : Int) + 1) = (n : Int) + 1 := wrapInt64_small _ (by omega)
  have wz : wrapInt .i64 0 = 0 := by decide +kernel
  have wo : wrapInt .i64 1 = 1 := by decide +kernel
  have nn : ¬ (n : Int) < 0 := by omega
  have np : ¬ (n : Int) + 1 < 0 := by omega
  have hcap : 1 + n ≤ n + 5 := by omega
  have hsign : put true [45] ⟨[], n + 5⟩ = .ok ⟨[45], n + 5⟩ := by
    simp [put]
  have hnegative :
      put false (lowDigits (base c) (c != cx) n v.value.natAbs) ⟨[45], n + 5⟩ =
      .ok ⟨45 :: lowDigits (base c) (c != cx) n v.value.natAbs, n + 5⟩ := by
    simp [put, lowDigits_length, hcap]
  have hpositive :
      put false (lowDigits (base c) (c != cx) n v.value.natAbs) ⟨[], n + 5⟩ =
      .ok ⟨lowDigits (base c) (c != cx) n v.value.natAbs, n + 5⟩ := by
    simp [put, lowDigits_length]
  by_cases hneg : v.value < 0 <;>
    simp [fmtInt, digits, he, i64_add_val, ix_value,
      wn, wn1, wz, wo, hneg, nn, np, result_bind_ok, hsign, hnegative, hpositive]

end JuliaLean.Proofs.Search.printf
