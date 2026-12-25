import JuliaLean.stdlib.Dates.src.parse
import JuliaLean.Registry.Types
import JuliaLean.Proofs.Search.dates.Helpers
import JuliaLean.Reasonable

/-!
Parser contracts: parse.jl:195-216 digit scanning, io.jl:114-129 signed years,
and parse.jl:324-331 public empty-input rejection.
-/
namespace JuliaLean.Proofs.Search.dates.Parsing
open JuliaLean JuliaLean.Dates

def EmptyInputRejected : Prop :=
  ∀ (tokens : List Token) (loc : Locale), ∃ e, parseDate [] tokens loc = .error e

theorem EmptyInputRejected_proven : EmptyInputRejected := by
  intro tokens loc
  exact ⟨.argumentError "Cannot parse an empty string as a Date or Time", rfl⟩

/-- In Julia's scanners, a maximum width of zero means unlimited input,
while at least one digit/letter is still required. -/
def ZeroWidthMeansUnbounded : Prop :=
  ∀ (s : Bytes) (loc : Locale) (full : Bool),
    parseNumber s 0 true = parseNumber s 1 false ∧
    parseYear s 0 true = parseYear s 1 false ∧
    parseMonthName s loc full 0 true = parseMonthName s loc full 1 false

theorem ZeroWidthMeansUnbounded_proven : ZeroWidthMeansUnbounded := by
  intro s loc full
  exact ⟨rfl, by simp [parseYear, parseNumber], rfl⟩

def NonfixedNumericWidthIndependent : Prop :=
  ∀ (s : Bytes) (m n : Nat), parseNumber s m false = parseNumber s n false

theorem NonfixedNumericWidthIndependent_proven : NonfixedNumericWidthIndependent := by
  intro s m n
  simp [parseNumber]

def NonfixedYearWidthIndependent : Prop :=
  ∀ (s : Bytes) (m n : Nat), parseYear s m false = parseYear s n false

theorem NonfixedYearWidthIndependent_proven : NonfixedYearWidthIndependent := by
  intro s m n
  have hh : ∀ ss, parseNumber ss m false = parseNumber ss n false := by
    intro ss
    exact NonfixedNumericWidthIndependent_proven ss m n
  simp only [parseYear, hh]

def ScanLengthConservation : Prop :=
  ∀ (s : Bytes) (acc : I) (count : Nat) (value : I) (consumed : Nat) (rest : Bytes),
    scanDigits s acc count = some (value, consumed, rest) →
    consumed + rest.length = count + s.length

theorem ScanLengthConservation_proven : ScanLengthConservation := by
  intro s
  induction s with
  | nil =>
    intro acc count value consumed rest h
    simp only [scanDigits, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  | cons c cs ih =>
    intro acc count value consumed rest h
    simp only [scanDigits] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
    · split at h
      · cases h
      · have hh := ih _ _ _ _ _ h
        simp only [List.length_cons]
        omega

theorem digitBounds (c : Nat) (hc : isDigit c = true) :
    0 ≤ (c : Int)-48 ∧ (c : Int)-48 ≤ 9 := by
  simp only [isDigit, decide_eq_true_eq] at hc
  omega

theorem digitQuotientBound (c : Nat) (hc : isDigit c = true) :
    (9223372036854775807 - ((c : Int)-48)).tdiv 10 * 10 + ((c : Int)-48) ≤
      9223372036854775807 := by
  have hc' : 48 ≤ c ∧ c ≤ 57 := by simpa [isDigit] using hc
  have casesC : c = 48 ∨ c = 49 ∨ c = 50 ∨ c = 51 ∨ c = 52 ∨
      c = 53 ∨ c = 54 ∨ c = 55 ∨ c = 56 ∨ c = 57 := by omega
  rcases casesC with h | h | h | h | h | h | h | h | h | h <;> subst c <;> decide

theorem accumulate_nonnegative (acc : I) (c : Nat) (ha : 0 ≤ acc.val)
    (hc : isDigit c = true)
    (hg : ¬ acc.val > (9223372036854775807 - ((c : Int)-48)).tdiv 10) :
    0 ≤ (acc * i 10 + i ((c : Int)-48)).val := by
  have hd := digitBounds c hc
  have hq := digitQuotientBound c hc
  have hs : 0 ≤ acc.val * 10 + ((c : Int)-48) ∧
      acc.val * 10 + ((c : Int)-48) ≤ 9223372036854775807 := by omega
  have hm : (acc * i 10).val = acc.val * 10 := by
    apply JuliaLean.Proofs.Search.dates.int64_mul_val
    change -9223372036854775808 ≤ acc.val * 10 ∧ acc.val * 10 ≤ 9223372036854775807
    omega
  have hv : (i ((c : Int)-48)).val = (c : Int)-48 :=
    JuliaLean.Proofs.Search.dates.int64_lit_val _ (by omega)
  rw [JuliaLean.Proofs.Search.dates.int64_add_val, hm, hv]
  · exact hs.1
  · rw [hm, hv]
    omega

theorem scanDigits_nonnegative (s : Bytes) (acc : I) (count : Nat)
    (ha : 0 ≤ acc.val) (value : I) (consumed : Nat) (rest : Bytes)
    (h : scanDigits s acc count = some (value,consumed,rest)) : 0 ≤ value.val := by
  induction s generalizing acc count with
  | nil =>
    simp only [scanDigits, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, _⟩ := h
    exact ha
  | cons c cs ih =>
    by_cases hd : isDigit c = true
    · by_cases hg : acc.val > (9223372036854775807 - ((c : Int)-48)).tdiv 10
      · simp [scanDigits, hd, hg] at h
      · have ht : scanDigits cs (acc*i 10+i ((c : Int)-48)) (count+1) =
            some (value,consumed,rest) := by simpa [scanDigits, hd, hg] using h
        exact ih _ _ (accumulate_nonnegative acc c ha hd hg) ht
    · have hn : isDigit c = false := Bool.eq_false_iff.mpr hd
      simp only [scanDigits, hn, Bool.not_false, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h
      exact ha

def NumericParseNonnegative : Prop :=
  ∀ (s : Bytes) (width : Nat) (fixed : Bool) (value : I) (rest : Bytes),
    parseNumber s width fixed = some (value,rest) → 0 ≤ value.val

theorem NumericParseNonnegative_proven : NumericParseNonnegative := by
  intro s width fixed value rest h
  unfold parseNumber at h
  generalize (fixed && width != 0) = fixed at h
  cases hs : scanDigits (if fixed then s.take width else s) (i 0) 0 with
  | none => simp [hs] at h
  | some result =>
    rcases result with ⟨v,n,r⟩
    by_cases hc : n < (if fixed then width else 1)
    · simp [hs, hc] at h
    · have he : v = value := by simpa [hs, hc] using congrArg (Option.map Prod.fst) h
      subst value
      exact scanDigits_nonnegative _ _ _ (by decide) _ _ _ hs

/-- Signed year formatting should preserve the integer before constructing a
Date. The minimum signed integer exceeds the positive scan magnitude bound. -/
def SignedYearRoundTrip : Prop :=
  ∀ (y : I) (s : Bytes), yearText y 1 true = .ok s →
    parseYear s 1 false = some (y, [])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem SignedYearRoundTrip_refuted : ¬ SignedYearRoundTrip := by
  intro h
  let s := bytes "-9223372036854775808"
  have hs : yearText (i (-9223372036854775808)) 1 true = .ok s := by decide
  have hp : parseYear s 1 false = none := by decide
  have he := h (i (-9223372036854775808)) s hs
  rw [hp] at he
  cases he

/-- Furthest supporting lemma for complete-consumption parsing. -/
theorem finished_directives_reject_nonempty (loc : Locale) (s : Bytes) (c : Civil)
    (h : s ≠ []) : parseParts loc [] s c = none := by
  simp [parseParts, h]

/-- Every input with trailing nonnumeric garbage is rejected by the complete
numeric Date format; this quantifies arbitrary prefixes, including malformed
ones, rather than only strings produced by the formatter. -/
def DateIsoRejectsTrailingGarbage : Prop :=
  ∀ (s : Bytes), ∃ e, parseDate (s ++ [120]) isoFormat = .error e

/-- Capitalization selects formatting policy, while the documented year
parser treats y and Y identically, including signed and fixed-width input. -/
def changeYearCase (capital : Bool) : Token → Token
  | .year width fixed _ => .year width fixed capital
  | token => token

theorem parseParts_year_case (loc : Locale) (tokens : List Token)
    (s : Bytes) (c : Civil) (capital : Bool) :
    parseParts loc (tokens.map (changeYearCase capital)) s c =
      parseParts loc tokens s c := by
  induction tokens generalizing s c with
  | nil => rfl
  | cons token tokens ih =>
    cases s with
    | nil => rfl
    | cons b bs =>
      cases token <;> simp [changeYearCase, parseParts, ih]

def YearCaseIndependent : Prop :=
  ∀ (s : Bytes) (tokens : List Token) (loc : Locale) (capital : Bool),
    parseDate s (tokens.map (changeYearCase capital)) loc = parseDate s tokens loc

theorem YearCaseIndependent_proven : YearCaseIndependent := by
  intro s tokens loc capital
  unfold parseDate
  rw [parseParts_year_case]

def EnglishMonthCaseInsensitive : Prop :=
  ∀ (s t : Bytes) (full : Bool), lowerAscii s = lowerAscii t →
    monthNameValue english full s = monthNameValue english full t

theorem EnglishMonthCaseInsensitive_proven : EnglishMonthCaseInsensitive := by
  intro s t full h
  have pred (x : Bytes) :
      (fun n : Bytes => n = x || lowerAscii n = lowerAscii x) =
        (fun n : Bytes => decide (lowerAscii n = lowerAscii x)) := by
    funext n
    by_cases hn : n = x
    · subst n
      simp
    · simp [hn]
  unfold monthNameValue
  rw [pred s, pred t, h]

set_option maxRecDepth 100000 in
theorem englishMonthNameExact (k : Nat) (hk : k < 12) (full fixed : Bool) :
    let name := (if full then english.months else english.abbr)[k]!
    parseMonthName name english full name.length fixed = some (i (k+1), []) := by
  have casesK : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
  rcases casesK with h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst k <;> cases full <;> cases fixed <;> decide

def EnglishMonthNamesParse : Prop :=
  ∀ (k : Nat), k < 12 → ∀ (full fixed : Bool) (width : Nat),
    let name := (if full then english.months else english.abbr)[k]!
    (fixed = true → name.length ≤ width) →
    parseMonthName name english full width fixed = some (i (k+1), [])

theorem parseMonthName_fixed_fits (s : Bytes) (loc : Locale) (full : Bool)
    (width : Nat) (h : s.length ≤ width) :
    parseMonthName s loc full width true = parseMonthName s loc full width false := by
  by_cases hw : width = 0 <;> simp [parseMonthName, hw, List.take_of_length_le h]

theorem EnglishMonthNamesParse_proven : EnglishMonthNamesParse := by
  intro k hk full fixed width
  dsimp only
  intro h
  cases fixed with
  | false => simpa [parseMonthName] using englishMonthNameExact k hk full false
  | true =>
    rw [parseMonthName_fixed_fits _ _ _ _ (h rfl)]
    simpa [parseMonthName] using englishMonthNameExact k hk full false

/- Complete-input and unbounded decimal-value correctness proofs. -/

theorem scanDigits_preserves_nondigit (bad : Nat) (hb : isDigit bad = false)
    (s : Bytes) (acc : I) (count : Nat) (value : I) (consumed : Nat) (rest : Bytes)
    (hm : bad ∈ s) (hp : scanDigits s acc count = some (value,consumed,rest)) :
    bad ∈ rest := by
  induction s generalizing acc count with
  | nil => cases hm
  | cons c cs ih =>
    by_cases hd : isDigit c = true
    · have hne : bad ≠ c := by
        intro he
        subst c
        simp [hb] at hd
      have hmc : bad ∈ cs := by simpa [List.mem_cons, hne] using hm
      by_cases hg : acc.val > (9223372036854775807 - ((c : Int)-48)).tdiv 10
      · simp [scanDigits, hd, hg] at hp
      · have ht : scanDigits cs (acc*i 10+i ((c : Int)-48)) (count+1) =
            some (value,consumed,rest) := by simpa [scanDigits, hd, hg] using hp
        exact ih _ _ hmc ht
    · have hn : isDigit c = false := Bool.eq_false_iff.mpr hd
      have he : (acc,count,c::cs) = (value,consumed,rest) := by
        simpa [scanDigits, hn] using hp
      have hr : c::cs = rest := congrArg (fun r => r.2.2) he
      rw [← hr]
      exact hm

theorem parseNumber_preserves_nondigit (bad : Nat) (hb : isDigit bad = false)
    (s : Bytes) (width : Nat) (fixed : Bool) (value : I) (rest : Bytes)
    (hm : bad ∈ s) (hp : parseNumber s width fixed = some (value,rest)) :
    bad ∈ rest := by
  unfold parseNumber at hp
  generalize (fixed && width != 0) = fixed at hp
  cases hs : scanDigits (if fixed then s.take width else s) (i 0) 0 with
  | none => simp [hs] at hp
  | some result =>
    rcases result with ⟨v,n,r⟩
    by_cases hc : n < (if fixed then width else 1)
    · simp [hs, hc] at hp
    · have he : (v,if fixed then r ++ s.drop width else r) = (value,rest) := by
        simpa [hs, hc] using hp
      have hr : (if fixed then r ++ s.drop width else r) = rest := congrArg Prod.snd he
      rw [← hr]
      cases fixed with
      | false => exact scanDigits_preserves_nondigit bad hb s _ _ _ _ _ hm hs
      | true =>
        have hm' : bad ∈ s.take width ++ s.drop width := by simpa using hm
        rcases List.mem_append.mp hm' with ht | hd
        · apply List.mem_append.mpr
          exact Or.inl (scanDigits_preserves_nondigit bad hb _ _ _ _ _ _ ht hs)
        · exact List.mem_append.mpr (Or.inr hd)

theorem parseYear_preserves_nondigit (bad : Nat) (hb : isDigit bad = false)
    (hplus : bad ≠ 43) (hminus : bad ≠ 45)
    (s : Bytes) (width : Nat) (fixed : Bool) (value : I) (rest : Bytes)
    (hm : bad ∈ s) (hp : parseYear s width fixed = some (value,rest)) :
    bad ∈ rest := by
  have numberCase (input : Bytes) (negative : Bool) (hm' : bad ∈ input)
      (hp' : (do
        let (n,r) ← parseNumber input width fixed
        pure (if negative then -n else n,r)) = some (value,rest)) : bad ∈ rest := by
    cases hs : parseNumber input width fixed with
    | none => simp [hs] at hp'
    | some result =>
      rcases result with ⟨v,r⟩
      have he : (if negative then -v else v,r) = (value,rest) := by simpa [hs] using hp'
      have hr : r = rest := congrArg Prod.snd he
      rw [← hr]
      exact parseNumber_preserves_nondigit bad hb _ _ _ _ _ hm' hs
  unfold parseYear at hp
  split at hp
  rename_i signValue negative input heq
  refine numberCase input negative ?_ hp
  have ht : _ = input := congrArg Prod.snd heq
  rw [← ht]
  split <;> simp_all

/-- A character absent from a matched literal chunk remains in the suffix. -/
theorem drop_matched_literal_preserves (bad : Nat) (s text : Bytes)
    (hm : bad ∈ s) (hn : bad ∉ text) (he : s.take text.length = text) :
    bad ∈ s.drop text.length := by
  have hm' : bad ∈ s.take text.length ++ s.drop text.length := by simpa using hm
  rcases List.mem_append.mp hm' with ht | hd
  · rw [he] at ht
    exact False.elim (hn ht)
  · exact hd

def NumericTokenAvoids (bad : Nat) : Token → Prop
  | .year _ _ _ => bad ≠ 43 ∧ bad ≠ 45
  | .month _ _ => True
  | .day _ _ => True
  | .monthName _ _ _ => False
  | .delim text => bad ∉ text

theorem numeric_parts_reject_nondigit (bad : Nat) (hb : isDigit bad = false)
    (loc : Locale) (tokens : List Token)
    (ht : ∀ t ∈ tokens, NumericTokenAvoids bad t)
    (s : Bytes) (c : Civil) (hm : bad ∈ s) : parseParts loc tokens s c = none := by
  induction tokens generalizing s c with
  | nil =>
    apply finished_directives_reject_nonempty
    intro he
    subst s
    cases hm
  | cons token tokens ih =>
    have htoken := ht token (by simp)
    have htail : ∀ t ∈ tokens, NumericTokenAvoids bad t := by
      intro t h
      exact ht t (by simp [h])
    cases s with
    | nil => cases hm
    | cons b bs =>
      cases token with
      | year width fixed capital =>
        cases hp : parseYear (b::bs) width fixed with
        | none => simp [parseParts, hp]
        | some result =>
          rcases result with ⟨v,r⟩
          have hr := parseYear_preserves_nondigit bad hb htoken.1 htoken.2
            (b::bs) width fixed v r hm hp
          have he := ih htail r {c with y := v} hr
          simp [parseParts, hp, he]
      | month width fixed =>
        cases hp : parseNumber (b::bs) width fixed with
        | none => simp [parseParts, hp]
        | some result =>
          rcases result with ⟨v,r⟩
          have hr := parseNumber_preserves_nondigit bad hb (b::bs) width fixed v r hm hp
          have he := ih htail r {c with m := v} hr
          simp [parseParts, hp, he]
      | day width fixed =>
        cases hp : parseNumber (b::bs) width fixed with
        | none => simp [parseParts, hp]
        | some result =>
          rcases result with ⟨v,r⟩
          have hr := parseNumber_preserves_nondigit bad hb (b::bs) width fixed v r hm hp
          have he := ih htail r {c with d := v} hr
          simp [parseParts, hp, he]
      | monthName full width fixed => exact False.elim htoken
      | delim text =>
        by_cases hp : (b::bs).take text.length = text
        · have hr := drop_matched_literal_preserves bad (b::bs) text hm htoken hp
          have he := ih htail ((b::bs).drop text.length) c hr
          simp [parseParts, hp, he]
        · simp [parseParts, hp]

/-- Independent unbounded-integer meaning of a decimal digit sequence. -/
def decimalStep (acc : Int) (digit : Nat) : Int := acc * 10 + ((digit : Int)-48)

theorem accumulate_value (acc : I) (digit : Nat) (ha : 0 ≤ acc.val)
    (hdigit : isDigit digit = true)
    (hg : ¬ acc.val > (9223372036854775807 - ((digit : Int)-48)).tdiv 10) :
    (acc * i 10 + i ((digit : Int)-48)).val = decimalStep acc.val digit := by
  have hd := digitBounds digit hdigit
  have hq := digitQuotientBound digit hdigit
  have hs : 0 ≤ acc.val * 10 + ((digit : Int)-48) ∧
      acc.val * 10 + ((digit : Int)-48) ≤ 9223372036854775807 := by omega
  have hm : (acc * i 10).val = acc.val * 10 := by
    apply JuliaLean.Proofs.Search.dates.int64_mul_val
    change -9223372036854775808 ≤ acc.val * 10 ∧ acc.val * 10 ≤ 9223372036854775807
    omega
  have hv : (i ((digit : Int)-48)).val = (digit : Int)-48 :=
    JuliaLean.Proofs.Search.dates.int64_lit_val _ (by omega)
  rw [JuliaLean.Proofs.Search.dates.int64_add_val, hm, hv]
  · rfl
  · rw [hm, hv]
    omega

private theorem decimalFold_ge (digits : Bytes) (acc : Int)
    (hdigits : ∀ b ∈ digits, isDigit b = true) (ha : 0 ≤ acc) :
    acc ≤ digits.foldl decimalStep acc := by
  induction digits generalizing acc with
  | nil => simp
  | cons b bs ih =>
    have hb := digitBounds b (hdigits b (by simp))
    have hs : acc ≤ decimalStep acc b := by unfold decimalStep; omega
    exact Int.le_trans hs (ih _ (fun d hd => hdigits d (by simp [hd])) (Int.le_trans ha hs))

private theorem digitGuard (acc : Int) (b : Nat) (hd : isDigit b = true)
    (hmax : decimalStep acc b ≤ 9223372036854775807) :
    ¬ acc > (9223372036854775807 - ((b : Int)-48)).tdiv 10 := by
  have hb : 48 ≤ b ∧ b ≤ 57 := by simpa [isDigit] using hd
  have hc : b = 48 ∨ b = 49 ∨ b = 50 ∨ b = 51 ∨ b = 52 ∨
      b = 53 ∨ b = 54 ∨ b = 55 ∨ b = 56 ∨ b = 57 := by omega
  unfold decimalStep at hmax
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | change ¬ acc > 922337203685477580 | change ¬ acc > 922337203685477579
  all_goals omega

private theorem scanDigits_complete (digits suffix : Bytes) (acc : I) (count : Nat)
    (hdigits : ∀ b ∈ digits, isDigit b = true) (ha : 0 ≤ acc.val)
    (hmax : digits.foldl decimalStep acc.val ≤ 9223372036854775807)
    (hstop : suffix = [] ∨ ∃ b bs, suffix = b :: bs ∧ isDigit b = false) :
    scanDigits (digits ++ suffix) acc count =
      some (i (digits.foldl decimalStep acc.val), count + digits.length, suffix) := by
  induction digits generalizing acc count with
  | nil =>
    rcases hstop with rfl | ⟨b, bs, rfl, hb⟩
    · simp [scanDigits, JuliaLean.Proofs.Search.dates.int64_lit_self]
    · simp [scanDigits, hb, JuliaLean.Proofs.Search.dates.int64_lit_self]
  | cons b bs ih =>
    have hd := hdigits b (by simp)
    have hb := digitBounds b hd
    have htail : ∀ d ∈ bs, isDigit d = true := fun d hm => hdigits d (by simp [hm])
    have hp : 0 ≤ decimalStep acc.val b := by unfold decimalStep; omega
    have hfold : bs.foldl decimalStep (decimalStep acc.val b) ≤ 9223372036854775807 :=
      hmax
    have hg := digitGuard acc.val b hd (Int.le_trans (decimalFold_ge bs _ htail hp) hfold)
    have hv := accumulate_value acc b ha hd hg
    have hr := ih (acc * i 10 + i ((b : Int)-48)) (count + 1) htail
      (by rw [hv]; exact hp) (by rw [hv]; exact hfold)
    simpa [scanDigits, hd, hg, hv, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

theorem parseNumber_digits (digits suffix : Bytes) (width : Nat) (v : I)
    (hdigits : ∀ b ∈ digits, isDigit b = true) (hne : digits ≠ [])
    (hv : digits.foldl decimalStep 0 = v.val)
    (hstop : suffix = [] ∨ ∃ b bs, suffix = b :: bs ∧ isDigit b = false) :
    parseNumber (digits ++ suffix) width false = some (v, suffix) := by
  have hzero : (i 0).val = 0 := by decide
  have hs : scanDigits (digits ++ suffix) (i 0) 0 = some (v, digits.length, suffix) := by
    simpa only [hzero, hv, Nat.zero_add, JuliaLean.Proofs.Search.dates.int64_lit_self]
      using scanDigits_complete digits suffix (i 0) 0 hdigits (by decide)
        (by rw [hzero, hv]; exact (JuliaLean.Proofs.Search.dates.int64_bounds v).2) hstop
  simp [parseNumber, hs, hne]

theorem parseNumber_digits_fixed (digits suffix : Bytes) (v : I)
    (hdigits : ∀ b ∈ digits, isDigit b = true) (hv : digits.foldl decimalStep 0 = v.val)
    (hne : digits ≠ []) :
    parseNumber (digits ++ suffix) digits.length true = some (v, suffix) := by
  have hzero : (i 0).val = 0 := by decide
  have hs : scanDigits digits (i 0) 0 = some (v, digits.length, []) := by
    simpa only [List.append_nil, hzero, hv, Nat.zero_add,
      JuliaLean.Proofs.Search.dates.int64_lit_self]
      using scanDigits_complete digits [] (i 0) 0 hdigits (by decide)
        (by rw [hzero, hv]; exact (JuliaLean.Proofs.Search.dates.int64_bounds v).2) (Or.inl rfl)
  have hp : (digits ++ suffix).take digits.length = digits ∧
      (digits ++ suffix).drop digits.length = suffix := by
    clear hs hv hdigits hne
    induction digits with
    | nil => simp
    | cons b bs ih => simp [ih.1, ih.2]
  have hlen : digits.length ≠ 0 := by simpa using hne
  simp [parseNumber, hlen, hp.1, hp.2, hs]

theorem parseYear_unsigned_digits (digits suffix : Bytes) (width : Nat) (fixed : Bool) (v : I)
    (hdigits : ∀ b ∈ digits, isDigit b = true) (hne : digits ≠ [])
    (hnum : parseNumber (digits ++ suffix) width fixed = some (v, suffix)) :
    parseYear (digits ++ suffix) width fixed = some (v, suffix) := by
  cases digits with
  | nil => contradiction
  | cons b bs =>
    have hd := digitBounds b (hdigits b (by simp))
    obtain ⟨k, rfl⟩ : ∃ k, b = k + 46 := ⟨b - 46, by omega⟩
    change parseNumber ((k + 46) :: (bs ++ suffix)) width fixed = some (v, suffix) at hnum
    change parseYear ((k + 46) :: (bs ++ suffix)) width fixed = some (v, suffix)
    simp [parseYear, hnum]

theorem parseYear_signed_digits (y : I) (digits suffix : Bytes) (width : Nat)
    (hy : y.val.natAbs ≤ 9223372036854775807)
    (hdigits : ∀ b ∈ digits, isDigit b = true) (hne : digits ≠ [])
    (hv : digits.foldl decimalStep 0 = (y.val.natAbs : Int))
    (hstop : suffix = [] ∨ ∃ b bs, suffix = b :: bs ∧ isDigit b = false) :
    parseYear ((if y.val < 0 then [45] else []) ++ digits ++ suffix) width false =
      some (y, suffix) := by
  let m : I := i (y.val.natAbs : Int)
  have hm : m.val = (y.val.natAbs : Int) :=
    JuliaLean.Proofs.Search.dates.int64_lit_val _ (by omega)
  have hnum := parseNumber_digits digits suffix width m hdigits hne (hv.trans hm.symm) hstop
  by_cases hn : y.val < 0
  · have he : -m = y := by
      apply Subtype.ext
      change wrapInt .i64 (-m.val) = y.val
      have ha := Int.ofNat_natAbs_of_nonpos (show y.val ≤ 0 by omega)
      rw [hm, show -(y.val.natAbs : Int) = y.val by omega]
      exact wrapInt_of_inRange .i64 y.val y.property
    simp [hn, parseYear, hnum, he]
  · have he : m = y := by
      apply Subtype.ext
      rw [hm]
      exact Int.natAbs_of_nonneg (by omega)
    simpa only [hn, ite_false, List.nil_append, he] using
      parseYear_unsigned_digits digits suffix width false m hdigits hne hnum

theorem scanDigits_prefix_exact (s : Bytes) (acc : I) (count : Nat)
    (ha : 0 ≤ acc.val) (value : I) (consumed : Nat) (rest : Bytes)
    (hp : scanDigits s acc count = some (value,consumed,rest)) :
    ∃ chunk : Bytes, s = chunk ++ rest ∧
      (∀ digit ∈ chunk, isDigit digit = true) ∧
      value.val = chunk.foldl decimalStep acc.val ∧ consumed = count + chunk.length := by
  induction s generalizing acc count with
  | nil =>
    simp only [scanDigits, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl,rfl⟩ := hp
    exact ⟨[], rfl, by simp, rfl, by simp⟩
  | cons digit digits ih =>
    by_cases hdigit : isDigit digit = true
    · by_cases hg : acc.val > (9223372036854775807 - ((digit : Int)-48)).tdiv 10
      · simp [scanDigits, hdigit, hg] at hp
      · have hp' : scanDigits digits (acc*i 10+i ((digit : Int)-48)) (count+1) =
            some (value,consumed,rest) := by simpa [scanDigits, hdigit, hg] using hp
        obtain ⟨chunk, hsplit, hdigits, hvalue, hcount⟩ :=
          ih _ _ (accumulate_nonnegative acc digit ha hdigit hg) hp'
        refine ⟨digit::chunk, ?_, ?_, ?_, ?_⟩
        · simp [hsplit]
        · intro d hd
          rcases List.mem_cons.mp hd with he | ht
          · subst d
            exact hdigit
          · exact hdigits d ht
        · simpa only [List.foldl_cons, accumulate_value acc digit ha hdigit hg] using hvalue
        · simp only [List.length_cons]
          omega
    · have hn : isDigit digit = false := Bool.eq_false_iff.mpr hdigit
      have he : (acc,count,digit::digits) = (value,consumed,rest) := by
        simpa [scanDigits, hn] using hp
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      exact ⟨[], rfl, by simp, rfl, by simp⟩

def NumericFieldExact : Prop :=
  ∀ (s : Bytes) (width : Nat) (fixed : Bool) (value : I) (rest : Bytes),
    parseNumber s width fixed = some (value,rest) →
    ∃ chunk : Bytes, s = chunk ++ rest ∧
      (∀ digit ∈ chunk, isDigit digit = true) ∧
      value.val = chunk.foldl decimalStep 0

theorem NumericFieldExact_proven : NumericFieldExact := by
  intro s width fixed value rest hp
  unfold parseNumber at hp
  generalize (fixed && width != 0) = fixed at hp
  cases hs : scanDigits (if fixed then s.take width else s) (i 0) 0 with
  | none => simp [hs] at hp
  | some result =>
    rcases result with ⟨v,n,r⟩
    by_cases hc : n < (if fixed then width else 1)
    · simp [hs, hc] at hp
    · have he : (v,if fixed then r ++ s.drop width else r) = (value,rest) := by
        simpa [hs, hc] using hp
      have hv : v = value := congrArg Prod.fst he
      have hr : (if fixed then r ++ s.drop width else r) = rest := congrArg Prod.snd he
      subst value
      obtain ⟨chunk, hsplit, hdigits, hvalue, _⟩ :=
        scanDigits_prefix_exact _ _ _ (by decide) _ _ _ hs
      refine ⟨chunk, ?_, hdigits, hvalue⟩
      rw [← hr]
      cases fixed with
      | false => exact hsplit
      | true =>
        have ht : s.take width ++ s.drop width = s := List.take_append_drop width s
        have hsplit' : s.take width = chunk ++ r := by simpa using hsplit
        rw [hsplit'] at ht
        simpa [List.append_assoc] using ht.symm

theorem DateIsoRejectsTrailingGarbage_proven : DateIsoRejectsTrailingGarbage := by
  intro s
  have ht : ∀ t ∈ isoFormat, NumericTokenAvoids 120 t := by
    simp [isoFormat, NumericTokenAvoids]
  have hp := numeric_parts_reject_nondigit 120 (by decide) english isoFormat ht
    (s ++ [120]) ⟨i 1,i 1,i 1⟩ (by simp)
  exact ⟨.argumentError "parse", by simp [parseDate, hp]⟩


open JuliaLean JuliaLean.Dates JuliaLean.Reasonable

private def appendixReasonableBytes (s : Bytes) : Prop :=
  ReasonableInt (s.length : Int) ∧ ∀ b ∈ s, ReasonableInt (b : Int)

private def appendixReasonableToken : Token → Prop
  | .year width _ _ | .month width _ | .day width _ |
      .monthName _ width _ => ReasonableInt (width : Int)
  | .delim text => appendixReasonableBytes text

private def appendixReasonableLocale (loc : Locale) : Prop :=
  ReasonableInt (loc.months.length : Int) ∧
  (∀ name ∈ loc.months, appendixReasonableBytes name) ∧
  ReasonableInt (loc.abbr.length : Int) ∧
  (∀ name ∈ loc.abbr, appendixReasonableBytes name)


/-- The printed bytes are an output; only the supplied year is restricted. -/
def SignedYearRoundTripReasonable : Prop :=
  ∀ (y : I) (s : Bytes), ReasonableJInt y →
    yearText y 1 true = .ok s → parseYear s 1 false = some (y, [])

theorem SignedYearRoundTripReasonable_weaken :
    SignedYearRoundTrip → SignedYearRoundTripReasonable := by
  intro h y s _
  apply h y s

theorem SignedYearRoundTripReasonable_proven : SignedYearRoundTripReasonable := by
  intro y s hy hs
  change y.val.natAbs ≤ 2147483648 at hy
  obtain ⟨digits, hne, hout, hdigits, hfold, _⟩ :=
    JuliaLean.Proofs.Search.dates.decimalDigits_inverse y 1 (by decide) (by decide) (by omega)
  have he : yearText y 1 true =
      .ok ((if y.val < 0 then [45] else []) ++ digits) := by
    simp [yearText, hout]
  rw [he] at hs
  cases hs
  have hval : digits.foldl decimalStep 0 = (y.val.natAbs : Int) := by
    rw [← hfold]
    congr 1
    funext a b
    exact (Int.add_sub_assoc _ _ _).symm
  simpa only [List.append_nil] using
    parseYear_signed_digits y digits [] 1 (by omega) hdigits hne hval (Or.inl rfl)

/-- The public empty-input guarantee applies to every reasonable format and locale. -/
def EmptyInputRejectedReasonable : Prop :=
  ∀ (tokens : List Token) (loc : Locale),
    ReasonableInt (tokens.length : Int) →
    (∀ token ∈ tokens, appendixReasonableToken token) →
    appendixReasonableLocale loc →
    ∃ e, parseDate [] tokens loc = .error e

theorem EmptyInputRejectedReasonable_weaken :
    EmptyInputRejected → EmptyInputRejectedReasonable := by
  intro h tokens loc _ _ _
  apply h tokens loc

/-- Width zero keeps its specified unlimited meaning; no guarantee is weakened. -/
def ZeroWidthMeansUnboundedReasonable : Prop :=
  ∀ (s : Bytes) (loc : Locale) (full : Bool),
    appendixReasonableBytes s → appendixReasonableLocale loc →
    parseNumber s 0 true = parseNumber s 1 false ∧
    parseYear s 0 true = parseYear s 1 false ∧
    parseMonthName s loc full 0 true = parseMonthName s loc full 1 false

theorem ZeroWidthMeansUnboundedReasonable_weaken :
    ZeroWidthMeansUnbounded → ZeroWidthMeansUnboundedReasonable := by
  intro h s loc full _ _
  apply h s loc full

theorem EmptyInputRejectedReasonable_proven : EmptyInputRejectedReasonable :=
  EmptyInputRejectedReasonable_weaken EmptyInputRejected_proven

theorem ZeroWidthMeansUnboundedReasonable_proven : ZeroWidthMeansUnboundedReasonable :=
  ZeroWidthMeansUnboundedReasonable_weaken ZeroWidthMeansUnbounded_proven

def entries : List JuliaLean.Registry.Entry := [
  { id := "dates-parse-empty-input", juliaFile := "stdlib/Dates/src/parse.jl",
    juliaFns := ["parse(Date, str, df)"], statement := "The public Date parser rejects an empty input for every format and locale.",
    source := "parse.jl:324-326 explicit empty-input ArgumentError", status := .proven,
    prop := ``EmptyInputRejected, thm := some ``EmptyInputRejected_proven,
    rprop := some ``EmptyInputRejectedReasonable, rweaken := some ``EmptyInputRejectedReasonable_weaken,
    rstatus := .proven, rthm := some ``EmptyInputRejectedReasonable_proven },
  { id := "dates-parse-zero-width", juliaFile := "stdlib/Dates/src/parse.jl",
    juliaFns := ["Dates.tryparsenext_base10", "Dates.tryparsenext_word", "Dates.tryparsenext(DatePart{Y})"],
    statement := "A zero maximum width means unbounded numeric/year/month-name scanning for every input and locale.",
    source := "parse.jl:192-195,215-217: nonpositive maximum width consumes up to the supplied end position.",
    status := .proven, prop := ``ZeroWidthMeansUnbounded, thm := some ``ZeroWidthMeansUnbounded_proven,
    rprop := some ``ZeroWidthMeansUnboundedReasonable, rweaken := some ``ZeroWidthMeansUnboundedReasonable_weaken,
    rstatus := .proven, rthm := some ``ZeroWidthMeansUnboundedReasonable_proven },
  { id := "dates-parse-nonfixed-width", juliaFile := "stdlib/Dates/src/parse.jl",
    juliaFns := ["Dates.tryparsenext_base10"], statement := "Changing minimum numeric width does not change nonfixed parsing for any input byte list.",
    source := "parse.jl:181-216: a variable-width numeric slot consumes all available digits, minimum one.", status := .proven,
    prop := ``NonfixedNumericWidthIndependent, thm := some ``NonfixedNumericWidthIndependent_proven },
  { id := "dates-parse-nonfixed-year-width", juliaFile := "stdlib/Dates/src/io.jl",
    juliaFns := ["Dates.tryparsenext(DatePart{y})"], statement := "Changing year width does not change nonfixed signed-year parsing for any input byte list.",
    source := "io.jl:114-129 and parse.jl:181-216", status := .proven,
    prop := ``NonfixedYearWidthIndependent, thm := some ``NonfixedYearWidthIndependent_proven },
  { id := "dates-parse-scan-length", juliaFile := "stdlib/Dates/src/parse.jl",
    juliaFns := ["Dates.tryparsenext_base10"], statement := "Successful scanning accounts for every input byte in the consumed-digit count or untouched suffix.",
    source := "invariant: parse.jl:195-216 position/count conservation", status := .proven,
    prop := ``ScanLengthConservation, thm := some ``ScanLengthConservation_proven },
  { id := "dates-parse-numeric-nonnegative", juliaFile := "stdlib/Dates/src/parse.jl",
    juliaFns := ["Dates.tryparsenext_base10"], statement := "Every successful unsigned decimal field parse yields a nonnegative signed Int64 value, for every input, width and fixed flag.",
    source := "parse.jl:195-216 magnitude overflow rejection invariant", status := .proven,
    prop := ``NumericParseNonnegative, thm := some ``NumericParseNonnegative_proven },
  { id := "dates-parse-numeric-field-exact", juliaFile := "stdlib/Dates/src/parse.jl",
    juliaFns := ["Dates.tryparsenext_base10"],
    statement := "Every successful decimal field parse consumes a digit prefix whose unbounded integer value is exactly the returned Int64 value, and leaves the identical input suffix.",
    source := "parse.jl:192-212 exact decimal accumulation with overflow rejection", status := .proven,
    prop := ``NumericFieldExact, thm := some ``NumericFieldExact_proven },
  { id := "dates-parse-signed-year-min", juliaFile := "stdlib/Dates/src/io.jl",
    juliaFns := ["Dates.format(DatePart{Y})", "Dates.tryparsenext(DatePart{Y})"], statement := "Every signed Int64 year printed with uppercase Y parses back as that year.",
    source := "invariant: uppercase Y preserves complete year digits; signed-year parsing io.jl:114-129", status := .refuted,
    prop := ``SignedYearRoundTrip, thm := some ``SignedYearRoundTrip_refuted, issue := "bugs/dates-parse-signed-year-min.yaml",
    rprop := some ``SignedYearRoundTripReasonable, rweaken := some ``SignedYearRoundTripReasonable_weaken,
    rstatus := .proven, rthm := some ``SignedYearRoundTripReasonable_proven,
    notes := "The printed year -9223372036854775808 is rejected because magnitude scanning only accepts values through typemax(Int64). Pinned-equivalent dev reproduces rejection; Julia 1.13.2 does not, because its older scanner wraps the magnitude. The witness uses the same isolated year directive and public parser." },
  { id := "dates-parse-unused-suffix", juliaFile := "stdlib/Dates/src/parse.jl",
    juliaFns := ["parse(Date, str, df)"], statement := "The complete yyyy-mm-dd format rejects every input ending in nonnumeric x, for every preceding byte list.",
    source := "parse.jl:38-109 complete-consumption invariant", status := .proven,
    prop := ``DateIsoRejectsTrailingGarbage, thm := some ``DateIsoRejectsTrailingGarbage_proven,
    notes := "General nondigit preservation through scans, signed years, and literals proves complete numeric-format rejection." },
  { id := "dates-parse-year-case", juliaFile := "stdlib/Dates/src/io.jl",
    juliaFns := ["parse(Date, str, df)"], statement := "Replacing every y directive by Y, or vice versa, preserves parsing for every input, token list and locale.",
    source := "DateFormat docstring io.jl:400: y is the same as Y on parse.", status := .proven,
    prop := ``YearCaseIndependent, thm := some ``YearCaseIndependent_proven },
  { id := "dates-parse-english-month-names", juliaFile := "stdlib/Dates/src/io.jl",
    juliaFns := ["Dates.tryparsenext(DatePart{u})", "Dates.tryparsenext(DatePart{U})"],
    statement := "Every full and abbreviated English month name parses to its correct month number and leaves no suffix, for every nonfixed width and every fixed width at least the name length.",
    source := "DateFormat docstring io.jl:402-403: locale full/abbreviated month matching.", status := .proven,
    prop := ``EnglishMonthNamesParse, thm := some ``EnglishMonthNamesParse_proven },
  { id := "dates-parse-english-case-insensitive", juliaFile := "stdlib/Dates/src/query.jl",
    juliaFns := ["Dates.monthname_to_value", "Dates.monthabbr_to_value"],
    statement := "Every pair of input words equal after ASCII lowercasing has the same English full/abbreviated month lookup result.",
    source := "query.jl:16-27,70-78 case-insensitive locale matching; English names at55-59", status := .proven,
    prop := ``EnglishMonthCaseInsensitive, thm := some ``EnglishMonthCaseInsensitive_proven }
]
end JuliaLean.Proofs.Search.dates.Parsing
