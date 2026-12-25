import JuliaLean.stdlib.Dates.src.parse
import JuliaLean.Registry.Types
import JuliaLean.Proofs.Search.dates.Helpers
import JuliaLean.Proofs.Search.dates.Parsing
import JuliaLean.Proofs.Search.dates.Constructors
import JuliaLean.Reasonable

/-!
Formatting contracts: io.jl:390-445 documents lowercase y truncation, uppercase
Y preservation, fixed adjacent fields, and locale month names; io.jl:561 sets
the default Date format; io.jl:836-844 implements Date's printed string.
Round-trip failures for lowercase y are documented information loss.
-/
namespace JuliaLean.Proofs.Search.dates.Formatting
open JuliaLean JuliaLean.Dates
open JuliaLean.Reasonable

/-- A format is tested by sending its output back to the same parser. -/
def roundTrip (d : I) (ts : List Token) (loc : Locale := english) : Jl I := do
  let s ← formatDate d ts loc
  parseDate s ts loc

def IsoRoundTrip : Prop := ∀ d : I, roundTrip d isoFormat = .ok d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem IsoRoundTrip_refuted : ¬ IsoRoundTrip := by
  intro h
  have hy : yearmonthday (i (-730)) = ⟨i (-1),i 1,i 1⟩ := by decide
  have hf : formatDate (i (-730)) isoFormat = .ok (bytes "0001-01-01") := by
    unfold formatDate
    rw [hy]
    decide
  have h1 : parseYear [48,48,48,49,45,48,49,45,48,49] 4 false =
      some (i 1,[45,48,49,45,48,49]) := by decide
  have h2 : parseNumber [48,49,45,48,49] 2 false = some (i 1,[45,48,49]) := by decide
  have h3 : parseNumber [48,49] 2 false = some (i 1,[]) := by decide
  have hparts : parseParts english isoFormat [48,48,48,49,45,48,49,45,48,49]
      ⟨i 1,i 1,i 1⟩ = some ⟨i 1,i 1,i 1⟩ := by
    simp [isoFormat, parseParts, h1, h2, h3]
  have hdate : date ⟨i 1,i 1,i 1⟩ = .ok (i 1) := by decide
  have hp : parseDate (bytes "0001-01-01") isoFormat = .ok (i 1) := by
    change parseDate [48,48,48,49,45,48,49,45,48,49] isoFormat = .ok (i 1)
    simp [parseDate, hparts, hdate]
  have hc : roundTrip (i (-730)) isoFormat = .ok (i 1) := by simp [roundTrip, hf, hp]
  have hn : (i 1 : I) ≠ i (-730) := by decide
  have he := h (i (-730))
  rw [hc] at he
  exact hn (Except.ok.inj he)

def FixedRoundTrip : Prop := ∀ d : I, roundTrip d fixedFormat = .ok d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem FixedRoundTrip_refuted : ¬ FixedRoundTrip := by
  intro h
  have hc : roundTrip (i 3652060) fixedFormat = .ok (i (-365)) := by decide
  have hn : (i (-365) : I) ≠ i 3652060 := by decide
  have he := h (i 3652060)
  rw [hc] at he
  exact hn (Except.ok.inj he)

/-- Tokenizations of YYYY-Udd and YYYY-uuudd. These are search formats,
assembled from the supplied constructors, not replacement Julia models. -/
def adjacentNamedFormat : List Token :=
  [.year 4 false true, .delim [45], .monthName true 1 true, .day 2 false]
def fixedAbbreviatedFormat : List Token :=
  [.year 4 false true, .delim [45], .monthName false 3 true, .day 2 false]

def AdjacentNamedRoundTrip : Prop := ∀ d : I, roundTrip d adjacentNamedFormat = .ok d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem AdjacentNamedRoundTrip_refuted : ¬ AdjacentNamedRoundTrip := by
  intro h
  have hc : roundTrip (i 738886) adjacentNamedFormat = .error (.argumentError "parse") := by decide
  have he := h (i 738886)
  rw [hc] at he
  cases he

/-- The printer's fixed-field flag only instructs parsing. -/
def changeFixed (fixed : Bool) : Token → Token
  | .year n _ cap => .year n fixed cap
  | .month n _ => .month n fixed
  | .day n _ => .day n fixed
  | .monthName full n _ => .monthName full n fixed
  | .delim text => .delim text

def FixedMetadataDoesNotChangeFormatting : Prop :=
  ∀ (c : Civil) (loc : Locale) (ts : List Token) (fixed : Bool),
    formatParts c loc (ts.map (changeFixed fixed)) = formatParts c loc ts

theorem FixedMetadataDoesNotChangeFormatting_proven :
    FixedMetadataDoesNotChangeFormatting := by
  intro c loc ts fixed
  have tokenEq : ∀ t, formatToken c loc (changeFixed fixed t) = formatToken c loc t := by
    intro t
    cases t <;> rfl
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, formatParts, tokenEq, ih]

def ConcatenatedFormatting : Prop :=
  ∀ (c : Civil) (loc : Locale) (xs ys : List Token),
    formatParts c loc (xs ++ ys) =
      (do let x ← formatParts c loc xs
          let y ← formatParts c loc ys
          pure (x ++ y))

theorem ConcatenatedFormatting_proven : ConcatenatedFormatting := by
  intro c loc xs ys
  induction xs with
  | nil => cases h : formatParts c loc ys <;> simp [formatParts, h]
  | cons t ts ih =>
    simp only [List.cons_append, formatParts, ih]
    cases h₁ : formatToken c loc t <;>
      cases h₂ : formatParts c loc ts <;>
      cases h₃ : formatParts c loc ys <;>
      simp [List.append_assoc]

/- Two-digit padding agrees between the Date string printer and the numeric
formatter throughout the complete month/day field domain. -/
set_option maxRecDepth 100000 in
theorem lpadTwo_matches_decimal (n : I) (hlo : 1 ≤ n.val) (hhi : n.val ≤ 31) :
    lpadNumber n 2 = decimal n 2 := by
  have casesN : n.val = 1 ∨ n.val = 2 ∨ n.val = 3 ∨ n.val = 4 ∨ n.val = 5 ∨ n.val = 6 ∨ n.val = 7 ∨ n.val = 8 ∨ n.val = 9 ∨ n.val = 10 ∨ n.val = 11 ∨ n.val = 12 ∨ n.val = 13 ∨ n.val = 14 ∨ n.val = 15 ∨ n.val = 16 ∨ n.val = 17 ∨ n.val = 18 ∨ n.val = 19 ∨ n.val = 20 ∨ n.val = 21 ∨ n.val = 22 ∨ n.val = 23 ∨ n.val = 24 ∨ n.val = 25 ∨ n.val = 26 ∨ n.val = 27 ∨ n.val = 28 ∨ n.val = 29 ∨ n.val = 30 ∨ n.val = 31 := by omega
  rcases casesN with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    rw [← JuliaLean.Proofs.Search.dates.int64_lit_self n, h]
    decide

def StringMatchesUppercaseFormat : Prop :=
  ∀ (d : I), 1 ≤ (yearmonthday d).m.val → (yearmonthday d).m.val ≤ 12 →
    1 ≤ (yearmonthday d).d.val → (yearmonthday d).d.val ≤ 31 →
    stringDate d = formatDate d minimumFormat

theorem StringMatchesUppercaseFormat_proven : StringMatchesUppercaseFormat := by
  intro d hmlo hmhi hdlo hdhi
  have hm := lpadTwo_matches_decimal (yearmonthday d).m hmlo (by omega)
  have hd := lpadTwo_matches_decimal (yearmonthday d).d hdlo hdhi
  simp only [stringDate, formatDate, minimumFormat, formatParts, formatToken, hm, hd]
  cases hy : yearText (yearmonthday d).y 4 true <;>
    cases hmo : decimal (yearmonthday d).m 2 <;>
    cases hda : decimal (yearmonthday d).d 2 <;>
    simp [List.append_assoc]

/-- The advertised Date support interval is used, with no restriction to a
finite test set. The round-trip also requires successful construction. -/
def SupportedMinimumRoundTrip : Prop :=
  ∀ (c : Civil) (d : I),
    -252522163911150 ≤ c.y.val → c.y.val ≤ 252522163911149 →
    date c = .ok d → roundTrip d minimumFormat = .ok d

def SupportedNamedRoundTrip : Prop :=
  ∀ (c : Civil) (d : I),
    -252522163911150 ≤ c.y.val → c.y.val ≤ 252522163911149 →
    date c = .ok d → roundTrip d namedFormat = .ok d

def SupportedFixedAbbreviatedRoundTrip : Prop :=
  ∀ (c : Civil) (d : I),
    -252522163911150 ≤ c.y.val → c.y.val ≤ 252522163911149 →
    date c = .ok d → roundTrip d fixedAbbreviatedFormat = .ok d

def SupportedStringRoundTrip : Prop :=
  ∀ (c : Civil) (d : I),
    -252522163911150 ≤ c.y.val → c.y.val ≤ 252522163911149 →
    date c = .ok d →
      (do let s ← stringDate d; parseDate s minimumFormat) = .ok d

/-- Lowercase y is injective only while it contains every year digit and no
negative sign; the full ordinary ISO year interval is quantified here. -/
def FourDigitIsoRoundTrip : Prop :=
  ∀ (c : Civil) (d : I), 0 ≤ c.y.val → c.y.val ≤ 9999 →
    date c = .ok d → roundTrip d isoFormat = .ok d

def FourDigitFixedRoundTrip : Prop :=
  ∀ (c : Civil) (d : I), 0 ≤ c.y.val → c.y.val ≤ 9999 →
    date c = .ok d → roundTrip d fixedFormat = .ok d

private def reasonableCivil (c : Civil) : Prop :=
  ReasonableJInt c.y ∧ ReasonableJInt c.m ∧ ReasonableJInt c.d

def SupportedMinimumRoundTripReasonable : Prop :=
  ∀ (c : Civil) (d : I), reasonableCivil c →
    -252522163911150 ≤ c.y.val → c.y.val ≤ 252522163911149 →
    date c = .ok d → roundTrip d minimumFormat = .ok d

theorem SupportedMinimumRoundTripReasonable_weaken :
    SupportedMinimumRoundTrip → SupportedMinimumRoundTripReasonable := by
  intro h c d _ hlo hhi hd
  apply h c d hlo hhi hd

def SupportedNamedRoundTripReasonable : Prop :=
  ∀ (c : Civil) (d : I), reasonableCivil c →
    -252522163911150 ≤ c.y.val → c.y.val ≤ 252522163911149 →
    date c = .ok d → roundTrip d namedFormat = .ok d

theorem SupportedNamedRoundTripReasonable_weaken :
    SupportedNamedRoundTrip → SupportedNamedRoundTripReasonable := by
  intro h c d _ hlo hhi hd
  apply h c d hlo hhi hd

def SupportedFixedAbbreviatedRoundTripReasonable : Prop :=
  ∀ (c : Civil) (d : I), reasonableCivil c →
    -252522163911150 ≤ c.y.val → c.y.val ≤ 252522163911149 →
    date c = .ok d → roundTrip d fixedAbbreviatedFormat = .ok d

theorem SupportedFixedAbbreviatedRoundTripReasonable_weaken :
    SupportedFixedAbbreviatedRoundTrip →
      SupportedFixedAbbreviatedRoundTripReasonable := by
  intro h c d _ hlo hhi hd
  apply h c d hlo hhi hd

def SupportedStringRoundTripReasonable : Prop :=
  ∀ (c : Civil) (d : I), reasonableCivil c →
    -252522163911150 ≤ c.y.val → c.y.val ≤ 252522163911149 →
    date c = .ok d →
      (do let s ← stringDate d; parseDate s minimumFormat) = .ok d

theorem SupportedStringRoundTripReasonable_weaken :
    SupportedStringRoundTrip → SupportedStringRoundTripReasonable := by
  intro h c d _ hlo hhi hd
  apply h c d hlo hhi hd

def FourDigitIsoRoundTripReasonable : Prop :=
  ∀ (c : Civil) (d : I), reasonableCivil c →
    0 ≤ c.y.val → c.y.val ≤ 9999 →
    date c = .ok d → roundTrip d isoFormat = .ok d

theorem FourDigitIsoRoundTripReasonable_weaken :
    FourDigitIsoRoundTrip → FourDigitIsoRoundTripReasonable := by
  intro h c d _ hlo hhi hd
  apply h c d hlo hhi hd

def FourDigitFixedRoundTripReasonable : Prop :=
  ∀ (c : Civil) (d : I), reasonableCivil c →
    0 ≤ c.y.val → c.y.val ≤ 9999 →
    date c = .ok d → roundTrip d fixedFormat = .ok d

theorem FourDigitFixedRoundTripReasonable_weaken :
    FourDigitFixedRoundTrip → FourDigitFixedRoundTripReasonable := by
  intro h c d _ hlo hhi hd
  apply h c d hlo hhi hd

private theorem appendixNegativeYearParts :
    yearmonthday (i (-730)) = (⟨i (-1), i 1, i 1⟩ : Civil) := by
  decide

private theorem appendixNegativeYearIsoOutput :
    formatDate (i (-730)) isoFormat = .ok (bytes "0001-01-01") := by
  unfold formatDate
  rw [appendixNegativeYearParts]
  decide

private theorem appendixNegativeYearIsoParse :
    parseDate (bytes "0001-01-01") isoFormat = .ok (i 1) := by
  have hyear : parseYear [48,48,48,49,45,48,49,45,48,49] 4 false =
      some (i 1, [45,48,49,45,48,49]) := by decide
  have hmonth : parseNumber [48,49,45,48,49] 2 false =
      some (i 1, [45,48,49]) := by decide
  have hday : parseNumber [48,49] 2 false = some (i 1, []) := by decide
  have hparts : parseParts english isoFormat [48,48,48,49,45,48,49,45,48,49]
      ⟨i 1, i 1, i 1⟩ = some ⟨i 1, i 1, i 1⟩ := by
    simp [isoFormat, parseParts, hyear, hmonth, hday]
  have hdate : date ⟨i 1, i 1, i 1⟩ = .ok (i 1) := by decide
  change parseDate [48,48,48,49,45,48,49,45,48,49] isoFormat = .ok (i 1)
  simp [parseDate, hparts, hdate]

private theorem appendixNegativeYearFixedOutput :
    formatDate (i (-730)) fixedFormat = .ok (bytes "00010101") := by
  unfold formatDate
  rw [appendixNegativeYearParts]
  decide

private theorem appendixNegativeYearFixedParse :
    parseDate (bytes "00010101") fixedFormat = .ok (i 1) := by
  have hyear : parseYear [48,48,48,49,48,49,48,49] 4 true =
      some (i 1, [48,49,48,49]) := by decide
  have hmonth : parseNumber [48,49,48,49] 2 true =
      some (i 1, [48,49]) := by decide
  have hday : parseNumber [48,49] 2 false = some (i 1, []) := by decide
  have hparts : parseParts english fixedFormat [48,48,48,49,48,49,48,49]
      ⟨i 1, i 1, i 1⟩ = some ⟨i 1, i 1, i 1⟩ := by
    simp [fixedFormat, parseParts, hyear, hmonth, hday]
  have hdate : date ⟨i 1, i 1, i 1⟩ = .ok (i 1) := by decide
  change parseDate [48,48,48,49,48,49,48,49] fixedFormat = .ok (i 1)
  simp [parseDate, hparts, hdate]

private theorem appendixAdjacentNameOutput :
    formatDate (i 1) adjacentNamedFormat = .ok (bytes "0001-January01") := by
  have hparts : yearmonthday (i 1) = (⟨i 1, i 1, i 1⟩ : Civil) := by decide
  unfold formatDate
  rw [hparts]
  decide

private theorem appendixAdjacentNameParse :
    parseDate (bytes "0001-January01") adjacentNamedFormat =
      .error (.argumentError "parse") := by
  have hyear : parseYear [48,48,48,49,45,74,97,110,117,97,114,121,48,49]
      4 false = some (i 1, [45,74,97,110,117,97,114,121,48,49]) := by decide
  have hmonth : parseMonthName [74,97,110,117,97,114,121,48,49]
      english true 1 true = none := by decide
  change parseDate [48,48,48,49,45,74,97,110,117,97,114,121,48,49]
      adjacentNamedFormat = .error (.argumentError "parse")
  simp [parseDate, adjacentNamedFormat, parseParts, hyear, hmonth]

/-- The stored day count is the sole arithmetic input. -/
def IsoRoundTripReasonable : Prop := ∀ d : I,
  ReasonableJInt d → roundTrip d isoFormat = .ok d

theorem IsoRoundTripReasonable_weaken : IsoRoundTrip → IsoRoundTripReasonable := by
  intro h d _
  apply h d

theorem IsoRoundTripReasonable_refuted : ¬ IsoRoundTripReasonable := by
  intro h
  have hc : roundTrip (i (-730)) isoFormat = .ok (i 1) := by
    simp [roundTrip, appendixNegativeYearIsoOutput, appendixNegativeYearIsoParse]
  have he := h (i (-730)) (by decide)
  rw [hc] at he
  exact (by decide : (i 1 : I) ≠ i (-730)) (Except.ok.inj he)

/-- Outputs remain unrestricted; only the stored day count is bounded. -/
def FixedRoundTripReasonable : Prop := ∀ d : I,
  ReasonableJInt d → roundTrip d fixedFormat = .ok d

theorem FixedRoundTripReasonable_weaken : FixedRoundTrip → FixedRoundTripReasonable := by
  intro h d _
  apply h d

theorem FixedRoundTripReasonable_refuted : ¬ FixedRoundTripReasonable := by
  intro h
  have hc : roundTrip (i (-730)) fixedFormat = .ok (i 1) := by
    simp [roundTrip, appendixNegativeYearFixedOutput, appendixNegativeYearFixedParse]
  have he := h (i (-730)) (by decide)
  rw [hc] at he
  exact (by decide : (i 1 : I) ≠ i (-730)) (Except.ok.inj he)

def AdjacentNamedRoundTripReasonable : Prop := ∀ d : I,
  ReasonableJInt d → roundTrip d adjacentNamedFormat = .ok d

theorem AdjacentNamedRoundTripReasonable_weaken :
    AdjacentNamedRoundTrip → AdjacentNamedRoundTripReasonable := by
  intro h d _
  apply h d

theorem AdjacentNamedRoundTripReasonable_refuted :
    ¬ AdjacentNamedRoundTripReasonable := by
  intro h
  have hc : roundTrip (i 1) adjacentNamedFormat = .error (.argumentError "parse") := by
    simp [roundTrip, appendixAdjacentNameOutput, appendixAdjacentNameParse]
  have he := h (i 1) (by decide)
  rw [hc] at he
  cases he

/-! Supported-domain round trips. The calendar inverse comes from
`DateSupportedRoundTrip_proven`; each printed field is a nonempty decimal digit
list whose fold is the field value, which the Parsing scanner lemmas invert. -/

private theorem digits_glue (x : I) (width : Nat) (hw : width = 2 ∨ width = 4)
    (hx : x.val.natAbs ≤ 252522163911150) :
    ∃ ds : Bytes, ds ≠ [] ∧ decimal x width = .ok ((if x.val < 0 then [45] else []) ++ ds) ∧
      (∀ b ∈ ds, isDigit b = true) ∧ ds.foldl Parsing.decimalStep 0 = (x.val.natAbs : Int) ∧
      (x.val.natAbs < 10 ^ width → ds.length = width) := by
  obtain ⟨ds, hne, hdec, hdig, hfold, hlen⟩ :=
    decimalDigits_inverse x width (by omega) (by omega) hx
  refine ⟨ds, hne, hdec, hdig, ?_, hlen⟩
  rw [← hfold]
  congr 1
  funext acc b
  simp only [Parsing.decimalStep] <;> omega

private theorem unsigned_digits (x : I) (width : Nat) (hw : width = 2 ∨ width = 4)
    (h0 : 0 ≤ x.val) (hle : x.val ≤ 9999) (hsmall : x.val.natAbs < 10 ^ width) :
    ∃ ds : Bytes, ds ≠ [] ∧ decimal x width = .ok ds ∧ (∀ b ∈ ds, isDigit b = true) ∧
      ds.foldl Parsing.decimalStep 0 = x.val ∧ ds.length = width := by
  obtain ⟨ds, hne, hdec, hdig, hfold, hlen⟩ := digits_glue x width hw
    (by rcases Int.natAbs_eq x.val with h | h <;> omega)
  have hneg : ¬ x.val < 0 := by omega
  rw [if_neg hneg, List.nil_append] at hdec
  exact ⟨ds, hne, hdec, hdig, hfold.trans (Int.natAbs_of_nonneg h0), hlen hsmall⟩

private theorem ne_nil_append_left {a : Bytes} (b : Bytes) (h : a ≠ []) : a ++ b ≠ [] := by
  cases a with
  | nil => exact absurd rfl h
  | cons x xs => exact List.cons_ne_nil _ _

private theorem ne_nil_append_right (a : Bytes) {b : Bytes} (h : b ≠ []) : a ++ b ≠ [] := by
  cases a with
  | nil => exact h
  | cons x xs => exact List.cons_ne_nil _ _

private theorem take_drop_prefix (p s : Bytes) :
    (p ++ s).take p.length = p ∧ (p ++ s).drop p.length = s := by
  induction p with
  | nil => simp
  | cons b bs ih => simp [ih.1, ih.2]

private theorem stop45 (rest : Bytes) :
    [45] ++ rest = [] ∨ ∃ b bs, [45] ++ rest = b :: bs ∧ isDigit b = false :=
  Or.inr ⟨45, rest, rfl, by decide⟩

private theorem letterStop45 (rest : Bytes) :
    [45] ++ rest = [] ∨ ∃ b bs, [45] ++ rest = b :: bs ∧
      ((65 ≤ b ∧ b ≤ 90) || (97 ≤ b ∧ b ≤ 122)) = false :=
  Or.inr ⟨45, rest, rfl, by decide⟩

/-- The calendar inverse and the field ranges of every supported Date. -/
private theorem supported_fields (c : Civil) (d : I)
    (hlo : -252522163911150 ≤ c.y.val) (hhi : c.y.val ≤ 252522163911149)
    (hd : date c = .ok d) :
    yearmonthday d = c ∧ 1 ≤ c.m.val ∧ c.m.val ≤ 12 ∧ 1 ≤ c.d.val ∧ c.d.val ≤ 31 := by
  have hc := (DateAcceptsExactlyValid_proven c).mp ⟨d, hd⟩
  have hb := specMonthDays_bounds c.y.val c.m.val
  have hdm := hc.2.2.2
  exact ⟨DateSupportedRoundTrip_proven c d hlo hhi hd, hc.1, hc.2.1, hc.2.2.1, by omega⟩

private theorem fmt_cons {c : Civil} {loc : Locale} {t : Token} {ts : List Token}
    {x y : Bytes} (hx : formatToken c loc t = .ok x) (hy : formatParts c loc ts = .ok y) :
    formatParts c loc (t :: ts) = .ok (x ++ y) := by
  first
  | simp only [formatParts, hx, hy, jl_bind_ok, jl_pure]
  | (rw [formatParts, hx, hy]; rfl)
  | simp [formatParts, hx, hy]

private theorem fmt_nil {c : Civil} {loc : Locale} : formatParts c loc [] = .ok [] := rfl

private theorem fmt_delim {c : Civil} {loc : Locale} {text : Bytes} :
    formatToken c loc (.delim text) = .ok text := rfl

private theorem fmt_month {c : Civil} {loc : Locale} {n : Nat} {fixed : Bool} {x : Bytes}
    (h : decimal c.m n = .ok x) : formatToken c loc (.month n fixed) = .ok x := h

private theorem fmt_day {c : Civil} {loc : Locale} {n : Nat} {fixed : Bool} {x : Bytes}
    (h : decimal c.d n = .ok x) : formatToken c loc (.day n fixed) = .ok x := h

private theorem parts_year {loc : Locale} {n : Nat} {fixed cap : Bool} {ts : List Token}
    {s rest : Bytes} {c : Civil} {v : I} (hs : s ≠ [])
    (h : parseYear s n fixed = some (v, rest)) :
    parseParts loc (.year n fixed cap :: ts) s c = parseParts loc ts rest { c with y := v } := by
  cases s with
  | nil => exact absurd rfl hs
  | cons b bs =>
    first
    | simp [parseParts, h]
    | (simp only [parseParts, h]; rfl)

private theorem parts_month {loc : Locale} {n : Nat} {fixed : Bool} {ts : List Token}
    {s rest : Bytes} {c : Civil} {v : I} (hs : s ≠ [])
    (h : parseNumber s n fixed = some (v, rest)) :
    parseParts loc (.month n fixed :: ts) s c = parseParts loc ts rest { c with m := v } := by
  cases s with
  | nil => exact absurd rfl hs
  | cons b bs =>
    first
    | simp [parseParts, h]
    | (simp only [parseParts, h]; rfl)

private theorem parts_day {loc : Locale} {n : Nat} {fixed : Bool} {ts : List Token}
    {s rest : Bytes} {c : Civil} {v : I} (hs : s ≠ [])
    (h : parseNumber s n fixed = some (v, rest)) :
    parseParts loc (.day n fixed :: ts) s c = parseParts loc ts rest { c with d := v } := by
  cases s with
  | nil => exact absurd rfl hs
  | cons b bs =>
    first
    | simp [parseParts, h]
    | (simp only [parseParts, h]; rfl)

private theorem parts_monthName {loc : Locale} {full : Bool} {width : Nat} {fixed : Bool}
    {ts : List Token} {s rest : Bytes} {c : Civil} {v : I} (hs : s ≠ [])
    (h : parseMonthName s loc full width fixed = some (v, rest)) :
    parseParts loc (.monthName full width fixed :: ts) s c =
      parseParts loc ts rest { c with m := v } := by
  cases s with
  | nil => exact absurd rfl hs
  | cons b bs =>
    first
    | simp [parseParts, h]
    | (simp only [parseParts, h]; rfl)

private theorem parts_delim {loc : Locale} {ts : List Token} {rest : Bytes} {c : Civil} :
    parseParts loc (.delim [45] :: ts) ([45] ++ rest) c = parseParts loc ts rest c := by
  first
  | rfl
  | simp [parseParts]

private theorem parts_done {loc : Locale} {c : Civil} : parseParts loc [] [] c = some c := by
  first
  | rfl
  | simp [parseParts]

private theorem roundTrip_of (d : I) (ts : List Token) (B : Bytes) (c : Civil)
    (hne : B ≠ [])
    (hf : formatDate d ts = .ok B)
    (hp : parseParts english ts B ⟨i 1, i 1, i 1⟩ = some c)
    (hd : date c = .ok d) : roundTrip d ts = .ok d := by
  have hpd : parseDate B ts = .ok d := by
    cases B with
    | nil => exact (hne rfl).elim
    | cons b bs => simpa [parseDate, hp] using hd
  unfold roundTrip
  rw [hf]
  exact hpd

/-- Uppercase Y prints the sign and every magnitude digit. -/
private theorem upper_year (c : Civil) (loc : Locale) (fixed : Bool)
    (hlo : -252522163911150 ≤ c.y.val) (hhi : c.y.val ≤ 252522163911149) :
    ∃ Y : Bytes, Y ≠ [] ∧ formatToken c loc (.year 4 fixed true) = .ok Y ∧
      ∀ suffix : Bytes, (suffix = [] ∨ ∃ b bs, suffix = b :: bs ∧ isDigit b = false) →
        parseYear (Y ++ suffix) 4 false = some (c.y, suffix) := by
  obtain ⟨ys, hne, hdec, hdig, hfold, -⟩ := digits_glue c.y 4 (Or.inr rfl)
    (by rcases Int.natAbs_eq c.y.val with h | h <;> omega)
  refine ⟨(if c.y.val < 0 then [45] else []) ++ ys, ne_nil_append_right _ hne, ?_, ?_⟩
  · show yearText c.y 4 true = _
    first
    | simp [yearText, hdec]
    | (unfold yearText; rw [hdec]; rfl)
  · intro suffix hstop
    apply Eq.trans _ (Parsing.parseYear_signed_digits c.y ys suffix 4
      (by rcases Int.natAbs_eq c.y.val with h | h <;> omega) hdig hne hfold hstop)
    rw [List.append_assoc]

/-- Lowercase y prints exactly four unsigned digits on years 0 through 9999. -/
private theorem lower_year (c : Civil) (loc : Locale) (fixed : Bool)
    (h0 : 0 ≤ c.y.val) (h9 : c.y.val ≤ 9999) :
    ∃ Y : Bytes, Y ≠ [] ∧ formatToken c loc (.year 4 fixed false) = .ok Y ∧
      (∀ suffix : Bytes, (suffix = [] ∨ ∃ b bs, suffix = b :: bs ∧ isDigit b = false) →
        parseYear (Y ++ suffix) 4 false = some (c.y, suffix)) ∧
      (∀ suffix : Bytes, parseYear (Y ++ suffix) 4 true = some (c.y, suffix)) := by
  have hp : (10 : Nat) ^ 4 = 10000 := by decide
  obtain ⟨ys, hne, hdec, hdig, hval, hlen⟩ := unsigned_digits c.y 4 (Or.inr rfl) h0 h9
    (by rcases Int.natAbs_eq c.y.val with h | h <;> omega)
  refine ⟨ys, hne, ?_, ?_, ?_⟩
  · show yearText c.y 4 false = _
    first
    | simp [yearText, hdec, hlen]
    | (unfold yearText; rw [hdec]; simp [hlen])
  · intro suffix hstop
    exact Parsing.parseYear_unsigned_digits ys suffix 4 false c.y hdig hne
      (Parsing.parseNumber_digits ys suffix 4 c.y hdig hne hval hstop)
  · intro suffix
    have h := Parsing.parseNumber_digits_fixed ys suffix c.y hdig hval hne
    rw [hlen] at h
    exact Parsing.parseYear_unsigned_digits ys suffix 4 true c.y hdig hne h

/-- Two-digit month and day fields in both variable and fixed parse modes. -/
private theorem field_tok (x : I) (h1 : 1 ≤ x.val) (h2 : x.val ≤ 31) :
    ∃ X : Bytes, X ≠ [] ∧ decimal x 2 = .ok X ∧
      (∀ suffix : Bytes, (suffix = [] ∨ ∃ b bs, suffix = b :: bs ∧ isDigit b = false) →
        parseNumber (X ++ suffix) 2 false = some (x, suffix)) ∧
      (∀ suffix : Bytes, parseNumber (X ++ suffix) 2 true = some (x, suffix)) := by
  have hp : (10 : Nat) ^ 2 = 100 := by decide
  obtain ⟨ds, hne, hdec, hdig, hval, hlen⟩ := unsigned_digits x 2 (Or.inl rfl)
    (by omega) (by omega) (by rcases Int.natAbs_eq x.val with h | h <;> omega)
  refine ⟨ds, hne, hdec,
    fun suffix hstop => Parsing.parseNumber_digits ds suffix 2 x hdig hne hval hstop, ?_⟩
  intro suffix
  have h := Parsing.parseNumber_digits_fixed ds suffix x hdig hval hne
  rwa [hlen] at h

set_option maxRecDepth 100000 in
private theorem english_name_facts (k : Nat) (hk : k < 12) (full : Bool) :
    (if full then english.months else english.abbr)[k]! ≠ [] ∧
      (∀ b ∈ (if full then english.months else english.abbr)[k]!,
        ((65 ≤ b ∧ b ≤ 90) || (97 ≤ b ∧ b ≤ 122)) = true) ∧
      monthNameValue english full ((if full then english.months else english.abbr)[k]!) =
        some (i (k+1)) ∧
      (full = false → ((if full then english.months else english.abbr)[k]!).length = 3) := by
  have casesK : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
  rcases casesK with h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst k <;> cases full <;> simp only [← List.all_eq_true] <;> decide

private theorem letters_takeWhile (name rest : Bytes)
    (hname : ∀ b ∈ name, ((65 ≤ b ∧ b ≤ 90) || (97 ≤ b ∧ b ≤ 122)) = true)
    (hrest : rest = [] ∨ ∃ b bs, rest = b :: bs ∧
      ((65 ≤ b ∧ b ≤ 90) || (97 ≤ b ∧ b ≤ 122)) = false) :
    (name ++ rest).takeWhile (fun c => (65 ≤ c ∧ c ≤ 90) || (97 ≤ c ∧ c ≤ 122)) = name := by
  induction name with
  | nil =>
    rcases hrest with rfl | ⟨b, bs, rfl, hb⟩
    · rfl
    · rw [List.nil_append, List.takeWhile_cons]
      simp only [hb, Bool.false_eq_true, ite_false]
  | cons a as ih =>
    have ha := hname a (by simp)
    have ht := ih (fun b hb => hname b (by simp [hb]))
    rw [List.cons_append, List.takeWhile_cons]
    simp only [ha, ite_true, ht]

/-- English month names print and parse back, whether delimited or fixed-width. -/
private theorem name_tok (c : Civil) (h1 : 1 ≤ c.m.val) (h2 : c.m.val ≤ 12)
    (full : Bool) (width : Nat) (fixed : Bool)
    (hfix : fixed = true → full = false ∧ width = 3) :
    ∃ N : Bytes, N ≠ [] ∧ formatToken c english (.monthName full width fixed) = .ok N ∧
      ∀ rest : Bytes, (fixed = false → rest = [] ∨ ∃ b bs, rest = b :: bs ∧
          ((65 ≤ b ∧ b ≤ 90) || (97 ≤ b ∧ b ≤ 122)) = false) →
        parseMonthName (N ++ rest) english full width fixed = some (c.m, rest) := by
  have hk : (c.m.val - 1).toNat < 12 := by omega
  obtain ⟨hne, hletters, hval, h3⟩ := english_name_facts _ hk full
  have hm : i (((c.m.val - 1).toNat : Int) + 1) = c.m := by
    apply Subtype.ext
    have hv : (i (((c.m.val - 1).toNat : Int) + 1)).val = ((c.m.val - 1).toNat : Int) + 1 :=
      int64_lit_val _ (by omega)
    rw [hv]
    omega
  have hval' : monthNameValue english full
      ((if full then english.months else english.abbr)[(c.m.val - 1).toNat]!) = some c.m := by
    rw [hval]
    exact congrArg some hm
  have hfl : fixed = true →
      ((if full then english.months else english.abbr)[(c.m.val - 1).toNat]!).length = width := by
    intro h
    obtain ⟨hf, hw⟩ := hfix h
    subst hf
    subst hw
    exact h3 rfl
  have hlen : (if full then english.months else english.abbr).length = 12 := by
    cases full <;> first | rfl | decide
  have hcond : ¬ (c.m.val < 1 ∨
      c.m.val > ((if full then english.months else english.abbr).length : Int)) := by
    rw [hlen]
    omega
  refine ⟨_, hne, ?_, ?_⟩
  · simp only [formatToken]
    first
    | rw [if_neg hcond]
    | simp only [hcond, ↓reduceIte]
  · intro rest hrest
    generalize (if full then english.months else english.abbr)[(c.m.val - 1).toNat]! = N
      at hne hletters hval' hfl ⊢
    have heffective : (fixed && width != 0) = fixed := by
      cases fixed with
      | false => rfl
      | true => simp [(hfix rfl).2]
    have hpart : (if fixed then (N ++ rest).take width else N ++ rest).takeWhile
        (fun c => (65 ≤ c ∧ c ≤ 90) || (97 ≤ c ∧ c ≤ 122)) = N := by
      cases fixed with
      | false => exact letters_takeWhile N rest hletters (hrest rfl)
      | true =>
        have ht : (N ++ rest).take width = N := by
          rw [← hfl rfl]
          exact (take_drop_prefix N rest).1
        have hw := letters_takeWhile N [] hletters (Or.inl rfl)
        rw [List.append_nil] at hw
        show List.takeWhile _ ((N ++ rest).take width) = N
        rw [ht]
        exact hw
    have hdrop : (N ++ rest).drop N.length = rest := (take_drop_prefix N rest).2
    simp only [parseMonthName, heffective, hpart, hne, hval', hdrop, ↓reduceIte] <;> rfl

set_option maxHeartbeats 1000000 in
theorem SupportedMinimumRoundTrip_proven : SupportedMinimumRoundTrip := by
  intro c d hlo hhi hd
  obtain ⟨hcal, hm1, hm2, hd1, hd2⟩ := supported_fields c d hlo hhi hd
  obtain ⟨Y, hYne, hYf, hYp⟩ := upper_year c english false hlo hhi
  obtain ⟨M, hMne, hMf, hMp, -⟩ := field_tok c.m hm1 (by omega)
  obtain ⟨D, hDne, hDf, hDp, -⟩ := field_tok c.d hd1 hd2
  refine roundTrip_of d minimumFormat (Y ++ ([45] ++ (M ++ ([45] ++ (D ++ []))))) c
    (ne_nil_append_left _ hYne) ?_ ?_ hd
  · unfold formatDate minimumFormat
    rw [hcal]
    exact fmt_cons hYf (fmt_cons fmt_delim (fmt_cons (fmt_month hMf)
      (fmt_cons fmt_delim (fmt_cons (fmt_day hDf) fmt_nil))))
  · unfold minimumFormat
    rw [parts_year (ne_nil_append_left _ hYne) (hYp _ (stop45 _)), parts_delim,
      parts_month (ne_nil_append_left _ hMne) (hMp _ (stop45 _)), parts_delim,
      parts_day (ne_nil_append_left _ hDne) (hDp [] (Or.inl rfl))]
    exact parts_done

set_option maxHeartbeats 1000000 in
theorem SupportedNamedRoundTrip_proven : SupportedNamedRoundTrip := by
  intro c d hlo hhi hd
  obtain ⟨hcal, hm1, hm2, hd1, hd2⟩ := supported_fields c d hlo hhi hd
  obtain ⟨Y, hYne, hYf, hYp⟩ := upper_year c english false hlo hhi
  obtain ⟨N, hNne, hNf, hNp⟩ := name_tok c hm1 hm2 true 1 false
    (fun h => absurd h (by decide))
  obtain ⟨D, hDne, hDf, hDp, -⟩ := field_tok c.d hd1 hd2
  refine roundTrip_of d namedFormat (Y ++ ([45] ++ (N ++ ([45] ++ (D ++ []))))) c
    (ne_nil_append_left _ hYne) ?_ ?_ hd
  · unfold formatDate namedFormat
    rw [hcal]
    exact fmt_cons hYf (fmt_cons fmt_delim (fmt_cons hNf
      (fmt_cons fmt_delim (fmt_cons (fmt_day hDf) fmt_nil))))
  · unfold namedFormat
    rw [parts_year (ne_nil_append_left _ hYne) (hYp _ (stop45 _)), parts_delim,
      parts_monthName (ne_nil_append_left _ hNne) (hNp _ (fun _ => letterStop45 _)),
      parts_delim,
      parts_day (ne_nil_append_left _ hDne) (hDp [] (Or.inl rfl))]
    exact parts_done

set_option maxHeartbeats 1000000 in
theorem SupportedFixedAbbreviatedRoundTrip_proven : SupportedFixedAbbreviatedRoundTrip := by
  intro c d hlo hhi hd
  obtain ⟨hcal, hm1, hm2, hd1, hd2⟩ := supported_fields c d hlo hhi hd
  obtain ⟨Y, hYne, hYf, hYp⟩ := upper_year c english false hlo hhi
  obtain ⟨N, hNne, hNf, hNp⟩ := name_tok c hm1 hm2 false 3 true (fun _ => ⟨rfl, rfl⟩)
  obtain ⟨D, hDne, hDf, hDp, -⟩ := field_tok c.d hd1 hd2
  refine roundTrip_of d fixedAbbreviatedFormat (Y ++ ([45] ++ (N ++ (D ++ [])))) c
    (ne_nil_append_left _ hYne) ?_ ?_ hd
  · unfold formatDate fixedAbbreviatedFormat
    rw [hcal]
    exact fmt_cons hYf (fmt_cons fmt_delim (fmt_cons hNf (fmt_cons (fmt_day hDf) fmt_nil)))
  · unfold fixedAbbreviatedFormat
    rw [parts_year (ne_nil_append_left _ hYne) (hYp _ (stop45 _)), parts_delim,
      parts_monthName (ne_nil_append_left _ hNne) (hNp (D ++ []) (fun h => absurd h (by decide))),
      parts_day (ne_nil_append_left _ hDne) (hDp [] (Or.inl rfl))]
    exact parts_done

theorem SupportedStringRoundTrip_proven : SupportedStringRoundTrip := by
  intro c d hlo hhi hd
  obtain ⟨hcal, hm1, hm2, hd1, hd2⟩ := supported_fields c d hlo hhi hd
  have hs := StringMatchesUppercaseFormat_proven d
    (by rw [hcal]; exact hm1) (by rw [hcal]; exact hm2)
    (by rw [hcal]; exact hd1) (by rw [hcal]; exact hd2)
  rw [hs]
  exact SupportedMinimumRoundTrip_proven c d hlo hhi hd

set_option maxHeartbeats 1000000 in
theorem FourDigitIsoRoundTrip_proven : FourDigitIsoRoundTrip := by
  intro c d h0 h9 hd
  obtain ⟨hcal, hm1, hm2, hd1, hd2⟩ := supported_fields c d (by omega) (by omega) hd
  obtain ⟨Y, hYne, hYf, hYp, -⟩ := lower_year c english false h0 h9
  obtain ⟨M, hMne, hMf, hMp, -⟩ := field_tok c.m hm1 (by omega)
  obtain ⟨D, hDne, hDf, hDp, -⟩ := field_tok c.d hd1 hd2
  refine roundTrip_of d isoFormat (Y ++ ([45] ++ (M ++ ([45] ++ (D ++ []))))) c
    (ne_nil_append_left _ hYne) ?_ ?_ hd
  · unfold formatDate isoFormat
    rw [hcal]
    exact fmt_cons hYf (fmt_cons fmt_delim (fmt_cons (fmt_month hMf)
      (fmt_cons fmt_delim (fmt_cons (fmt_day hDf) fmt_nil))))
  · unfold isoFormat
    rw [parts_year (ne_nil_append_left _ hYne) (hYp _ (stop45 _)), parts_delim,
      parts_month (ne_nil_append_left _ hMne) (hMp _ (stop45 _)), parts_delim,
      parts_day (ne_nil_append_left _ hDne) (hDp [] (Or.inl rfl))]
    exact parts_done

set_option maxHeartbeats 1000000 in
theorem FourDigitFixedRoundTrip_proven : FourDigitFixedRoundTrip := by
  intro c d h0 h9 hd
  obtain ⟨hcal, hm1, hm2, hd1, hd2⟩ := supported_fields c d (by omega) (by omega) hd
  obtain ⟨Y, hYne, hYf, -, hYp⟩ := lower_year c english true h0 h9
  obtain ⟨M, hMne, hMf, -, hMp⟩ := field_tok c.m hm1 (by omega)
  obtain ⟨D, hDne, hDf, hDp, -⟩ := field_tok c.d hd1 hd2
  refine roundTrip_of d fixedFormat (Y ++ (M ++ (D ++ []))) c
    (ne_nil_append_left _ hYne) ?_ ?_ hd
  · unfold formatDate fixedFormat
    rw [hcal]
    exact fmt_cons hYf (fmt_cons (fmt_month hMf) (fmt_cons (fmt_day hDf) fmt_nil))
  · unfold fixedFormat
    rw [parts_year (ne_nil_append_left _ hYne) (hYp (M ++ (D ++ []))),
      parts_month (ne_nil_append_left _ hMne) (hMp (D ++ [])),
      parts_day (ne_nil_append_left _ hDne) (hDp [] (Or.inl rfl))]
    exact parts_done

theorem SupportedMinimumRoundTripReasonable_proven : SupportedMinimumRoundTripReasonable :=
  SupportedMinimumRoundTripReasonable_weaken SupportedMinimumRoundTrip_proven

theorem SupportedNamedRoundTripReasonable_proven : SupportedNamedRoundTripReasonable :=
  SupportedNamedRoundTripReasonable_weaken SupportedNamedRoundTrip_proven

theorem SupportedFixedAbbreviatedRoundTripReasonable_proven :
    SupportedFixedAbbreviatedRoundTripReasonable :=
  SupportedFixedAbbreviatedRoundTripReasonable_weaken SupportedFixedAbbreviatedRoundTrip_proven

theorem SupportedStringRoundTripReasonable_proven : SupportedStringRoundTripReasonable :=
  SupportedStringRoundTripReasonable_weaken SupportedStringRoundTrip_proven

theorem FourDigitIsoRoundTripReasonable_proven : FourDigitIsoRoundTripReasonable :=
  FourDigitIsoRoundTripReasonable_weaken FourDigitIsoRoundTrip_proven

theorem FourDigitFixedRoundTripReasonable_proven : FourDigitFixedRoundTripReasonable :=
  FourDigitFixedRoundTripReasonable_weaken FourDigitFixedRoundTrip_proven

def entries : List JuliaLean.Registry.Entry := [
  { id := "dates-format-iso-roundtrip", juliaFile := "stdlib/Dates/src/io.jl",
    juliaFns := ["Dates.format(::Date)", "parse(Date, str, df)"],
    statement := "Formatting and parsing with yyyy-mm-dd returns every Date.",
    source := "Round-trip invariant; lowercase y truncation is explicitly allowed at io.jl:399-400,801-806.",
    status := .refuted, prop := ``IsoRoundTrip, thm := some ``IsoRoundTrip_refuted,
    rprop := some ``IsoRoundTripReasonable, rweaken := some ``IsoRoundTripReasonable_weaken,
    rstatus := .refuted, rthm := some ``IsoRoundTripReasonable_refuted,
    issue := "bugs/dates-format-year-loss.yaml", notes := "Date(-1,1,1) formats as 0001-01-01 and parses as Date(1,1,1). Documented truncation; not a Julia bug. Runtime matched both Julia versions." },
  { id := "dates-format-fixed-roundtrip", juliaFile := "stdlib/Dates/src/io.jl",
    juliaFns := ["Dates.format", "parse(Date, str, df)"],
    statement := "Formatting and parsing with yyyymmdd returns every Date.",
    source := "Round-trip invariant; lowercase y truncation is explicitly allowed at io.jl:399-400,801-806.",
    status := .refuted, prop := ``FixedRoundTrip, thm := some ``FixedRoundTrip_refuted,
    rprop := some ``FixedRoundTripReasonable, rweaken := some ``FixedRoundTripReasonable_weaken,
    rstatus := .refuted, rthm := some ``FixedRoundTripReasonable_refuted,
    issue := "bugs/dates-format-year-loss.yaml", notes := "Date(10000,1,1) formats as 00000101 and parses as Date(0,1,1). The reasonable-tier witness Date(-1,1,1) also loses its sign. Documented truncation; not a Julia bug. Runtime matched both Julia versions." },
  { id := "dates-format-adjacent-named-roundtrip", juliaFile := "stdlib/Dates/src/io.jl",
    juliaFns := ["Dates.format", "parse(Date, str, df)"],
    statement := "Formatting and parsing with YYYY-Udd returns every Date.",
    source := "Round-trip invariant; adjacent directives acquire fixed parsing widths at io.jl:465-480.",
    status := .refuted, prop := ``AdjacentNamedRoundTrip, thm := some ``AdjacentNamedRoundTrip_refuted,
    rprop := some ``AdjacentNamedRoundTripReasonable, rweaken := some ``AdjacentNamedRoundTripReasonable_weaken,
    rstatus := .refuted, rthm := some ``AdjacentNamedRoundTripReasonable_refuted,
    issue := "bugs/dates-format-adjacent-named-roundtrip.yaml", notes := "Date(2024,1,1) formats as 2024-January01, but the fixed one-letter U slot rejects January. Both runtimes reproduce. Format-width limitation; documentation does not promise inversion of every format. Three-letter fixed uuu works for English abbreviations." },
  { id := "dates-format-fixed-metadata", juliaFile := "stdlib/Dates/src/io.jl",
    juliaFns := ["Dates.format"], statement := "Changing fixed parse-width flags preserves formatted output for every Civil value, locale and token list.",
    source := "io.jl:92-98,390-445 fixed-width flags concern parsing.", status := .proven,
    prop := ``FixedMetadataDoesNotChangeFormatting, thm := some ``FixedMetadataDoesNotChangeFormatting_proven },
  { id := "dates-format-concatenation", juliaFile := "stdlib/Dates/src/io.jl",
    juliaFns := ["Dates.format"], statement := "Formatting concatenated directives concatenates their successful output and propagates the first error.",
    source := "invariant: sequential directive formatting, io.jl:759-772", status := .proven,
    prop := ``ConcatenatedFormatting, thm := some ``ConcatenatedFormatting_proven },
  { id := "dates-format-string-uppercase-consistency", juliaFile := "stdlib/Dates/src/io.jl",
    juliaFns := ["string(::Date)", "Dates.format"], statement := "Whenever the Date accessors yield valid month/day ranges, string(Date) equals formatting with YYYY-mm-dd for every year value.",
    source := "io.jl:193-195,215-229,836-844: consistency of the two complete-field printers", status := .proven,
    prop := ``StringMatchesUppercaseFormat, thm := some ``StringMatchesUppercaseFormat_proven },
  { id := "dates-format-supported-minimum-roundtrip", juliaFile := "stdlib/Dates/src/io.jl",
    juliaFns := ["Dates.format", "parse(Date, str, df)"], statement := "YYYY-mm-dd round-trips successfully constructed Dates over the advertised Date year interval.",
    source := "io.jl:399-400,801-806 uppercase Y preserves digits; Date extrema types.jl:738-739",
    status := .proven, prop := ``SupportedMinimumRoundTrip, thm := some ``SupportedMinimumRoundTrip_proven,
    rprop := some ``SupportedMinimumRoundTripReasonable, rweaken := some ``SupportedMinimumRoundTripReasonable_weaken,
    rstatus := .proven, rthm := some ``SupportedMinimumRoundTripReasonable_proven },
  { id := "dates-format-supported-named-roundtrip", juliaFile := "stdlib/Dates/src/io.jl",
    juliaFns := ["Dates.format", "parse(Date, str, df)"], statement := "YYYY-U-dd with the English locale round-trips all successfully constructed Dates in the advertised Date year interval.",
    source := "io.jl:399-403 and locale month-name parsing invariant",
    status := .proven, prop := ``SupportedNamedRoundTrip, thm := some ``SupportedNamedRoundTrip_proven,
    rprop := some ``SupportedNamedRoundTripReasonable, rweaken := some ``SupportedNamedRoundTripReasonable_weaken,
    rstatus := .proven, rthm := some ``SupportedNamedRoundTripReasonable_proven },
  { id := "dates-format-supported-fixed-abbreviation-roundtrip", juliaFile := "stdlib/Dates/src/io.jl",
    juliaFns := ["Dates.format", "parse(Date, str, df)"], statement := "YYYY-uuudd with the English locale round-trips all successfully constructed Dates in the advertised Date year interval.",
    source := "io.jl:402,414,787 and fixed three-letter month-name parsing invariant",
    status := .proven, prop := ``SupportedFixedAbbreviatedRoundTrip, thm := some ``SupportedFixedAbbreviatedRoundTrip_proven,
    rprop := some ``SupportedFixedAbbreviatedRoundTripReasonable, rweaken := some ``SupportedFixedAbbreviatedRoundTripReasonable_weaken,
    rstatus := .proven, rthm := some ``SupportedFixedAbbreviatedRoundTripReasonable_proven },
  { id := "dates-format-supported-string-roundtrip", juliaFile := "stdlib/Dates/src/io.jl",
    juliaFns := ["string(::Date)", "parse(Date, str, df)"], statement := "The Date string parses with YYYY-mm-dd to the same supported Date.",
    source := "io.jl:836-844 and parse/string consistency invariant",
    status := .proven, prop := ``SupportedStringRoundTrip, thm := some ``SupportedStringRoundTrip_proven,
    rprop := some ``SupportedStringRoundTripReasonable, rweaken := some ``SupportedStringRoundTripReasonable_weaken,
    rstatus := .proven, rthm := some ``SupportedStringRoundTripReasonable_proven },
  { id := "dates-format-four-digit-iso-roundtrip", juliaFile := "stdlib/Dates/src/io.jl",
    juliaFns := ["Dates.format", "parse(Date, str, df)"], statement := "yyyy-mm-dd round-trips every valid Date with year from 0 through 9999.",
    source := "Round-trip invariant with precisely the documented lowercase-year information-loss restriction.",
    status := .proven, prop := ``FourDigitIsoRoundTrip, thm := some ``FourDigitIsoRoundTrip_proven,
    rprop := some ``FourDigitIsoRoundTripReasonable, rweaken := some ``FourDigitIsoRoundTripReasonable_weaken,
    rstatus := .proven, rthm := some ``FourDigitIsoRoundTripReasonable_proven },
  { id := "dates-format-four-digit-fixed-roundtrip", juliaFile := "stdlib/Dates/src/io.jl",
    juliaFns := ["Dates.format", "parse(Date, str, df)"], statement := "yyyymmdd round-trips every valid Date with year from 0 through 9999.",
    source := "io.jl:414 fixed adjacent fields and lowercase-year restriction.",
    status := .proven, prop := ``FourDigitFixedRoundTrip, thm := some ``FourDigitFixedRoundTrip_proven,
    rprop := some ``FourDigitFixedRoundTripReasonable, rweaken := some ``FourDigitFixedRoundTripReasonable_weaken,
    rstatus := .proven, rthm := some ``FourDigitFixedRoundTripReasonable_proven }
]
end JuliaLean.Proofs.Search.dates.Formatting
