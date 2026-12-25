import JuliaLean.Reasonable
import JuliaLean.Core
import JuliaLean.Registry.Types
import JuliaLean.Proofs.base.toml.parser.Refute
import JuliaLean.Proofs.base.toml.parser.Proven
import JuliaLean.Proofs.Search.parse.RadixBackend

/-!
# TOML parser (`base/toml/parser.jl`)

Model: `base/toml/parser.lean`; result rendering: `base/toml/printer.lean`.
Properties, proofs and refutations: `Proofs/base/toml/parser/`.
-/

namespace JuliaLean.Toml

open JuliaLean.Registry

private def file := "base/toml/parser.jl"

section ParserInputTiers

open JuliaLean.Reasonable

private def tierReasonableStr (s : Str) : Prop :=
  ReasonableInt (s.length : Int) ∧ ∀ b ∈ s, ReasonableInt (b : Int)

private instance (s : Str) : Decidable (tierReasonableStr s) := by
  unfold tierReasonableStr
  infer_instance

private theorem tierTypeErrorWitness :
    thrown (bytes% "a = 1\n[[a.b]]") = some .typeError := by
  decide +kernel

private theorem tierArgumentErrorWitness :
    thrown (bytes% "a = 0o8") = some (.jl (.argumentError "invalid base digit")) := by
  decide +kernel

private theorem tierBaseDateArrayWitness :
    thrown (bytes% "a = [1979-05-27, 1979-05-28]") false =
      some (.errorException "unexpected type") := by
  decide +kernel

private theorem tierInlineTableWitness :
    rejected (bytes% "a = {}\n[[a.b]]") = false := by
  decide +kernel

private theorem tierHexFloatWitness :
    rejected (bytes% "a = 0x.5") = false := by
  decide +kernel

private theorem tierSignedDateWitness :
    rejected (bytes% "a = -200-01-01") = false := by
  decide +kernel

private theorem tierTableOverwriteWitness :
    rejected (bytes% "[a.b.c]\n[a]\nb = 1") = false := by
  decide +kernel

private theorem tierSingleLineWitness :
    rejected (bytes% "a = \"x\\\ny\"") = false := by
  decide +kernel

private theorem tierControlByteWitness :
    rejected (bytes% "a = \"x" ++ [1] ++ bytes% "y\"") = false := by
  decide +kernel

private theorem tierInvalidUtf8Witness :
    rejected (bytes% "a = \"" ++ [0xFF] ++ bytes% "\"") = false := by
  decide +kernel

private theorem tierHexEscapeWitness :
    rootValue (bytes% "a = \"\\x" ++ [69, 57] ++ bytes% "\"") (bytes% "a") ≠
      some (.str (utf8 (16 * (hexByte 69).getD 0 + (hexByte 57).getD 0))) := by
  decide +kernel

private theorem tierMultilineQuotesWitness :
    rootValue (bytes% "a = \"\"\"\"" ++ bytes% "q" ++ bytes% "\"\"\"\"") (bytes% "a") ≠
      some (.str (34 :: bytes% "q" ++ [34])) := by
  decide +kernel

private theorem tierContinuationWitness :
    rootValue (bytes% "a = \"\"\"x \\" ++ List.replicate 2 32 ++ bytes% "\n  y\"\"\"")
      (bytes% "a") ≠ some (.str (bytes% "x y")) := by
  decide +kernel

private theorem tierExponentWitness :
    accepted (bytes% "a = " ++ [49, 95, 48, 101, 50]) = false := by
  decide +kernel

private theorem tierOctValAppendZero (ds : Str) :
    octVal (ds ++ [48]) = 8 * octVal ds := by
  simp [octVal, List.foldl_append]

private theorem tierOctValAppendZeroMono (ds : Str) :
    octVal ds ≤ octVal (ds ++ [48]) := by
  rw [tierOctValAppendZero]
  omega

private theorem tierOctalSmallerWitness :
    accepted (bytes% "a = 0o" ++ (50 :: List.replicate 21 48)) = false := by
  decide +kernel

private theorem tierOctalLargerWitness :
    accepted (bytes% "a = 0o" ++ ((50 :: List.replicate 21 48) ++ [48])) = true := by
  decide +kernel

private theorem tierBomWitness :
    outcome ([0xEF, 0xBB, 0xBF] ++ bytes% "a = 1") ≠ outcome (bytes% "a = 1") := by
  decide +kernel

private theorem tierOffsetDateTimeWitness :
    accepted (bytes% "a = 1979-05-27T00:32:00" ++ [45, 48, 55, 58, 48, 48]) = false := by
  decide +kernel

/-! Reasonable-input statements and weakening maps. -/

def TryparseNoTypeErrorReasonable : Prop :=
  ∀ s : Str, tierReasonableStr s → thrown s ≠ some .typeError

theorem TryparseNoTypeErrorReasonable_weaken :
    TryparseNoTypeError → TryparseNoTypeErrorReasonable := by
  intro h s _
  apply h s

def TryparseNoArgumentErrorReasonable : Prop :=
  ∀ (s : Str) (msg : String), tierReasonableStr s →
    thrown s ≠ some (.jl (.argumentError msg))

theorem TryparseNoArgumentErrorReasonable_weaken :
    TryparseNoArgumentError → TryparseNoArgumentErrorReasonable := by
  intro h s msg _
  apply h s msg

def BaseParserNoThrowReasonable : Prop :=
  ∀ (s : Str) (e : Exc), tierReasonableStr s →
    thrown s false = some e → ∃ t, e = .parserError t

theorem BaseParserNoThrowReasonable_weaken :
    BaseParserNoThrow → BaseParserNoThrowReasonable := by
  intro h s e _ hs
  apply h s e hs

def InlineTableClosedReasonable : Prop :=
  ∀ k j : Str, tierReasonableStr k → tierReasonableStr j → BareKey k → BareKey j →
    rejected (k ++ bytes% " = {}\n[[" ++ k ++ bytes% "." ++ j ++ bytes% "]]") = true

theorem InlineTableClosedReasonable_weaken :
    InlineTableClosed → InlineTableClosedReasonable := by
  intro h k j _ _ hk hj
  apply h k j hk hj

def NoHexFloatReasonable : Prop :=
  ∀ ds : Str, tierReasonableStr ds → ds ≠ [] → (∀ b ∈ ds, decDigit b = true) →
    rejected (bytes% "a = 0x." ++ ds) = true

theorem NoHexFloatReasonable_weaken : NoHexFloat → NoHexFloatReasonable := by
  intro h ds _ hn hd
  apply h ds hn hd

def DateTimeUnsignedReasonable : Prop :=
  (∀ sg d1 d2 d3 : Nat,
    ReasonableInt (sg : Int) → ReasonableInt (d1 : Int) →
    ReasonableInt (d2 : Int) → ReasonableInt (d3 : Int) →
    (sg = 43 ∨ sg = 45) → decDigit d1 = true → decDigit d2 = true → decDigit d3 = true →
      rejected (bytes% "a = " ++ [sg, d1, d2, d3] ++ bytes% "-01-01") = true) ∧
  (∀ sg h : Nat, ReasonableInt (sg : Int) → ReasonableInt (h : Int) →
    (sg = 43 ∨ sg = 45) → decDigit h = true →
      rejected (bytes% "a = " ++ [sg, h] ++ bytes% ":30:00") = true)

theorem DateTimeUnsignedReasonable_weaken :
    DateTimeUnsigned → DateTimeUnsignedReasonable := by
  intro h
  apply And.intro
  · intro sg d1 d2 d3 _ _ _ _ hs hd1 hd2 hd3
    apply h.1 sg d1 d2 d3 hs hd1 hd2 hd3
  · intro sg hr _ _ hs hh
    apply h.2 sg hr hs hh

def NoTableOverwriteReasonable : Prop :=
  ∀ a b c : Str, tierReasonableStr a → tierReasonableStr b → tierReasonableStr c →
    BareKey a → BareKey b → BareKey c → ∀ n : Nat, ReasonableInt (n : Int) →
    decDigit n = true →
    rejected (bytes% "[" ++ a ++ bytes% "." ++ b ++ bytes% "." ++ c ++ bytes% "]\n[" ++ a ++
      bytes% "]\n" ++ b ++ bytes% " = " ++ [n]) = true

theorem NoTableOverwriteReasonable_weaken :
    NoTableOverwrite → NoTableOverwriteReasonable := by
  intro h a b c _ _ _ ha hb hc n _ hn
  apply h a b c ha hb hc n hn

def SingleLineNoContinuationReasonable : Prop :=
  ∀ x y : Str, tierReasonableStr x → tierReasonableStr y →
    (∀ b ∈ x ++ y, lowerLetter b = true) →
    rejected (bytes% "a = \"" ++ x ++ bytes% "\\\n" ++ y ++ bytes% "\"") = true

theorem SingleLineNoContinuationReasonable_weaken :
    SingleLineNoContinuation → SingleLineNoContinuationReasonable := by
  intro h x y _ _ hl
  apply h x y hl

def ControlCharsRejectedReasonable : Prop :=
  ∀ c : Nat, ReasonableInt (c : Int) → (c ≤ 8 ∨ (10 ≤ c ∧ c ≤ 31) ∨ c = 127) →
    rejected (bytes% "a = \"x" ++ [c] ++ bytes% "y\"") = true

theorem ControlCharsRejectedReasonable_weaken :
    ControlCharsRejected → ControlCharsRejectedReasonable := by
  intro h c _ hc
  apply h c hc

def InvalidUtf8RejectedReasonable : Prop :=
  ∀ b : Nat, ReasonableInt (b : Int) → 0xF8 ≤ b → b ≤ 0xFF →
    rejected (bytes% "a = \"" ++ [b] ++ bytes% "\"") = true

theorem InvalidUtf8RejectedReasonable_weaken :
    InvalidUtf8Rejected → InvalidUtf8RejectedReasonable := by
  intro h b _ hlo hhi
  apply h b hlo hhi

def HexEscapeCodepointReasonable : Prop :=
  ∀ h1 h2 : Nat, ReasonableInt (h1 : Int) → ReasonableInt (h2 : Int) →
    (hexByte h1).isSome = true → (hexByte h2).isSome = true →
    rootValue (bytes% "a = \"\\x" ++ [h1, h2] ++ bytes% "\"") (bytes% "a") =
      some (.str (utf8 (16 * (hexByte h1).getD 0 + (hexByte h2).getD 0)))

theorem HexEscapeCodepointReasonable_weaken :
    HexEscapeCodepoint → HexEscapeCodepointReasonable := by
  intro h h1 h2 _ _ hh1 hh2
  apply h h1 h2 hh1 hh2

def MultilineQuotesBeforeDelimiterReasonable : Prop :=
  ∀ x : Str, tierReasonableStr x → (∀ b ∈ x, lowerLetter b = true) →
    rootValue (bytes% "a = \"\"\"\"" ++ x ++ bytes% "\"\"\"\"") (bytes% "a") = some (.str (34 :: x ++ [34]))

theorem MultilineQuotesBeforeDelimiterReasonable_weaken :
    MultilineQuotesBeforeDelimiter → MultilineQuotesBeforeDelimiterReasonable := by
  intro h x _ hx
  apply h x hx

def ContinuationTrailingWhitespaceReasonable : Prop :=
  ∀ n : Nat, ReasonableInt (n : Int) → 1 ≤ n →
    rootValue (bytes% "a = \"\"\"x \\" ++ List.replicate n 32 ++ bytes% "\n  y\"\"\"") (bytes% "a") =
      some (.str (bytes% "x y"))

theorem ContinuationTrailingWhitespaceReasonable_weaken :
    ContinuationTrailingWhitespace → ContinuationTrailingWhitespaceReasonable := by
  intro h n _ hn
  apply h n hn

def FloatUnderscoreExponentReasonable : Prop :=
  ∀ d1 d2 d3 : Nat, ReasonableInt (d1 : Int) → ReasonableInt (d2 : Int) →
    ReasonableInt (d3 : Int) → (49 ≤ d1 ∧ d1 ≤ 57) → decDigit d2 = true → decDigit d3 = true →
    accepted (bytes% "a = " ++ [d1, 95, d2, 101, d3]) = true

theorem FloatUnderscoreExponentReasonable_weaken :
    FloatUnderscoreExponent → FloatUnderscoreExponentReasonable := by
  intro h d1 d2 d3 _ _ _ hd1 hd2 hd3
  apply h d1 d2 d3 hd1 hd2 hd3

def OctalAcceptanceMonotoneReasonable : Prop :=
  ∀ d1 d2 : Str, tierReasonableStr d1 → tierReasonableStr d2 →
    d1 ≠ [] → d2 ≠ [] → (∀ b ∈ d1 ++ d2, octDigit b = true) →
    octVal d1 ≤ octVal d2 → accepted (bytes% "a = 0o" ++ d2) = true →
      accepted (bytes% "a = 0o" ++ d1) = true

theorem OctalAcceptanceMonotoneReasonable_weaken :
    OctalAcceptanceMonotone → OctalAcceptanceMonotoneReasonable := by
  intro h d1 d2 _ _ hn1 hn2 hd hle ha
  apply h d1 d2 hn1 hn2 hd hle ha

def BomSkippedReasonable : Prop :=
  ∀ s : Str, tierReasonableStr s → outcome ([0xEF, 0xBB, 0xBF] ++ s) = outcome s

theorem BomSkippedReasonable_weaken : BomSkipped → BomSkippedReasonable := by
  intro h s _
  apply h s

def OffsetDateTimeAcceptedReasonable : Prop :=
  ∀ sg h1 h2 m1 m2 : Nat,
    ReasonableInt (sg : Int) → ReasonableInt (h1 : Int) → ReasonableInt (h2 : Int) →
    ReasonableInt (m1 : Int) → ReasonableInt (m2 : Int) →
    (sg = 43 ∨ sg = 45) → (48 ≤ h1 ∧ h1 ≤ 49) → decDigit h2 = true →
    (48 ≤ m1 ∧ m1 ≤ 53) → decDigit m2 = true →
      accepted (bytes% "a = 1979-05-27T00:32:00" ++ [sg, h1, h2, 58, m1, m2]) = true

theorem OffsetDateTimeAcceptedReasonable_weaken :
    OffsetDateTimeAccepted → OffsetDateTimeAcceptedReasonable := by
  intro h sg h1 h2 m1 m2 _ _ _ _ _ hs hh1 hh2 hm1 hm2
  apply h sg h1 h2 m1 m2 hs hh1 hh2 hm1 hm2

def DecimalInt64TypedReasonable : Prop :=
  ∀ n : Nat, ReasonableInt (n : Int) → n < 2 ^ 63 →
    rootValue (bytes% "a = " ++ digitsStr 10 n) (bytes% "a") = some (.int .i64 n)

theorem DecimalInt64TypedReasonable_weaken :
    DecimalInt64Typed → DecimalInt64TypedReasonable := by
  intro h n _ hn
  apply h n hn

private theorem digitsStr10_all_digit (n : Nat) :
    ∀ b ∈ digitsStr 10 n, 48 ≤ b ∧ b ≤ 57 := by
  intro b hb
  unfold digitsStr at hb
  rw [Nat.toDigits_eq_ite (by decide)] at hb
  split at hb
  · rename_i h
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    rw [hb, Nat.toNat_digitChar_of_lt_ten h]
    omega
  · rename_i h
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | hb
    · exact digitsStr10_all_digit (n / 10) b hb
    · rw [hb, Nat.toNat_digitChar_of_lt_ten (Nat.mod_lt _ (by decide))]
      omega
termination_by n
decreasing_by omega

private theorem digitsStr10_head_pos (n : Nat) (hn : 0 < n) :
    ∃ d0 rest, digitsStr 10 n = d0 :: rest ∧ 49 ≤ d0 ∧ d0 ≤ 57 := by
  unfold digitsStr
  rw [Nat.toDigits_eq_ite (by decide)]
  split
  · rename_i h
    refine ⟨(Nat.digitChar n).toNat, [], rfl, ?_, ?_⟩ <;>
      rw [Nat.toNat_digitChar_of_lt_ten h] <;> omega
  · rename_i h
    obtain ⟨d0, rest, heq, hlo, hhi⟩ := digitsStr10_head_pos (n / 10) (by omega)
    unfold digitsStr at heq
    rw [List.map_append, heq]
    exact ⟨d0, rest ++ [(Nat.digitChar (n % 10)).toNat], rfl, hlo, hhi⟩
termination_by n
decreasing_by omega

private theorem digitsStr10_length (n k : Nat) (hk : 1 ≤ k) (hn : n < 10 ^ k) :
    (digitsStr 10 n).length ≤ k := by
  unfold digitsStr
  rw [List.length_map, Nat.toDigits_eq_ite (by decide)]
  split
  · simp; omega
  · rename_i h
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp at hn; omega
      · exact hj
    have hd : n / 10 < 10 ^ j := by
      rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ]
      exact hn
    have ih := digitsStr10_length (n / 10) j hj hd
    unfold digitsStr at ih
    rw [List.length_map] at ih
    simp only [List.length_append, List.length_singleton]
    omega
termination_by n
decreasing_by omega

private theorem digitsStr10_posVal (n : Nat) :
    JuliaLean.Proofs.Search.parse.Numerals.positionalValue 10 ((digitsStr 10 n).map (· - 48)) =
      (n : Int) := by
  unfold digitsStr
  rw [Nat.toDigits_eq_ite (by decide)]
  split
  · rename_i h
    simp only [List.map_cons, List.map_nil, JuliaLean.Proofs.Search.parse.Numerals.positionalValue,
      List.foldl_cons, List.foldl_nil, Nat.toNat_digitChar_of_lt_ten h, Nat.add_sub_cancel_left,
      Int.ofNat_eq_natCast]
    omega
  · rename_i h
    have ih := digitsStr10_posVal (n / 10)
    unfold digitsStr at ih
    simp only [List.map_append, List.map_cons, List.map_nil,
      JuliaLean.Proofs.Search.parse.Numerals.positionalValue, List.foldl_append,
      List.foldl_cons, List.foldl_nil, Nat.toNat_digitChar_of_lt_ten (Nat.mod_lt _ (by decide)),
      Nat.add_sub_cancel_left]
    change JuliaLean.Proofs.Search.parse.Numerals.positionalValue 10
        ((List.map Char.toNat (Nat.toDigits 10 (n / 10))).map (· - 48)) * 10 +
        ((n % 10 : Nat) : Int) = (n : Int)
    rw [ih]
    omega
termination_by n
decreasing_by omega

private theorem digitsStr10_rep (ds : Str) (h : ∀ b ∈ ds, 48 ≤ b ∧ b ≤ 57) :
    JuliaLean.Proofs.Search.parse.Numerals.RepresentsDigits 10
      (ds.map JuliaLean.ParsePrint.IntParse.byte) (ds.map (· - 48)) := by
  induction ds with
  | nil => trivial
  | cons b bs ih =>
    have hb := h b (List.mem_cons_self ..)
    refine ⟨?_, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩
    dsimp only
    refine ⟨by omega, Or.inl ⟨by omega, ?_⟩⟩
    change wrapInt .u8 (b : Int) = 48 + ((b - 48 : Nat) : Int)
    rw [wrapInt_of_inRange .u8 (b : Int)
      ⟨by change (0 : Int) ≤ (b : Int); omega, by change (b : Int) ≤ 255; omega⟩]
    omega

private theorem toml_parseBits_decimal (n : Nat) (d0 : Nat) (rest : Str)
    (hn : n ≤ 2 ^ 31) (hd0 : 49 ≤ d0 ∧ d0 ≤ 57)
    (hds : digitsStr 10 n = d0 :: rest) :
    ∀ l : Parser, parseBits .i64 (d0 :: rest) none l = .ok ((n : Int), l) := by
  intro l
  have hall : ∀ b ∈ d0 :: rest, 48 ≤ b ∧ b ≤ 57 := by
    rw [← hds]; exact digitsStr10_all_digit n
  let bytes := (d0 :: rest).map JuliaLean.ParsePrint.IntParse.byte
  let digits := (d0 :: rest).map (· - 48)
  have hrep : JuliaLean.Proofs.Search.parse.Numerals.RepresentsDigits 10 bytes digits :=
    digitsStr10_rep (d0 :: rest) hall
  have hval : JuliaLean.Proofs.Search.parse.Numerals.positionalValue 10 digits = (n : Int) := by
    dsimp only [digits]; rw [← hds]; exact digitsStr10_posVal n
  have hparseint : JuliaLean.ParsePrint.IntParse.parseint .i64 bytes 1
      (JuliaLean.ParsePrint.IntParse.ncu bytes) 10 false = .ok (.val (JInt.lit .i64 (n : Int))) := by
    have hcon := (JuliaLean.Proofs.Search.parse.Grammar.representedParseintContract_proven
      .i64 10 false bytes digits (n : Int) (by decide) (by decide) (by simp [digits])
      (by intro hf; cases hf) hrep (by simp [hval])).1
    exact hcon ⟨by change -9223372036854775808 ≤ (n : Int); omega,
      by change (n : Int) ≤ 9223372036854775807; omega⟩
  have hbyte_val : ∀ b : Nat, 48 ≤ b ∧ b ≤ 57 → (JuliaLean.ParsePrint.IntParse.byte b).val = (b : Int) := by
    intro b hb
    change wrapInt .u8 (b : Int) = (b : Int)
    exact wrapInt_of_inRange .u8 (b : Int) ⟨by change 0 ≤ (b : Int); omega, by change (b : Int) ≤ 255; omega⟩
  have hcu_bound : ∀ p : Int, 1 ≤ p → p ≤ JuliaLean.ParsePrint.IntParse.ncu bytes →
      48 ≤ (JuliaLean.ParsePrint.IntParse.cu bytes p).val ∧
      (JuliaLean.ParsePrint.IntParse.cu bytes p).val ≤ 57 := by
    intro p hp1 hp2
    have hlen : bytes.length = rest.length + 1 := by simp [bytes]
    have hp_lt : (p - 1).toNat < (d0 :: rest).length := by
      unfold JuliaLean.ParsePrint.IntParse.ncu at hp2
      simp only [hlen] at hp2
      simp; omega
    have hget : JuliaLean.ParsePrint.IntParse.cu bytes p =
        JuliaLean.ParsePrint.IntParse.byte ((d0 :: rest)[(p - 1).toNat]'hp_lt) := by
      unfold JuliaLean.ParsePrint.IntParse.cu
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp only [bytes, List.length_map]; exact hp_lt)]
      simp only [Option.getD_some, bytes, List.getElem_map]
    rw [hget]
    have hmem : (d0 :: rest)[(p - 1).toNat]'hp_lt ∈ d0 :: rest := List.getElem_mem hp_lt
    have hb := hall _ hmem
    rw [hbyte_val _ hb]
    omega
  have hcu1 : (JuliaLean.ParsePrint.IntParse.cu bytes 1).val = (d0 : Int) := by
    change (JuliaLean.ParsePrint.IntParse.byte d0).val = (d0 : Int)
    exact hbyte_val d0 (by omega)
  have hskip1 : JuliaLean.ParsePrint.IntParse.skipspace bytes 1 (JuliaLean.ParsePrint.IntParse.ncu bytes) = 1 :=
    JuliaLean.Proofs.Search.parse.skipspace_at_plain_ascii bytes 1
      (JuliaLean.ParsePrint.IntParse.ncu bytes) (by rw [hcu1]; omega) (by rw [hcu1]; omega)
      (by rw [hcu1]; omega)
  have hncu_pos : 1 ≤ JuliaLean.ParsePrint.IntParse.ncu bytes := by
    unfold JuliaLean.ParsePrint.IntParse.ncu; simp [bytes]; omega
  have hskipB : JuliaLean.ParsePrint.IntParse.skipspaceBack bytes 1
      (JuliaLean.ParsePrint.IntParse.ncu bytes) = JuliaLean.ParsePrint.IntParse.ncu bytes := by
    have hlast := hcu_bound (JuliaLean.ParsePrint.IntParse.ncu bytes) hncu_pos (by omega)
    exact JuliaLean.Proofs.Search.parse.skipspaceBack_at_plain_ascii bytes 1
      (JuliaLean.ParsePrint.IntParse.ncu bytes) (by omega) (by omega) (by omega)
  have hpre : JuliaLean.ParsePrint.IntParse.preamble true 0 bytes 1
      (JuliaLean.ParsePrint.IntParse.ncu bytes) = (1, 10, 1) := by
    unfold JuliaLean.ParsePrint.IntParse.preamble
    rw [hskip1]
    have hcuN1 : JuliaLean.ParsePrint.IntParse.cuN bytes 1 = d0 := by
      unfold JuliaLean.ParsePrint.IntParse.cuN
      rw [hcu1]; omega
    have hgt : ¬ (1 : Int) > JuliaLean.ParsePrint.IntParse.ncu bytes := by omega
    simp [hgt, hcuN1, show d0 ≠ 45 by omega, show d0 ≠ 43 by omega, show d0 ≠ 48 by omega]
  have hvalid : ∀ p, 1 ≤ p → p ≤ JuliaLean.ParsePrint.IntParse.ncu bytes →
      (JuliaLean.ParsePrint.IntParse.digitvalue (JuliaLean.ParsePrint.IntParse.cu bytes p) 10).val < 10 := by
    intro p hp1 hp2
    have hb := hcu_bound p hp1 hp2
    unfold JuliaLean.ParsePrint.IntParse.digitvalue
    simp only [hb, and_self, ↓reduceIte]
    change wrapInt .u8 ((JuliaLean.ParsePrint.IntParse.cu bytes p).val - (JuliaLean.ParsePrint.IntParse.byte 48).val) < 10
    have h48 : (JuliaLean.ParsePrint.IntParse.byte 48).val = 48 := by decide
    rw [h48, wrapInt_of_inRange .u8 _ ⟨by change 0 ≤ _; omega, by change _ ≤ 255; omega⟩]
    omega
  have hpub := (JuliaLean.Proofs.Search.parse.shape_public .i64 bytes none 0 1 10 1
    (JuliaLean.ParsePrint.IntParse.ncu bytes) rfl hpre (by decide) (by decide) (by decide)
    (by decide) hskipB hncu_pos hvalid
    (by unfold JuliaLean.ParsePrint.IntParse.ncu; omega)).1 (JInt.lit .i64 (n : Int)) hparseint
  have hlit_val : (JInt.lit .i64 (n : Int)).val = (n : Int) := by
    change wrapInt .i64 (n : Int) = (n : Int)
    exact wrapInt_of_inRange .i64 (n : Int) ⟨by change -9223372036854775808 ≤ (n : Int); omega,
      by change (n : Int) ≤ 9223372036854775807; omega⟩
  unfold parseBits
  rw [show List.map JuliaLean.ParsePrint.IntParse.byte (d0 :: rest) = bytes from rfl, hpub.2]
  dsimp only
  rw [hlit_val]
  rfl

private theorem m_run {α} (x : M α) (l : Parser) : StateT.run x l = x l := rfl
private theorem m_get (l : Parser) : (get : M Parser) l = .ok (l, l) := rfl
private theorem m_getThe (l : Parser) : (getThe Parser : M Parser) l = .ok (l, l) := rfl
private theorem m_set (l' l : Parser) : (set l' : M Unit) l = .ok ((), l') := rfl
private theorem m_modify (f : Parser → Parser) (l : Parser) :
    (modify f : M Unit) l = .ok ((), f l) := rfl
private theorem m_modifyGet {α} (f : Parser → α × Parser) (l : Parser) :
    (modifyGet f : M α) l = .ok (f l) := rfl
private theorem m_pure {α} (a : α) (l : Parser) : (pure a : M α) l = .ok (a, l) := rfl
private theorem m_stpure {α} (a : α) (l : Parser) : (StateT.pure a : M α) l = .ok (a, l) := rfl
private theorem m_bind {α β} (x : M α) (f : α → M β) (l : Parser) :
    (x >>= f) l = (x l).bind (fun p => f p.1 p.2) := rfl
private theorem m_stbind {α β} (x : M α) (f : α → M β) (l : Parser) :
    StateT.bind x f l = (x l).bind (fun p => f p.1 p.2) := rfl
private theorem m_map {α β} (f : α → β) (x : M α) (l : Parser) :
    (f <$> x) l = (x l).bind (fun p => .ok (f p.1, p.2)) := rfl
private theorem m_discard {α} (x : M α) (l : Parser) :
    (discard x : M Unit) l = (x l).bind (fun p => .ok ((), p.2)) := by
  change StateT.map (Function.const α ()) x l = _
  unfold StateT.map
  simp only [bind, Except.bind, pure, Except.pure]
private theorem m_peek (l : Parser) : peek l = .ok (l.current_char, l) := rfl
private theorem exc_bind_ok {α β} (a : α) (f : α → Except Exc β) :
    Except.bind (.ok a) f = f a := rfl
private theorem exc_map_ok {α β} (a : α) (f : α → β) :
    Except.map f (.ok a : Except Exc α) = .ok (f a) := rfl

private def decStateAt (l0 : Parser) (i : Nat) : Parser :=
  if h : i < l0.str.length then
    { l0 with current_char := l0.str[i] * 2 ^ 24, prevpos := (i : Int) + 1, pos := (i : Int) + 2 }
  else
    { l0 with current_char := EOF, prevpos := (l0.str.length : Int) + 1, pos := (l0.str.length : Int) + 1 }

private theorem decStateAt_str (l0 : Parser) (i : Nat) : (decStateAt l0 i).str = l0.str := by
  unfold decStateAt; split <;> rfl
private theorem decStateAt_marker (l0 : Parser) (i : Nat) : (decStateAt l0 i).marker = l0.marker := by
  unfold decStateAt; split <;> rfl
private theorem decStateAt_heap (l0 : Parser) (i : Nat) : (decStateAt l0 i).heap = l0.heap := by
  unfold decStateAt; split <;> rfl
private theorem decStateAt_dotted_keys (l0 : Parser) (i : Nat) :
    (decStateAt l0 i).dotted_keys = l0.dotted_keys := by
  unfold decStateAt; split <;> rfl
private theorem decStateAt_active_table (l0 : Parser) (i : Nat) :
    (decStateAt l0 i).active_table = l0.active_table := by
  unfold decStateAt; split <;> rfl
private theorem decStateAt_current_char (l0 : Parser) (i : Nat) (hi : i < l0.str.length) :
    (decStateAt l0 i).current_char = l0.str[i] * 2 ^ 24 := by
  unfold decStateAt; rw [dif_pos hi]
private theorem decStateAt_current_char_eof (l0 : Parser) :
    (decStateAt l0 l0.str.length).current_char = EOF := by
  unfold decStateAt; rw [dif_neg (Nat.lt_irrefl _)]

private theorem decStateAt_eat_char (l0 : Parser) (i : Nat)
    (hascii : ∀ b ∈ l0.str, b < 0x80) (hi : i < l0.str.length) :
    eat_char (decStateAt l0 i) = .ok (l0.str[i] * 2 ^ 24, decStateAt l0 (i + 1)) := by
  unfold eat_char next_char
  simp only [m_bind, m_stbind, m_map, m_get, m_getThe, m_set, m_modify, m_modifyGet, m_pure, m_stpure,
    exc_bind_ok, decStateAt, hi, ↓reduceDIte]
  by_cases h1 : i + 1 < l0.str.length
  · have hnotgt : ¬ ((i : Int) + 2 > (l0.str.length : Int)) := by omega
    have hcu : cu l0.str ((i : Int) + 2) = l0.str[i + 1] := by
      unfold cu
      rw [show ((i : Int) + 2 - 1).toNat = i + 1 by omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
      rfl
    have hb : l0.str[i + 1] < 0x80 := hascii _ (List.getElem_mem h1)
    have hnotmb : ¬ (0x80 ≤ l0.str[i + 1] ∧ l0.str[i + 1] ≤ 0xf7) := by omega
    unfold iterate
    simp only [hnotgt, hcu, hnotmb, not_false_eq_true, ↓reduceIte, m_bind, m_stbind, m_map, m_set,
      m_modify, m_modifyGet, m_pure, m_stpure, exc_bind_ok, h1, ↓reduceDIte]
    rw [show ((i + 1 : Nat) : Int) + 1 = (i : Int) + 2 by omega,
      show ((i + 1 : Nat) : Int) + 2 = (i : Int) + 2 + 1 by omega]
  · have hgt : (i : Int) + 2 > (l0.str.length : Int) := by omega
    unfold iterate
    simp only [hgt, ↓reduceIte, m_bind, m_set, m_pure, exc_bind_ok, h1, ↓reduceDIte]
    rw [show (l0.str.length : Int) + 1 = (i : Int) + 2 by omega]

private theorem ch_ascii (c : Char) (h : c.toNat < 0x80) : ch c = c.toNat * 2 ^ 24 := by
  unfold ch rawOf utf8
  simp [h]

private theorem isdigit_ascii_mul (b : Nat) (h1 : 48 ≤ b) (h2 : b ≤ 57) :
    isdigit (b * 2 ^ 24) = true := by
  unfold isdigit
  rw [ch_ascii '0' (by decide), ch_ascii '9' (by decide)]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have h48 : '0'.toNat = 48 := rfl
  have h57 : '9'.toNat = 57 := rfl
  rw [h48, h57]
  exact ⟨Nat.mul_le_mul_right (2 ^ 24) h1, Nat.mul_le_mul_right (2 ^ 24) h2⟩

private theorem ne_underscore_ascii_mul (b : Nat) (h2 : b ≤ 57) :
    (b * 2 ^ 24 == ch '_') = false := by
  rw [ch_ascii '_' (by decide), beq_eq_false_iff_ne]
  intro h
  have h' := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 24) h
  have h95 : '_'.toNat = 95 := rfl
  omega

set_option maxRecDepth 32768 in
private theorem decStateAt_abuLoop_step (l0 : Parser)
    (hascii : ∀ b ∈ l0.str, b < 0x80)
    (fuel i : Nat) (atLeast : Bool) (hilt : i < l0.str.length)
    (hb : 48 ≤ l0.str[i] ∧ l0.str[i] ≤ 57) :
    abuLoop isdigit (fuel + 1) false false atLeast false (decStateAt l0 i) =
      abuLoop isdigit fuel false false true false (decStateAt l0 (i + 1)) := by
  rw [abuLoop, m_bind, m_peek, exc_bind_ok]
  dsimp only
  rw [decStateAt_current_char l0 i hilt, ne_underscore_ascii_mul _ hb.2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [isdigit_ascii_mul _ hb.1 hb.2]
  simp only [↓reduceIte]
  rw [m_bind, m_discard, decStateAt_eat_char l0 i hascii hilt, exc_bind_ok]
  dsimp only
  rw [exc_bind_ok]

private theorem decStateAt_abuLoop_eof (l0 : Parser) (fuel : Nat) (atLeast : Bool) :
    abuLoop isdigit (fuel + 1) false false atLeast false (decStateAt l0 l0.str.length) =
      .ok ((atLeast, false), decStateAt l0 l0.str.length) := by
  rw [abuLoop]
  have hc := decStateAt_current_char_eof l0
  have heof_u : (EOF == ch '_') = false := by
    rw [ch_ascii '_' (by decide), beq_eq_false_iff_ne]; unfold EOF; omega
  have heof_d : isdigit EOF = false := by
    unfold isdigit
    rw [ch_ascii '0' (by decide), ch_ascii '9' (by decide)]
    unfold EOF; decide
  simp only [m_bind, m_peek, m_pure, exc_bind_ok,
    hc, heof_u, heof_d, Bool.false_eq_true, ↓reduceIte]

private theorem decStateAt_abuLoop (l0 : Parser)
    (hascii : ∀ b ∈ l0.str, b < 0x80) :
    ∀ (fuel i : Nat) (atLeast : Bool),
      i ≤ l0.str.length → l0.str.length - i < fuel →
      (∀ j (hj : j < l0.str.length), i ≤ j → 48 ≤ l0.str[j] ∧ l0.str[j] ≤ 57) →
      abuLoop isdigit fuel false false atLeast false (decStateAt l0 i) =
        .ok ((atLeast || decide (i < l0.str.length), false), decStateAt l0 l0.str.length) := by
  intro fuel
  induction fuel with
  | zero => intro i _ _ hfuel _; omega
  | succ fuel ih =>
    intro i atLeast hile hfuel hdig
    by_cases hilt : i < l0.str.length
    · rw [decStateAt_abuLoop_step l0 hascii fuel i atLeast hilt (hdig i hilt (Nat.le_refl i))]
      rw [ih (i + 1) true (by omega) (by omega) (fun j hj hij => hdig j hj (by omega))]
      simp [hilt]
    · have heq : i = l0.str.length := by omega
      subst heq
      rw [decStateAt_abuLoop_eof]
      simp

private theorem toml_acc_false (f : Nat → Bool) (l : Parser)
    (h : l.current_char = EOF ∨ f l.current_char = false) :
    accept f l = .ok (false, l) := by
  unfold accept
  rcases h with h | h
  · simp [m_bind, m_peek, m_pure, exc_bind_ok, h]
  · by_cases he : l.current_char = EOF
    · simp [m_bind, m_peek, m_pure, exc_bind_ok, he]
    · simp [m_bind, m_peek, m_pure, exc_bind_ok, he, h]

private theorem toml_batch_false (f : Nat → Bool) (k : Nat) (l : Parser)
    (h : l.current_char = EOF ∨ f l.current_char = false) :
    accept_batch f (k + 1) l = .ok (false, l) := by
  rw [accept_batch]
  simp only [m_bind, exc_bind_ok, toml_acc_false f l h, Bool.false_eq_true, ↓reduceIte, m_pure]

private theorem toml_skip_ws_nl_false (k1 k2 : Nat) (l : Parser)
    (h1 : l.current_char = EOF ∨ (iswhitespace l.current_char || isnewline l.current_char) = false)
    (h2 : l.current_char = EOF ∨ (l.current_char == ch '#') = false) :
    skip_ws_nl (k1 + 1) (k2 + 1) l = .ok (false, l) := by
  rw [skip_ws_nl]
  unfold skip_comment acceptC
  simp only [m_bind, m_map, exc_bind_ok,
    toml_batch_false (fun x => iswhitespace x || isnewline x) k1 l h1,
    toml_acc_false (· == ch '#') l h2,
    Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte, m_pure]

set_option maxRecDepth 32768 in
private theorem toml_acc_true (f : Nat → Bool) (l0 : Parser) (i : Nat)
    (hascii : ∀ b ∈ l0.str, b < 0x80) (hi : i < l0.str.length)
    (hne : (l0.str[i] * 2 ^ 24 == EOF) = false) (hf : f (l0.str[i] * 2 ^ 24) = true) :
    accept f (decStateAt l0 i) = .ok (true, decStateAt l0 (i + 1)) := by
  unfold accept
  rw [m_bind, m_peek, exc_bind_ok]
  dsimp only
  rw [decStateAt_current_char l0 i hi, hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hf]
  simp only [↓reduceIte, m_map, m_bind, m_discard, m_pure, decStateAt_eat_char l0 i hascii hi, exc_bind_ok]

set_option maxRecDepth 32768 in
private theorem toml_batch_one (f : Nat → Bool) (k : Nat) (l0 : Parser) (i : Nat)
    (hascii : ∀ b ∈ l0.str, b < 0x80) (hi : i < l0.str.length)
    (hne : (l0.str[i] * 2 ^ 24 == EOF) = false) (hf : f (l0.str[i] * 2 ^ 24) = true)
    (hnext : (decStateAt l0 (i + 1)).current_char = EOF ∨ f (decStateAt l0 (i + 1)).current_char = false) :
    accept_batch f (k + 2) (decStateAt l0 i) = .ok (true, decStateAt l0 (i + 1)) := by
  rw [accept_batch, m_bind, toml_acc_true f l0 i hascii hi hne hf, exc_bind_ok]
  dsimp only
  simp only [↓reduceIte, m_map, m_bind, m_discard, m_pure,
    toml_batch_false f k (decStateAt l0 (i + 1)) hnext, exc_bind_ok]

private def decInitParser (s : Str) : Parser :=
  { str := s, dates := true, current_char := EOF, pos := 1, prevpos := 0, marker := 0,
    active_table := 0, dotted_keys := [], chunks := [], inline_tables := [],
    static_arrays := [], defined_tables := [], implicit_tables := [],
    heap := [.table []] }

set_option maxRecDepth 32768 in
private theorem toml_parse_key_a (d0 : Nat) (rest : Str)
    (hascii : ∀ b ∈ (bytes% "a = " ++ d0 :: rest), b < 0x80) :
    let s := bytes% "a = " ++ d0 :: rest
    let l0 := decInitParser s
    let l_key := { l0 with marker := 1, dotted_keys := [bytes% "a"] }
    parse_key (rest.length + 7) (decStateAt l0 0) = .ok ([bytes% "a"], decStateAt l_key 2) := by
  intro s l0 l_key
  have hs_eq : s = 97 :: 32 :: 61 :: 32 :: d0 :: rest := rfl
  have hs_len : s.length = rest.length + 5 := by simp [s]
  have hl0_str : l0.str = s := rfl
  have hl_key_str : l_key.str = s := rfl
  have hc0 : (decStateAt l0 0).current_char = 97 * 2 ^ 24 := by
    rw [decStateAt_current_char l0 0 (by rw [hl0_str, hs_len]; omega)]; simp [hl0_str, hs_eq]
  unfold parse_key
  rw [_parse_key, m_bind, m_modify, exc_bind_ok]
  dsimp only
  have hdk_eq : ({ decStateAt l0 0 with dotted_keys := [] } : Parser) = decStateAt l0 0 := by
    simp [decStateAt, hl0_str, hs_eq, l0, decInitParser]
  rw [hdk_eq]
  unfold skip_ws
  rw [m_bind, m_discard, toml_batch_false iswhitespace (rest.length + 6) (decStateAt l0 0)
    (Or.inr (by rw [hc0]; decide)), exc_bind_ok]
  dsimp only
  rw [exc_bind_ok]
  repeat rw [m_bind]
  rw [m_get, exc_bind_ok]; dsimp only
  rw [decStateAt_dotted_keys]
  simp only [show l0.dotted_keys.isEmpty = true from rfl, ↓reduceIte]
  unfold acceptC
  repeat rw [m_bind]
  rw [toml_acc_false (· == ch '=') (decStateAt l0 0) (Or.inr (by rw [hc0]; decide)), exc_bind_ok]
  dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
  repeat (rw [m_pure, exc_bind_ok]; dsimp only)
  repeat rw [m_bind]
  rw [toml_acc_false (· == ch '"') (decStateAt l0 0) (Or.inr (by rw [hc0]; decide)), exc_bind_ok]
  dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
  repeat rw [m_bind]
  rw [toml_acc_false (· == ch '\'') (decStateAt l0 0) (Or.inr (by rw [hc0]; decide)), exc_bind_ok]
  dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
  let l1 : Parser := { l0 with marker := 1 }
  have hl1_str : l1.str = s := rfl
  have hsetm1 : set_marker (decStateAt l0 0) = .ok ((), decStateAt l1 0) := by
    unfold set_marker
    simp [m_modify, m_modifyGet, decStateAt, hl0_str, hl1_str, hs_eq, l0, l1, decInitParser]
  repeat rw [m_bind]
  rw [hsetm1, exc_bind_ok]; dsimp only
  have hbk_batch : accept_batch isvalid_barekey_char (rest.length + 7) (decStateAt l1 0) =
      .ok (true, decStateAt l1 1) :=
    toml_batch_one isvalid_barekey_char (rest.length + 5) l1 0 hascii (by rw [hl1_str, hs_len]; omega)
      (by simp only [hl1_str, hs_eq, List.getElem_cons_zero]; decide)
      (by simp only [hl1_str, hs_eq, List.getElem_cons_zero]; decide)
      (Or.inr (by rw [decStateAt_current_char l1 1 (by rw [hl1_str, hs_len]; omega)]; simp [hl1_str, hs_eq]; decide))
  repeat rw [m_bind]
  rw [hbk_batch, exc_bind_ok]; dsimp only
  simp only [↓reduceIte]
  repeat rw [m_bind]
  rw [m_peek, exc_bind_ok]; dsimp only
  rw [show (decStateAt l1 1).current_char = 32 * 2 ^ 24 by
    rw [decStateAt_current_char l1 1 (by rw [hl1_str, hs_len]; omega)]; simp [hl1_str, hs_eq]]
  rw [show (!(32 * 2 ^ 24 == ch '.' || iswhitespace (32 * 2 ^ 24) || 32 * 2 ^ 24 == ch ']' ||
    32 * 2 ^ 24 == ch '=')) = false by decide]
  simp only [Bool.false_eq_true, ↓reduceIte]
  repeat (rw [m_pure, exc_bind_ok]; dsimp only)
  have hslice_a : slice s 1 1 = bytes% "a" := by simp [slice, hs_eq]
  unfold take_substring
  repeat rw [m_bind]
  rw [m_get, exc_bind_ok]; dsimp only
  rw [decStateAt_str, decStateAt_marker, hl1_str, show l1.marker = 1 from rfl,
    show (decStateAt l1 1).prevpos = 2 by simp [decStateAt, hl1_str, hs_eq],
    show (2 : Int) - 1 = 1 by decide, hslice_a]
  repeat (rw [m_pure, exc_bind_ok]; dsimp only)
  repeat rw [m_bind]
  rw [m_modify, exc_bind_ok]; dsimp only
  have hdk_upd : ({ decStateAt l1 1 with dotted_keys := (decStateAt l1 1).dotted_keys ++ [bytes% "a"] } : Parser) =
      decStateAt l_key 1 := by
    simp [decStateAt, hs_eq, l1, l_key, l0, decInitParser]
  rw [hdk_upd]
  have hws1 : accept_batch iswhitespace (rest.length + 7) (decStateAt l_key 1) = .ok (true, decStateAt l_key 2) :=
    toml_batch_one iswhitespace (rest.length + 5) l_key 1 hascii (by rw [hl_key_str, hs_len]; omega)
      (by simp only [hl_key_str, hs_eq, List.getElem_cons_succ, List.getElem_cons_zero]; decide)
      (by simp only [hl_key_str, hs_eq, List.getElem_cons_succ, List.getElem_cons_zero]; decide)
      (Or.inr (by rw [decStateAt_current_char l_key 2 (by rw [hl_key_str, hs_len]; omega)]; simp [hl_key_str, hs_eq]; decide))
  repeat rw [m_bind]
  rw [m_discard, hws1, exc_bind_ok]; dsimp only; rw [exc_bind_ok]; dsimp only
  repeat rw [m_bind]
  rw [toml_acc_false (· == ch '.') (decStateAt l_key 2)
    (Or.inr (by rw [decStateAt_current_char l_key 2 (by rw [hl_key_str, hs_len]; omega)]; simp [hl_key_str, hs_eq]; decide)),
    exc_bind_ok]
  dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
  repeat (rw [m_pure, exc_bind_ok]; dsimp only)
  simp only [m_bind, m_map, m_get, m_getThe, m_pure, exc_bind_ok,
    decStateAt_dotted_keys, show l_key.dotted_keys = [bytes% "a"] from rfl]

set_option maxRecDepth 32768 in
private theorem toml_parse_num_pos (n d0 : Nat) (rest : Str)
    (hn : n ≤ 2 ^ 31) (hd0_lo : 49 ≤ d0) (hd0_hi : d0 ≤ 57)
    (hds : digitsStr 10 n = d0 :: rest)
    (hlen10 : (d0 :: rest).length ≤ 10)
    (hall_ds : ∀ b ∈ d0 :: rest, 48 ≤ b ∧ b ≤ 57)
    (hascii : ∀ b ∈ (bytes% "a = " ++ d0 :: rest), b < 0x80) :
    let s := bytes% "a = " ++ d0 :: rest
    let l0 := decInitParser s
    let l_key := { l0 with marker := 1, dotted_keys := [bytes% "a"] }
    let l5 := { l_key with marker := 5 }
    parse_number_or_date_start (rest.length + 7) (decStateAt l_key 4) =
      .ok (some (.int .i64 n), decStateAt l5 s.length) := by
  intro s l0 l_key l5
  have hs_eq : s = 97 :: 32 :: 61 :: 32 :: d0 :: rest := rfl
  have hs_len : s.length = rest.length + 5 := by simp [s]
  have hl_key_str : l_key.str = s := rfl
  have hl5_str : l5.str = s := rfl
  have hnot_ascii : ∀ (c : Char), (c.toNat < 49 ∨ 57 < c.toNat) → c.toNat < 0x80 →
      (d0 * 2 ^ 24 == ch c) = false := by
    intro c hne hlt
    rw [ch_ascii c hlt, beq_eq_false_iff_ne]
    intro h; have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 24) h; omega
  unfold parse_number_or_date_start
  have hsetm5 : set_marker (decStateAt l_key 4) = .ok ((), decStateAt l5 4) := by
    unfold set_marker
    simp [m_modify, m_modifyGet, decStateAt, hl_key_str, hl5_str, hs_eq, l5]
  rw [m_bind, hsetm5, exc_bind_ok]
  dsimp only
  have hc4_5 : (decStateAt l5 4).current_char = d0 * 2 ^ 24 := by
    rw [decStateAt_current_char l5 4 (by rw [hl5_str, hs_len]; omega)]
    simp only [hl5_str, hs_eq, List.getElem_cons_succ, List.getElem_cons_zero]
  unfold acceptC
  repeat rw [m_bind]
  rw [toml_acc_false (· == ch '+') (decStateAt l5 4) (Or.inr (by rw [hc4_5]; exact hnot_ascii '+' (by decide) (by decide))), exc_bind_ok]
  dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
  repeat rw [m_bind]
  rw [toml_acc_false (· == ch '-') (decStateAt l5 4) (Or.inr (by rw [hc4_5]; exact hnot_ascii '-' (by decide) (by decide))), exc_bind_ok]
  dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
  repeat (rw [m_pure, exc_bind_ok]; dsimp only)
  repeat rw [m_bind]
  rw [toml_acc_false (· == ch 'i') (decStateAt l5 4) (Or.inr (by rw [hc4_5]; exact hnot_ascii 'i' (by decide) (by decide))), exc_bind_ok]
  dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
  repeat rw [m_bind]
  rw [toml_acc_false (· == ch 'n') (decStateAt l5 4) (Or.inr (by rw [hc4_5]; exact hnot_ascii 'n' (by decide) (by decide))), exc_bind_ok]
  dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
  repeat rw [m_bind]
  rw [toml_acc_false (· == ch '.') (decStateAt l5 4) (Or.inr (by rw [hc4_5]; exact hnot_ascii '.' (by decide) (by decide))), exc_bind_ok]
  dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
  repeat (rw [m_pure, exc_bind_ok]; dsimp only)
  repeat rw [m_bind]
  rw [toml_acc_false (· == ch '0') (decStateAt l5 4) (Or.inr (by rw [hc4_5]; exact hnot_ascii '0' (by decide) (by decide))), exc_bind_ok]
  dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
  repeat (rw [m_pure, exc_bind_ok]; dsimp only)
  have hacc_d0 : accept isdigit (decStateAt l5 4) = .ok (true, decStateAt l5 5) :=
    toml_acc_true isdigit l5 4 hascii (by rw [hl5_str, hs_len]; omega)
      (by simp only [hl5_str, hs_eq, List.getElem_cons_succ, List.getElem_cons_zero, beq_eq_false_iff_ne]; unfold EOF; omega)
      (by simp only [hl5_str, hs_eq, List.getElem_cons_succ, List.getElem_cons_zero]; exact isdigit_ascii_mul d0 (by omega) hd0_hi)
  repeat rw [m_bind]
  rw [hacc_d0, exc_bind_ok]
  dsimp only
  simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  repeat (rw [m_pure, exc_bind_ok]; dsimp only)
  unfold accept_batch_underscore
  have hrest_dig : ∀ j (hj : j < l5.str.length), 5 ≤ j → 48 ≤ l5.str[j] ∧ l5.str[j] ≤ 57 := by
    intro j hj h5
    have h5' : j - 5 < rest.length := by rw [hl5_str, hs_len] at hj; omega
    have hget : l5.str[j] = rest[j - 5]'h5' := by
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 5 := ⟨j - 5, by omega⟩
      simp [hl5_str, hs_eq]
    rw [hget]
    exact hall_ds _ (List.mem_cons_of_mem _ (List.getElem_mem h5'))
  have habu := decStateAt_abuLoop l5 hascii (rest.length + 7) 5 false
    (by rw [hl5_str, hs_len]; omega) (by rw [hl5_str, hs_len]; omega) hrest_dig
  rw [hl5_str] at habu
  repeat rw [m_bind]
  rw [habu, exc_bind_ok]; dsimp only
  repeat rw [m_bind]
  rw [m_peek, exc_bind_ok]; dsimp only
  rw [show (decStateAt l5 s.length).current_char = EOF by
      rw [← hl5_str]; exact decStateAt_current_char_eof l5,
    show ok_end_value EOF = true by decide]
  simp only [Bool.true_or, Bool.and_self, ↓reduceIte]
  have hslice_ds : slice s 5 (s.length : Int) = d0 :: rest := by
    unfold slice
    have hge : ¬ ((s.length : Int) < 5) := by omega
    simp only [hge, ↓reduceIte, show ((5 : Int) - 1).toNat = 4 by omega,
      show ((s.length : Int) - 5 + 1).toNat = rest.length + 1 by omega]
    simp [hs_eq]
  unfold parse_intlike take_string_or_substring take_substring IntSyntax.table
  simp only [m_bind, m_map, m_get, m_getThe, m_pure, exc_bind_ok,
    decStateAt_str, decStateAt_marker, hl5_str, show l5.marker = 5 from rfl,
    show (decStateAt l5 s.length).prevpos = (s.length : Int) + 1 by simp [decStateAt, hl5_str],
    show ((s.length : Int) + 1 - 1) = (s.length : Int) by omega, hslice_ds,
    Bool.false_eq_true, ↓reduceIte, show (d0 :: rest).length ≤ 17 by omega, kindOf,
    toml_parseBits_decimal n d0 rest hn ⟨hd0_lo, hd0_hi⟩ hds]

set_option maxRecDepth 32768 in
private theorem toml_parse_value_pos (n d0 : Nat) (rest : Str)
    (hn : n ≤ 2 ^ 31) (hd0_lo : 49 ≤ d0) (hd0_hi : d0 ≤ 57)
    (hds : digitsStr 10 n = d0 :: rest)
    (hlen10 : (d0 :: rest).length ≤ 10)
    (hall_ds : ∀ b ∈ d0 :: rest, 48 ≤ b ∧ b ≤ 57)
    (hascii : ∀ b ∈ (bytes% "a = " ++ d0 :: rest), b < 0x80) :
    let s := bytes% "a = " ++ d0 :: rest
    let l0 := decInitParser s
    let l_key := { l0 with marker := 1, dotted_keys := [bytes% "a"] }
    let l5 := { l_key with marker := 5 }
    parse_value (rest.length + 7) (4 * rest.length + 35) (decStateAt l_key 4) =
      .ok (.int .i64 n, decStateAt l5 s.length) := by
  intro s l0 l_key l5
  have hs_eq : s = 97 :: 32 :: 61 :: 32 :: d0 :: rest := rfl
  have hs_len : s.length = rest.length + 5 := by simp [s]
  have hl_key_str : l_key.str = s := rfl
  have hc4_k : (decStateAt l_key 4).current_char = d0 * 2 ^ 24 := by
    rw [decStateAt_current_char l_key 4 (by rw [hl_key_str, hs_len]; omega)]
    simp only [hl_key_str, hs_eq, List.getElem_cons_succ, List.getElem_cons_zero]
  have hnot_ascii : ∀ (c : Char), (c.toNat < 49 ∨ 57 < c.toNat) → c.toNat < 0x80 →
      (d0 * 2 ^ 24 == ch c) = false := by
    intro c hne hlt
    rw [ch_ascii c hlt, beq_eq_false_iff_ne]
    intro h; have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 24) h; omega
  rw [parse_value, m_bind, parse_value_dispatch]
  unfold acceptC
  rw [m_bind, toml_acc_false (· == ch '[') (decStateAt l_key 4) (Or.inr (by rw [hc4_k]; exact hnot_ascii '[' (by decide) (by decide))), exc_bind_ok]
  dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [m_bind, toml_acc_false (· == ch '{') (decStateAt l_key 4) (Or.inr (by rw [hc4_k]; exact hnot_ascii '{' (by decide) (by decide))), exc_bind_ok]
  dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [m_bind, toml_acc_false (· == ch '"') (decStateAt l_key 4) (Or.inr (by rw [hc4_k]; exact hnot_ascii '"' (by decide) (by decide))), exc_bind_ok]
  dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [m_bind, toml_acc_false (· == ch '\'') (decStateAt l_key 4) (Or.inr (by rw [hc4_k]; exact hnot_ascii '\'' (by decide) (by decide))), exc_bind_ok]
  dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [m_bind, toml_acc_false (· == ch 't') (decStateAt l_key 4) (Or.inr (by rw [hc4_k]; exact hnot_ascii 't' (by decide) (by decide))), exc_bind_ok]
  dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [m_bind, toml_acc_false (· == ch 'f') (decStateAt l_key 4) (Or.inr (by rw [hc4_k]; exact hnot_ascii 'f' (by decide) (by decide))), exc_bind_ok]
  dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [toml_parse_num_pos n d0 rest hn hd0_lo hd0_hi hds hlen10 hall_ds hascii, exc_bind_ok]
  rfl

set_option maxRecDepth 32768 in
private theorem toml_parse_entry_pos (n d0 : Nat) (rest : Str)
    (hn : n ≤ 2 ^ 31) (hd0_lo : 49 ≤ d0) (hd0_hi : d0 ≤ 57)
    (hds : digitsStr 10 n = d0 :: rest)
    (hlen10 : (d0 :: rest).length ≤ 10)
    (hall_ds : ∀ b ∈ d0 :: rest, 48 ≤ b ∧ b ≤ 57)
    (hascii : ∀ b ∈ (bytes% "a = " ++ d0 :: rest), b < 0x80) :
    let s := bytes% "a = " ++ d0 :: rest
    let l0 := decInitParser s
    let l_end := { l0 with marker := 5, dotted_keys := [bytes% "a"], heap := [.table [(bytes% "a", .int .i64 n)]] }
    parse_entry (rest.length + 7) (4 * rest.length + 36) (.ref 0) (decStateAt l0 0) =
      .ok ((), decStateAt l_end s.length) := by
  intro s l0 l_end
  have hs_eq : s = 97 :: 32 :: 61 :: 32 :: d0 :: rest := rfl
  have hs_len : s.length = rest.length + 5 := by simp [s]
  let l_key : Parser := { l0 with marker := 1, dotted_keys := [bytes% "a"] }
  let l5 : Parser := { l_key with marker := 5 }
  have hl0_str : l0.str = s := rfl
  have hl_key_str : l_key.str = s := rfl
  have hl5_str : l5.str = s := rfl
  rw [parse_entry, m_bind, toml_parse_key_a d0 rest hascii, exc_bind_ok]
  dsimp only
  unfold skip_ws
  rw [m_bind, m_discard, toml_batch_false iswhitespace (rest.length + 6) (decStateAt l_key 2)
    (Or.inr (by rw [decStateAt_current_char l_key 2 (by rw [hl_key_str, hs_len]; omega)]; simp [hl_key_str, hs_eq]; decide)),
    exc_bind_ok]
  dsimp only
  rw [exc_bind_ok]
  have hacc_eq : accept (· == ch '=') (decStateAt l_key 2) = .ok (true, decStateAt l_key 3) :=
    toml_acc_true (· == ch '=') l_key 2 hascii (by rw [hl_key_str, hs_len]; omega)
      (by simp only [hl_key_str, hs_eq, List.getElem_cons_succ, List.getElem_cons_zero]; decide)
      (by simp only [hl_key_str, hs_eq, List.getElem_cons_succ, List.getElem_cons_zero]; decide)
  unfold acceptC
  repeat rw [m_bind]
  rw [hacc_eq, exc_bind_ok]; dsimp only
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_singleton, Nat.lt_irrefl]
  repeat (rw [m_pure, exc_bind_ok]; dsimp only)
  repeat rw [m_bind]
  rw [m_get, exc_bind_ok]; dsimp only
  rw [decStateAt_dotted_keys, show l_key.dotted_keys = [bytes% "a"] from rfl,
    show ([bytes% "a"] : List Str).getLastD [] = bytes% "a" from rfl]
  unfold asDict getObj
  dsimp only
  repeat rw [m_bind]
  rw [m_get, exc_bind_ok]; dsimp only
  rw [decStateAt_heap, show l_key.heap = [.table []] from rfl]
  simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
  repeat (rw [m_pure, exc_bind_ok]; dsimp only)
  unfold dictGet getObj
  repeat rw [m_bind]
  rw [m_get, exc_bind_ok]; dsimp only
  rw [decStateAt_heap, show l_key.heap = [.table []] from rfl]
  simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
  rw [m_pure, exc_bind_ok]; dsimp only
  simp only [List.find?_nil, Option.map_none]
  rw [m_pure, exc_bind_ok]; dsimp only
  have hd0_nws : iswhitespace (d0 * 2 ^ 24) = false := by
    unfold iswhitespace
    rw [ch_ascii ' ' (by decide), ch_ascii '\t' (by decide)]
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    have h32 : ' '.toNat = 32 := rfl
    have h9 : '\t'.toNat = 9 := rfl
    rw [h32, h9]
    constructor <;> (intro h; have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 24) h; omega)
  have hws3 : accept_batch iswhitespace (rest.length + 7) (decStateAt l_key 3) = .ok (true, decStateAt l_key 4) :=
    toml_batch_one iswhitespace (rest.length + 5) l_key 3 hascii (by rw [hl_key_str, hs_len]; omega)
      (by simp only [hl_key_str, hs_eq, List.getElem_cons_succ, List.getElem_cons_zero]; decide)
      (by simp only [hl_key_str, hs_eq, List.getElem_cons_succ, List.getElem_cons_zero]; decide)
      (Or.inr (by rw [decStateAt_current_char l_key 4 (by rw [hl_key_str, hs_len]; omega)]; simp only [hl_key_str, hs_eq, List.getElem_cons_succ, List.getElem_cons_zero]; exact hd0_nws))
  repeat rw [m_bind]
  rw [m_discard, hws3, exc_bind_ok]; dsimp only; rw [exc_bind_ok]; dsimp only
  repeat rw [m_bind]
  have hpv : parse_value (rest.length + 7) (4 * rest.length + 35) (decStateAt l_key 4) =
      .ok (.int .i64 n, decStateAt l5 s.length) :=
    toml_parse_value_pos n d0 rest hn hd0_lo hd0_hi hds hlen10 hall_ds hascii
  rw [hpv, exc_bind_ok]
  dsimp only
  simp only [isDict, dictGet, getObj, m_bind, m_map, m_get, m_getThe, m_pure,
    exc_bind_ok, decStateAt_heap, show l5.heap = [.table []] from rfl,
    List.getD, List.getElem?_cons_zero, Option.getD_some, List.find?_nil, Option.map_none,
    Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    dictSet, List.any_nil, List.nil_append]
  unfold setObj
  rw [m_modify, decStateAt_heap]
  simp only [show l5.heap = [.table []] from rfl, List.set]
  have hset_eq : ({ decStateAt l5 s.length with heap := [.table [(bytes% "a", .int .i64 n)]] } : Parser) =
      decStateAt l_end s.length := by
    simp [decStateAt, hl0_str, hl5_str, l5, l_key, l_end]
  rw [hset_eq]

private theorem toml_expect_newline_eof (k : Nat) (l_end : Parser) :
    expect_newline (k + 1) (decStateAt l_end l_end.str.length) =
      .ok ((), decStateAt l_end l_end.str.length) := by
  unfold expect_newline skip_ws_comment skip_ws skip_comment acceptC
  have hce := decStateAt_current_char_eof l_end
  rw [m_bind, m_discard, m_bind, m_discard,
    toml_batch_false iswhitespace k (decStateAt l_end l_end.str.length) (Or.inl hce), exc_bind_ok]
  dsimp only
  rw [exc_bind_ok, m_bind, toml_acc_false (· == ch '#') (decStateAt l_end l_end.str.length) (Or.inl hce),
    exc_bind_ok]
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, m_pure, exc_bind_ok, m_bind, m_peek, hce,
    show (!(EOF == ch '\n' || EOF == ch '\r' || EOF == ch '#' || EOF == EOF)) = false by decide]

set_option maxRecDepth 32768 in
private theorem decimal_parse_pos (n : Nat) (hn0 : 0 < n) (hn : n ≤ 2 ^ 31) :
    rootValue (bytes% "a = " ++ digitsStr 10 n) (bytes% "a") = some (.int .i64 n) := by
  obtain ⟨d0, rest, hds, hd0_lo, hd0_hi⟩ := digitsStr10_head_pos n hn0
  have hlen10 : (d0 :: rest).length ≤ 10 := by
    rw [← hds]
    exact digitsStr10_length n 10 (by decide) (by omega)
  have hall_ds : ∀ b ∈ d0 :: rest, 48 ≤ b ∧ b ≤ 57 := by
    rw [← hds]; exact digitsStr10_all_digit n
  rw [hds]
  let s : Str := bytes% "a = " ++ d0 :: rest
  have hs_eq : s = 97 :: 32 :: 61 :: 32 :: d0 :: rest := rfl
  have hs_len : s.length = rest.length + 5 := by simp [s]
  have hascii : ∀ b ∈ s, b < 0x80 := by
    intro b hb
    rw [hs_eq] at hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | hr
    · decide
    · decide
    · decide
    · decide
    · omega
    · have := hall_ds b (List.mem_cons_of_mem _ hr); omega
  let l0 : Parser := decInitParser s
  let l_end : Parser :=
    { l0 with marker := 5, dotted_keys := [bytes% "a"], heap := [.table [(bytes% "a", .int .i64 n)]] }
  have hl0_str : l0.str = s := rfl
  have hl_end_str : l_end.str = s := rfl
  have hnew : Parser.new s true = .ok (decStateAt l0 0) := by
    unfold Parser.new
    simp only [m_run, eat_char, next_char, m_bind, m_map, m_get, m_getThe, m_set, m_modify,
      m_modifyGet, m_pure, exc_bind_ok, exc_map_ok]
    have hit1 : iterate s 1 = some (97 * 2 ^ 24, 2) := by
      unfold iterate cu; simp [hs_eq]; omega
    rw [hit1]
    simp only [m_bind, m_map, m_set, m_modify, m_modifyGet, m_pure, exc_bind_ok,
      exc_map_ok, show (EOF == rawOf 0xFEFF) = false by decide, Bool.false_eq_true, ↓reduceIte]
    simp [decStateAt, hs_eq, l0, decInitParser]
  have hc0 : (decStateAt l0 0).current_char = 97 * 2 ^ 24 := by
    rw [decStateAt_current_char l0 0 (by rw [hl0_str, hs_len]; omega)]; simp [hl0_str, hs_eq]
  have hfinal_state : tryparseState s true = .ok (decStateAt l_end s.length) := by
    unfold tryparseState
    rw [hnew]
    simp only [bind, Except.bind, m_run]
    rw [show s.length + 2 = rest.length + 7 by omega,
      show 4 * s.length + 16 = 4 * rest.length + 36 by omega]
    rw [tryparse_loop, m_bind, m_discard,
      toml_skip_ws_nl_false (rest.length + 6) (rest.length + 6) (decStateAt l0 0)
        (Or.inr (by rw [hc0]; decide)) (Or.inr (by rw [hc0]; decide)),
      exc_bind_ok]
    dsimp only
    rw [exc_bind_ok, m_bind, m_peek, exc_bind_ok]
    dsimp only
    rw [hc0, show (97 * 2 ^ 24 == EOF) = false by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold parse_toplevel
    rw [m_bind, m_bind]
    simp only [acceptC, toml_acc_false (· == ch '[') (decStateAt l0 0) (Or.inr (by rw [hc0]; decide)),
      exc_bind_ok, Bool.false_eq_true, ↓reduceIte, m_bind, m_get, m_getThe,
      decStateAt_active_table, show l0.active_table = 0 from rfl]
    rw [toml_parse_entry_pos n d0 rest hn hd0_lo hd0_hi hds hlen10 hall_ds hascii, exc_bind_ok]
    dsimp only
    have hnl := toml_expect_newline_eof (rest.length + 6) l_end
    rw [hl_end_str] at hnl
    rw [hnl, exc_bind_ok]
    dsimp only
    have hce : (decStateAt l_end s.length).current_char = EOF := by
      rw [← hl_end_str]; exact decStateAt_current_char_eof l_end
    rw [tryparse_loop, m_bind, m_discard,
      toml_skip_ws_nl_false (rest.length + 6) (rest.length + 6) (decStateAt l_end s.length)
        (Or.inl hce) (Or.inl hce),
      exc_bind_ok]
    dsimp only
    rw [exc_bind_ok, m_bind, m_peek, exc_bind_ok]
    dsimp only
    rw [hce]
    simp [m_pure, exc_map_ok]
  unfold rootValue
  rw [hfinal_state]
  simp [decStateAt_heap, l_end, List.getD, List.find?]

theorem DecimalInt64TypedReasonable_proven : DecimalInt64TypedReasonable := by
  intro n hr _
  have hle : n ≤ 2 ^ 31 := by
    unfold ReasonableInt at hr; omega
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · decide +kernel
  · exact decimal_parse_pos n hn0 hle

/-! Concrete tier refutations; all input strings have at most 29 bytes. -/

theorem TryparseNoTypeErrorReasonable_refuted : ¬ TryparseNoTypeErrorReasonable := by
  intro h
  exact h (bytes% "a = 1\n[[a.b]]") (by decide +kernel) tierTypeErrorWitness

theorem TryparseNoArgumentErrorReasonable_refuted : ¬ TryparseNoArgumentErrorReasonable := by
  intro h
  exact h (bytes% "a = 0o8") "invalid base digit" (by decide +kernel) tierArgumentErrorWitness

theorem BaseParserNoThrowReasonable_refuted : ¬ BaseParserNoThrowReasonable := by
  intro h
  obtain ⟨t, ht⟩ := h (bytes% "a = [1979-05-27, 1979-05-28]") (.errorException "unexpected type")
    (by decide +kernel) tierBaseDateArrayWitness
  cases ht

theorem InlineTableClosedReasonable_refuted : ¬ InlineTableClosedReasonable := by
  intro h
  have hh : rejected (bytes% "a = {}\n[[a.b]]") = true :=
    h (bytes% "a") (bytes% "b") (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hc : (false : Bool) = true := tierInlineTableWitness.symm.trans hh
  cases hc

theorem NoHexFloatReasonable_refuted : ¬ NoHexFloatReasonable := by
  intro h
  have hh : rejected (bytes% "a = 0x.5") = true :=
    h (bytes% "5") (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hc : (false : Bool) = true := tierHexFloatWitness.symm.trans hh
  cases hc

theorem DateTimeUnsignedReasonable_refuted : ¬ DateTimeUnsignedReasonable := by
  intro h
  have hh : rejected (bytes% "a = -200-01-01") = true :=
    h.1 45 50 48 48 (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) rfl rfl rfl
  have hc : (false : Bool) = true := tierSignedDateWitness.symm.trans hh
  cases hc

theorem NoTableOverwriteReasonable_refuted : ¬ NoTableOverwriteReasonable := by
  intro h
  have hh : rejected (bytes% "[a.b.c]\n[a]\nb = 1") = true :=
    h (bytes% "a") (bytes% "b") (bytes% "c") (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      49 (by decide) rfl
  have hc : (false : Bool) = true := tierTableOverwriteWitness.symm.trans hh
  cases hc

theorem SingleLineNoContinuationReasonable_refuted : ¬ SingleLineNoContinuationReasonable := by
  intro h
  have hh : rejected (bytes% "a = \"x\\\ny\"") = true :=
    h (bytes% "x") (bytes% "y") (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hc : (false : Bool) = true := tierSingleLineWitness.symm.trans hh
  cases hc

theorem ControlCharsRejectedReasonable_refuted : ¬ ControlCharsRejectedReasonable := by
  intro h
  have hh := h 1 (by decide) (Or.inl (by decide))
  have hc : (false : Bool) = true := tierControlByteWitness.symm.trans hh
  cases hc

theorem InvalidUtf8RejectedReasonable_refuted : ¬ InvalidUtf8RejectedReasonable := by
  intro h
  have hh := h 0xFF (by decide) (by decide) (by decide)
  have hc : (false : Bool) = true := tierInvalidUtf8Witness.symm.trans hh
  cases hc

theorem HexEscapeCodepointReasonable_refuted : ¬ HexEscapeCodepointReasonable := by
  intro h
  exact tierHexEscapeWitness (h 69 57 (by decide) (by decide) rfl rfl)

theorem MultilineQuotesBeforeDelimiterReasonable_refuted : ¬ MultilineQuotesBeforeDelimiterReasonable := by
  intro h
  exact tierMultilineQuotesWitness (h (bytes% "q") (by decide +kernel) (by decide +kernel))

theorem ContinuationTrailingWhitespaceReasonable_refuted : ¬ ContinuationTrailingWhitespaceReasonable := by
  intro h
  exact tierContinuationWitness (h 2 (by decide) (by decide))

theorem FloatUnderscoreExponentReasonable_refuted : ¬ FloatUnderscoreExponentReasonable := by
  intro h
  have hh := h 49 48 50 (by decide) (by decide) (by decide) ⟨by decide, by decide⟩ rfl rfl
  have hc : (false : Bool) = true := tierExponentWitness.symm.trans hh
  cases hc

theorem OctalAcceptanceMonotoneReasonable_refuted : ¬ OctalAcceptanceMonotoneReasonable := by
  intro h
  have hh := h (50 :: List.replicate 21 48) ((50 :: List.replicate 21 48) ++ [48])
    (by decide +kernel) (by decide +kernel) (by simp) (by simp)
    (by decide +kernel) (tierOctValAppendZeroMono _) tierOctalLargerWitness
  have hc : (false : Bool) = true := tierOctalSmallerWitness.symm.trans hh
  cases hc

theorem BomSkippedReasonable_refuted : ¬ BomSkippedReasonable := by
  intro h
  exact tierBomWitness (h (bytes% "a = 1") (by decide +kernel))

theorem OffsetDateTimeAcceptedReasonable_refuted : ¬ OffsetDateTimeAcceptedReasonable := by
  intro h
  have hh := h 45 48 55 48 48 (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr rfl) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ rfl
  have hc : (false : Bool) = true := tierOffsetDateTimeWitness.symm.trans hh
  cases hc

end ParserInputTiers

/-- Registry entries of this area. -/
def entries : List Entry := [
  { id := "toml-tryparse-typeerror", juliaFile := file,
    rprop := some ``JuliaLean.Toml.TryparseNoTypeErrorReasonable,
    rweaken := some ``JuliaLean.Toml.TryparseNoTypeErrorReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Toml.TryparseNoTypeErrorReasonable_refuted,
    juliaFns := ["TOML.tryparse", "Base.TOML.recurse_dict!", "Base.TOML.parse_array_table"],
    statement := "TOML.tryparse returns a table or a ParserError; it never throws TypeError.",
    source := "TOML.tryparse docstring, stdlib/TOML/src/TOML.jl:138-152: \"Return a ParserError upon failure.\"",
    status := .refuted, prop := ``TryparseNoTypeError, thm := some ``tryparseNoTypeError_refuted,
    issue := "none found (queries: TOML TypeError, TOML typeassert, tryparse TypeError, TOML tryparse throws)",
    notes := "a = 1 followed by [[a.b]]: recurse_dict! with check=false reaches d::TOMLDict on an Int64." },
  { id := "toml-tryparse-argumenterror", juliaFile := file,
    rprop := some ``JuliaLean.Toml.TryparseNoArgumentErrorReasonable,
    rweaken := some ``JuliaLean.Toml.TryparseNoArgumentErrorReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Toml.TryparseNoArgumentErrorReasonable_refuted,
    juliaFns := ["TOML.tryparse", "Base.TOML.parse_number_or_date_start", "Base.TOML.parse_int"],
    statement := "TOML.tryparse returns a table or a ParserError; it never throws ArgumentError.",
    source := "TOML.tryparse docstring, stdlib/TOML/src/TOML.jl:138-152.",
    status := .refuted, prop := ``TryparseNoArgumentError, thm := some ``tryparseNoArgumentError_refuted,
    issue := "none found (queries: TOML parser ArgumentError, TOML octal, TOML binary integer, TOML hex); toml-test invalid-hex-03 is marked broken in stdlib/TOML/test/toml_test.jl:166",
    notes := "a = 0o8: no octal digit after 0o, the decimal path calls Base.parse(Int64, \"0o8\")." },
  { id := "toml-base-parser-date-array", juliaFile := file,
    rprop := some ``JuliaLean.Toml.BaseParserNoThrowReasonable,
    rweaken := some ``JuliaLean.Toml.BaseParserNoThrowReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Toml.BaseParserNoThrowReasonable_refuted,
    juliaFns := ["Base.TOML.parse_array", "Base.TOML.tryparse(::Parser{nothing})"],
    statement := "Base's own TOML parser (Parser{nothing}, used by code loading) returns a table or a ParserError.",
    source := "base/toml/parser.jl:599-616 (tryparse returns ParserError on failure); arrays of dates are valid TOML.",
    status := .refuted, prop := ``BaseParserNoThrow, thm := some ``baseParserNoThrow_refuted,
    issue := "none found (queries: TOML unexpected type, TOML Dates nothing, TOML Parser nothing dates); related PR #63604",
    notes := "a = [1979-05-27, 1979-05-28] throws ErrorException(\"unexpected type\") on master and AssertionError on 1.13.2." },
  { id := "toml-array-table-in-inline-table", juliaFile := file,
    rprop := some ``JuliaLean.Toml.InlineTableClosedReasonable,
    rweaken := some ``JuliaLean.Toml.InlineTableClosedReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Toml.InlineTableClosedReasonable_refuted,
    juliaFns := ["Base.TOML.parse_array_table", "Base.TOML.recurse_dict!"],
    statement := "An array-of-tables header [[k.j]] under an inline table k is rejected.",
    source := "TOML v1.1.0, Inline Table: \"Keys and sub-tables cannot be added outside the braces.\"",
    status := .refuted, prop := ``InlineTableClosed, thm := some ``inlineTableClosed_refuted,
    issue := "none found (queries: TOML inline table immutable, TOML inline table array of tables, TOML inline)",
    notes := "a = {} followed by [[a.b]] is accepted and adds b to the inline table." },
  { id := "toml-hex-float-accepted", juliaFile := file,
    rprop := some ``JuliaLean.Toml.NoHexFloatReasonable,
    rweaken := some ``JuliaLean.Toml.NoHexFloatReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Toml.NoHexFloatReasonable_refuted,
    juliaFns := ["Base.TOML.parse_number_or_date_start", "Base.TOML.parse_float"],
    statement := "0x followed by a fractional part is rejected (TOML has no hexadecimal floats).",
    source := "TOML v1.1.0, Float.",
    status := .refuted, prop := ``NoHexFloat, thm := some ``noHexFloat_refuted,
    issue := "none found (queries: TOML hex float, TOML hexadecimal float, TOML hex)",
    notes := "a = 0x.5 gives 0.3125." },
  { id := "toml-signed-date-time", juliaFile := file,
    rprop := some ``JuliaLean.Toml.DateTimeUnsignedReasonable,
    rweaken := some ``JuliaLean.Toml.DateTimeUnsignedReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Toml.DateTimeUnsignedReasonable_refuted,
    juliaFns := ["Base.TOML.parse_datetime", "Base.TOML.parse_local_time"],
    statement := "A sign before a local date or time is rejected.",
    source := "TOML v1.1.0, Local Date / Local Time (RFC 3339 date-fullyear = 4DIGIT, time-hour = 2DIGIT); base/toml/parser.jl:1202,1279.",
    status := .refuted, prop := ``DateTimeUnsigned, thm := some ``dateTimeUnsigned_refuted,
    issue := "none found (queries: TOML negative year, TOML sign date, TOML date year); related #50030",
    notes := "a = -200-01-01 gives Date(-200, 1, 1); a = +1:30:00 gives Time(1, 30)." },
  { id := "toml-table-overwritten-by-value", juliaFile := file,
    rprop := some ``JuliaLean.Toml.NoTableOverwriteReasonable,
    rweaken := some ``JuliaLean.Toml.NoTableOverwriteReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Toml.NoTableOverwriteReasonable_refuted,
    juliaFns := ["Base.TOML.parse_entry", "Base.TOML.check_allowed_add_key"],
    statement := "After [a.b.c] and [a], the assignment b = n is rejected (b is already a table).",
    source := "TOML v1.1.0, Keys: \"Defining a key multiple times is invalid.\"",
    status := .refuted, prop := ``NoTableOverwrite, thm := some ``noTableOverwrite_refuted,
    issue := "none found (queries: TOML redefine table, TOML duplicate key, TOML overwrite table)",
    notes := "The value silently replaces the table a.b and everything under [a.b.c]." },
  { id := "toml-single-line-continuation", juliaFile := file,
    rprop := some ``JuliaLean.Toml.SingleLineNoContinuationReasonable,
    rweaken := some ``JuliaLean.Toml.SingleLineNoContinuationReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Toml.SingleLineNoContinuationReasonable_refuted,
    juliaFns := ["Base.TOML.parse_string_continue"],
    statement := "A backslash-newline inside a single-line basic string is rejected.",
    source := "TOML v1.1.0, String (line-ending backslash only in multi-line basic strings).",
    status := .refuted, prop := ``SingleLineNoContinuation, thm := some ``singleLineNoContinuation_refuted,
    issue := "none found (queries: TOML line continuation, TOML backslash, TOML escape)",
    notes := "a = \"x\\<newline>y\" gives \"xy\"." },
  { id := "toml-control-chars-accepted", juliaFile := file,
    rprop := some ``JuliaLean.Toml.ControlCharsRejectedReasonable,
    rweaken := some ``JuliaLean.Toml.ControlCharsRejectedReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Toml.ControlCharsRejectedReasonable_refuted,
    juliaFns := ["Base.TOML.parse_string_continue", "Base.TOML.skip_comment"],
    statement := "A control character other than tab inside a basic string is rejected.",
    source := "TOML v1.1.0, String and Comment.",
    status := .refuted, prop := ``ControlCharsRejected, thm := some ``controlCharsRejected_refuted,
    issue := "none found (queries: TOML control character, TOML invalid); invalid/control/* marked broken in stdlib/TOML/test/toml_test.jl:137-164",
    notes := "a = \"x\\x01y\" is accepted; also DEL, NUL in comments, bare CR." },
  { id := "toml-invalid-utf8-accepted", juliaFile := file,
    rprop := some ``JuliaLean.Toml.InvalidUtf8RejectedReasonable,
    rweaken := some ``JuliaLean.Toml.InvalidUtf8RejectedReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Toml.InvalidUtf8RejectedReasonable_refuted,
    juliaFns := ["Base.TOML.parse_string_continue", "Base.TOML.skip_comment"],
    statement := "A document containing a byte 0xF8-0xFF (never valid UTF-8) inside a string is rejected.",
    source := "TOML v1.1.0, Preliminaries: a TOML file must be valid UTF-8.",
    status := .refuted, prop := ``InvalidUtf8Rejected, thm := some ``invalidUtf8Rejected_refuted,
    issue := "none found (queries: TOML UTF-8, TOML encoding); invalid/encoding/* marked broken in stdlib/TOML/test/toml_test.jl:165-171",
    notes := "a = \"\\xff\" returns the invalid String \"\\xff\"." },
  { id := "toml-hex-escape-byte", juliaFile := file,
    rprop := some ``JuliaLean.Toml.HexEscapeCodepointReasonable,
    rweaken := some ``JuliaLean.Toml.HexEscapeCodepointReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Toml.HexEscapeCodepointReasonable_refuted,
    juliaFns := ["Base.TOML.parse_string_continue", "Base.TOML.take_chunks"],
    statement := "The escape \\xHH denotes the character U+00HH.",
    source := "TOML v1.1.0, String: \\xHH - unicode (U+00HH).",
    status := .refuted, prop := ``HexEscapeCodepoint, thm := some ``hexEscapeCodepoint_refuted,
    issue := "none found (queries: TOML \\x escape, TOML escape, TOML UTF-8); valid/string/hex-escape.toml marked broken in stdlib/TOML/test/toml_test.jl:88",
    notes := "\"\\xE9\" gives the one-byte invalid String \"\\xe9\" (unescape_string writes a raw byte)." },
  { id := "toml-multiline-quotes", juliaFile := file,
    rprop := some ``JuliaLean.Toml.MultilineQuotesBeforeDelimiterReasonable,
    rweaken := some ``JuliaLean.Toml.MultilineQuotesBeforeDelimiterReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Toml.MultilineQuotesBeforeDelimiterReasonable_refuted,
    juliaFns := ["Base.TOML.parse_string_continue"],
    statement := "One or two quotes just inside the closing delimiter of a multi-line string are content.",
    source := "TOML v1.1.0, String.",
    status := .refuted, prop := ``MultilineQuotesBeforeDelimiter, thm := some ``multilineQuotesBeforeDelimiter_refuted,
    issue := "none found (queries: TOML multiline string, TOML multiline quotes); valid/string/multiline-quotes.toml marked broken in stdlib/TOML/test/toml_test.jl:90",
    notes := "a = \"\"\"\"q\"\"\"\" gives ErrExpectedNewLineKeyValue." },
  { id := "toml-continuation-trailing-space", juliaFile := file,
    rprop := some ``JuliaLean.Toml.ContinuationTrailingWhitespaceReasonable,
    rweaken := some ``JuliaLean.Toml.ContinuationTrailingWhitespaceReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Toml.ContinuationTrailingWhitespaceReasonable_refuted,
    juliaFns := ["Base.TOML.parse_string_continue"],
    statement := "A line-ending backslash followed by spaces and a newline trims them.",
    source := "TOML v1.1.0, String: \"When the last non-whitespace character on a line is an unescaped \\, it will be trimmed along with all whitespace\".",
    status := .refuted, prop := ``ContinuationTrailingWhitespace, thm := some ``continuationTrailingWhitespace_refuted,
    issue := "none found (queries: TOML line continuation, TOML backslash); valid/string/ends-in-whitespace-escape.toml marked broken in stdlib/TOML/test/toml_test.jl:87",
    notes := "Gives ErrInvalidEscapeCharacter." },
  { id := "toml-float-underscore-exponent", juliaFile := file,
    rprop := some ``JuliaLean.Toml.FloatUnderscoreExponentReasonable,
    rweaken := some ``JuliaLean.Toml.FloatUnderscoreExponentReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Toml.FloatUnderscoreExponentReasonable_refuted,
    juliaFns := ["Base.TOML.parse_number_or_date_start", "Base.TOML.parse_float"],
    statement := "A float with an underscore between mantissa digits and an exponent is accepted.",
    source := "TOML v1.1.0, Float: underscores between digits are allowed.",
    status := .refuted, prop := ``FloatUnderscoreExponent, thm := some ``floatUnderscoreExponent_refuted,
    issue := "none found (queries: TOML float underscore, TOML exponent, TOML underscore, TOML float)",
    notes := "a = 1_0e2 and 6.022_140_76e23 give ErrGenericValueError: the exponent's underscore flag overwrites the mantissa's." },
  { id := "toml-octal-overflow-length", juliaFile := file,
    rprop := some ``JuliaLean.Toml.OctalAcceptanceMonotoneReasonable,
    rweaken := some ``JuliaLean.Toml.OctalAcceptanceMonotoneReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Toml.OctalAcceptanceMonotoneReasonable_refuted,
    juliaFns := ["Base.TOML.parse_oct"],
    statement := "If an octal literal is accepted, every smaller octal literal is accepted.",
    source := "Invariant of the UInt64/UInt128/BigInt widening, base/toml/parser.jl:1140-1162.",
    status := .refuted, prop := ``OctalAcceptanceMonotone, thm := some ``octalAcceptanceMonotone_refuted,
    issue := "none found (queries: TOML octal, TOML overflow, TOML integer); related PR #47903",
    notes := "0o2000000000000000000000 (2^64) gives ErrOverflowError, 0o20000000000000000000000 (2^67) parses." },
  { id := "toml-bom-not-skipped", juliaFile := file,
    rprop := some ``JuliaLean.Toml.BomSkippedReasonable,
    rweaken := some ``JuliaLean.Toml.BomSkippedReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Toml.BomSkippedReasonable_refuted,
    juliaFns := ["Base.TOML.startup"],
    statement := "A leading UTF-8 byte order mark does not change the parse.",
    source := "Invariant stated by base/toml/parser.jl:168-174 (\"# Skip BOM\").",
    status := .refuted, prop := ``BomSkipped, thm := some ``bomSkipped_refuted,
    issue := "none found (queries: TOML BOM, TOML byte order mark)",
    notes := "startup compares the initial EOF_CHAR, not the first character, with U+FEFF." },
  { id := "toml-offset-datetime-rejected", juliaFile := file,
    rprop := some ``JuliaLean.Toml.OffsetDateTimeAcceptedReasonable,
    rweaken := some ``JuliaLean.Toml.OffsetDateTimeAcceptedReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Toml.OffsetDateTimeAcceptedReasonable_refuted,
    juliaFns := ["Base.TOML.parse_datetime", "TOML.parse"],
    statement := "An offset date-time with a numeric offset (+HH:MM or -HH:MM) is accepted.",
    source := "TOML v1.1.0, Offset Date-Time; stdlib/TOML/src/TOML.jl:4 claims TOML v1.1 support.",
    status := .refuted, prop := ``OffsetDateTimeAccepted, thm := some ``offsetDateTimeAccepted_refuted,
    issue := "none found (queries: TOML offset, TOML timezone, TOML time zone, TOML datetime offset); known failures in stdlib/TOML/test/toml_test.jl:73-91",
    notes := "Deliberate (Dates.DateTime has no zone) but undocumented; Z is accepted and dropped. Reported as a documentation issue." },
  { id := "toml-int64-parsed-as-int128", juliaFile := file,
    rprop := some ``JuliaLean.Toml.DecimalInt64TypedReasonable,
    rweaken := some ``JuliaLean.Toml.DecimalInt64TypedReasonable_weaken,
    rstatus := .proven,
    rthm := some ``JuliaLean.Toml.DecimalInt64TypedReasonable_proven,
    juliaFns := ["Base.TOML.parse_integer", "TOML.parse"],
    statement := "A non-negative decimal integer below 2^63 is parsed as an Int64 with its value.",
    source := "PR #47903 convention: \"all numbers below UInt64 and Int64 are parsed as UInt64 or Int64 for compatibility\".",
    status := .refuted, prop := ``DecimalInt64Typed, thm := some ``decimalInt64Typed_refuted,
    issue := "none found (queries: TOML Int128, TOML integer type, TOML large integer, TOML BigInt); related PR #47903",
    notes := "1700000000000000000 (18+ characters) is returned as Int128." },
  { id := "toml-bare-key-charset", juliaFile := file,
    juliaFns := ["Base.TOML._parse_key", "Base.TOML.isvalid_barekey_char"],
    statement := "For every byte c, the document `c = 1` defines the key c exactly when c is in A-Za-z0-9_-.",
    source := "TOML v1.1.0, Keys: \"Bare keys may only contain ASCII letters, ASCII digits, underscores, and dashes\".",
    status := .proven, prop := ``BareKeyCharset, thm := some ``bareKeyCharset },
  { id := "toml-escape-table", juliaFile := file,
    juliaFns := ["Base.TOML.parse_string_continue", "Base.unescape_string"],
    statement := "For every printable ASCII c, the basic string \"\\c\" is the escaped character for b t n f r e \" \\ and a ParserError otherwise.",
    source := "TOML v1.1.0, String (escape table; other escapes are reserved and should produce an error).",
    status := .proven, prop := ``EscapeTable, thm := some ``escapeTable },
  { id := "toml-duplicate-keys", juliaFile := file,
    juliaFns := ["Base.TOML.parse_entry", "Base.TOML.recurse_dict!", "Base.TOML.check_allowed_add_key"],
    statement := "Over ten key spellings (bare, quoted, literal, dotted), k1 = 1 followed by k2 = 2 is rejected exactly when one key path is a prefix of the other.",
    source := "TOML v1.1.0, Keys: \"Defining a key multiple times is invalid\"; bare and quoted keys are equivalent.",
    status := .proven, prop := ``DuplicateKeys, thm := some ``duplicateKeys },
  { id := "toml-table-headers", juliaFile := file,
    juliaFns := ["Base.TOML.parse_table", "Base.TOML.parse_array_table"],
    statement := "Over seven header keys, [p] then [q] is rejected exactly when p = q, and [[p]] then [[q]] exactly when q is a proper prefix of p.",
    source := "TOML v1.1.0, Table (\"you cannot define a table more than once\") and Array of Tables (redefining a table as an array is an error).",
    status := .proven, prop := ``TableHeaders, thm := some ``tableHeaders },
  { id := "toml-local-date-valid", juliaFile := file,
    juliaFns := ["Base.TOML.parse_datetime", "Base.TOML.try_return_date"],
    statement := "TOML.tryparse accepts the local date Y-MM-DD (MM 01-12, DD 01-31) exactly when it is a calendar day, for Y in 2023, 2024, 1900, 2000.",
    source := "TOML v1.1.0, Local Date (RFC 3339 date-mday ranges by month and year).",
    status := .proven, prop := ``LocalDateValid, thm := some ``localDateValid },
  { id := "toml-small-integer-literals", juliaFile := file,
    juliaFns := ["Base.TOML.parse_number_or_date_start", "Base.TOML.parse_integer", "Base.TOML.parse_hex", "Base.TOML.parse_oct", "Base.TOML.parse_bin"],
    statement := "For n < 256, n, -n, 0x/0o/0b followed by n's digits parse to n (or -n) as Int64 (decimal) or UInt64 (prefixed).",
    source := "TOML v1.1.0, Integer; type convention of PR #47903.",
    status := .proven, prop := ``SmallIntegerLiterals, thm := some ``smallIntegerLiterals }
]

end JuliaLean.Toml
