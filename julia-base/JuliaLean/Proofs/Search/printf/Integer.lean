import JuliaLean.Proofs.Search.printf.DigitLemmas
import JuliaLean.Reasonable
import JuliaLean.Proofs.stdlib.Printf.src.Printf.proofs

namespace JuliaLean.Proofs.Search.printf

open JuliaLean JuliaLean.Printf JuliaLean.Registry
open JuliaLean.Reasonable

/-- `d` and `i` both denote signed decimal conversion (Printf.jl:14,386-462).
All integer values, flags, field sizes, and buffer states are quantified. -/
def DecimalAliases : Prop :=
  ∀ (s : Spec) (v : IntegerValue) (st : St),
    fmtInt {s with conv := cd} v st = fmtInt {s with conv := ci} v st

/-- Positional decoding recovers the argument on every successful plain integer
conversion, for every supported radix and every modelled integer carrier.
Source: Printf.jl:68-77,386-462,954-957 (C printf integer conversion). -/
def IntegerExact : Prop :=
  ∀ (c : Nat), c ∈ integerConversions → ∀ (v : IntegerValue) (out : Bytes),
    renderSpec {conv := c} (.int v) = .ok out →
      readInteger (integerRadix c) out = some v.value

/-- Successful unpadded plain output contains no unnecessary leading zero.
Source: Printf.jl:386-462; integer precision defaults to one printed digit. -/
def IntegerCanonical : Prop :=
  ∀ (c : Nat), c ∈ integerConversions → ∀ (v : IntegerValue) (out : Bytes),
    renderSpec {conv := c} (.int v) = .ok out →
    let magnitude := if out.head? = some 45 then out.drop 1 else out
    magnitude.length > 1 → magnitude.head? ≠ some 48

/-- Field width specifies a minimum, even when precision already exceeds it.
Left justification adds exactly the missing spaces to the right.
Source: Printf.jl:68-77,407-410,456-461; C printf width and precision rules. -/
def IntegerLeftWidth : Prop :=
  ∀ (s : Spec) (v : IntegerValue) (body : Bytes),
    s.conv ∈ integerConversions →
    s.leftalign = true → s.zero = false →
    0 ≤ s.width.val → 0 ≤ s.precision.val →
    s.dynamicWidth = false → s.dynamicPrecision = false →
    renderSpec {s with width := ix 0} (.int v) = .ok body →
    renderSpec s (.int v) =
      .ok (body ++ List.replicate (s.width.val - (body.length : Int)).toNat 32)

/-- Explicit zero integer precision and a zero value produce no digits.
Source: Printf.jl:68-77,954-989; referenced C printf integer precision rule.
An omitted precision is intentionally a different format string. -/
def IntegerZeroPrecision : Prop :=
  ∀ (c : String), c ∈ ["d", "i", "u", "x", "X", "o"] →
    sprintf ("%.0" ++ c) [.int (.big 0)] = .ok []

/-- An explicit integer precision overrides the zero flag, including precision
zero. Source: Printf.jl:68-77,241-255,297-311 and C printf flag rules. -/
def IntegerPrecisionOverridesZero : Prop :=
  ∀ (w : I) (v : IntegerValue), 0 ≤ w.val →
    sprintf "%0*.0d" [.int (.bits .i64 w), .int v] =
    sprintf "%*.0d" [.int (.bits .i64 w), .int v]

/-- The hexadecimal alternate-form prefix is only added for nonzero values.
Source: Printf.jl:68-77,954-989 and C printf alternate-form rule. -/
def HexZeroPrefix : Prop :=
  ∀ (v : IntegerValue), v.value = 0 →
    sprintf "%#x" [.int v] = sprintf "%x" [.int v]

/-- Octal alternate form increases precision only if a leading zero is missing.
Once precision already pads a nonnegative integer, adding the flag is inert.
Source: Printf.jl:68-77,954-989 and C printf alternate-form rule. -/
def OctalPrecisionPrefix : Prop :=
  ∀ (p : I) (v : IntegerValue) (body : Bytes),
    0 ≤ v.value →
    sprintf "%o" [.int v] = .ok body →
    (body.length : Int) < p.val →
    sprintf "%#.*o" [.int (.bits .i64 p), .int v] =
    sprintf "%.*o" [.int (.bits .i64 p), .int v]

/-- Plus wins over a space sign for every integer, including negative values.
Source: Printf.jl:412-417 (the explicit sign-precedence comment). -/
def IntegerSignPrecedence : Prop :=
  ∀ (s : Spec) (v : IntegerValue) (st : St),
    fmtInt {s with plus := true, space := true} v st =
    fmtInt {s with plus := true, space := false} v st

/-- Successful integer formatting with public parser flags meets the requested
minimum width. Positive precision disables zero padding (Printf.jl:244-246,
305-306); zero precision does not disable it. -/
def IntegerWidthMinimum : Prop :=
  ∀ (s : Spec) (v : IntegerValue) (out : Bytes),
    s.conv ∈ integerConversions → 0 ≤ s.width.val →
    (0 < s.precision.val → s.zero = false) →
    renderSpec s (.int v) = .ok out → s.width.val.toNat ≤ out.length

/-- Every fixed-width integer carrier has a successful plain conversion.
This statement covers all ten types, rather than just the searched samples.
Source: Printf.jl:386-462,874-921. -/
def BitIntegerTotal : Prop :=
  ∀ (t : IntTy) (v : JInt t) (c : Nat), c ∈ integerConversions →
    ∃ out, renderSpec {conv := c} (.int (.bits t v)) = .ok out

/-- Every machine integer is recovered exactly from successful plain output.
This specialization covers every value of all ten fixed-width integer types. -/
def BitIntegerExact : Prop :=
  ∀ (t : IntTy) (v : JInt t) (c : Nat), c ∈ integerConversions →
    ∀ (out : Bytes), renderSpec {conv := c} (.int (.bits t v)) = .ok out →
      readInteger (integerRadix c) out = some v.val

/-- Every machine integer has canonical plain digits without redundant leading zeroes. -/
def BitIntegerCanonical : Prop :=
  ∀ (t : IntTy) (v : JInt t) (c : Nat), c ∈ integerConversions →
    ∀ (out : Bytes), renderSpec {conv := c} (.int (.bits t v)) = .ok out →
      let magnitude := if out.head? = some 45 then out.drop 1 else out
      magnitude.length > 1 → magnitude.head? ≠ some 48

/-- All flag, buffer and integer choices are retained in this equivalence. -/
theorem decimalAliases_proven : DecimalAliases := by
  intro s v st
  simp [fmtInt, base, cd, ci, co, cx, cX]

/-- The sign-precedence law is independent of the input magnitude and buffer. -/
theorem integerSignPrecedence_proven : IntegerSignPrecedence := by
  intro s v st
  simp [fmtInt]

/-- Concrete witness for the general zero-precision contract. -/
theorem integerZeroPrecision_refuted : ¬ IntegerZeroPrecision := by
  intro h
  have observed : sprintf "%.0d" [.int (.big 0)] ≠ .ok [] := by decide +kernel
  exact observed (h "d" (by simp))

/-- Explicit precision zero still leaves the model's zero flag active. -/
theorem integerPrecisionOverridesZero_refuted : ¬ IntegerPrecisionOverridesZero := by
  intro h
  have observed :
      sprintf "%0*.0d" [.int (.bits .i64 (ix 5)), .int (.big 1)] ≠
      sprintf "%*.0d" [.int (.bits .i64 (ix 5)), .int (.big 1)] := by decide +kernel
  exact observed (h (ix 5) (.big 1) (by decide +kernel))

/-- A zero argument receives the hexadecimal prefix in the model. -/
theorem hexZeroPrefix_refuted : ¬ HexZeroPrefix := by
  intro h
  have observed : sprintf "%#x" [.int (.big 0)] ≠ sprintf "%x" [.int (.big 0)] := by
    decide +kernel
  exact observed (h (.big 0) rfl)

/-- Explicit octal precision and alternate form both insert a zero. -/
theorem octalPrecisionPrefix_refuted : ¬ OctalPrecisionPrefix := by
  intro h
  have body : sprintf "%o" [.int (.big 1)] = .ok [49] := by decide +kernel
  have observed :
      sprintf "%#.*o" [.int (.bits .i64 (ix 3)), .int (.big 1)] ≠
      sprintf "%.*o" [.int (.bits .i64 (ix 3)), .int (.big 1)] := by decide +kernel
  exact observed (h (ix 3) (.big 1) [49] (by decide +kernel) body (by decide +kernel))

/-- Fixed-size checks used by the finite search; not substitutes for contracts. -/
def leftWidthCase (v : IntegerValue) (w p : Int) : Bool :=
  let s : Spec := {conv := cd, leftalign := true, width := ix w, precision := ix p}
  match renderSpec {s with width := ix 0} (.int v) with
  | .error _ => false
  | .ok body => outputEq (renderSpec s (.int v))
      (.ok (body ++ List.replicate (w - (body.length : Int)).toNat 32))

def exactIntegerCase (t : IntTy) (n : Int) (c : Nat) : Bool :=
  let v : IntegerValue := .bits t (JInt.wrap t n)
  match renderSpec {conv := c} (.int v) with
  | .error _ => false
  | .ok out => decide (readInteger (integerRadix c) out = some v.value)

private def reasonableSpec (s : Spec) : Prop :=
  ReasonableInt (s.conv : Int) ∧
    ReasonableJInt s.width ∧ ReasonableJInt s.precision

private theorem bitIntegerExact_of_integerExact
    (h : IntegerExact) : BitIntegerExact := by
  intro t v c hc out hout
  apply h c hc (.bits t v) out hout

private theorem bitIntegerCanonical_of_integerCanonical
    (h : IntegerCanonical) : BitIntegerCanonical := by
  intro t v c hc out hout
  apply h c hc (.bits t v) out hout

private theorem clipped_left_padding (n extra width precision : Int)
    (hn : 0 ≤ n) :
    (width - (if n + extra < width ∧ 0 < precision then
      n + extra + min (max 0 (precision - n)) (width - (n + extra))
      else n + extra)).toNat =
    (width - (n + extra + max 0 (precision - n))).toNat := by
  by_cases ha : n + extra < width
  · by_cases hp : 0 < precision
    · simp only [ha, hp, and_self, ite_true]
      rw [Int.min_def]
      split
      · rfl
      · omega
    · have hm : max 0 (precision - n) = 0 := by
        rw [Int.max_def]
        split <;> omega
      simp [ha, hp, hm]
  · have hk : 0 ≤ max 0 (precision - n) := by
      rw [Int.max_def]
      split <;> omega
    have hl : (width - (n + extra)).toNat = 0 := by omega
    have hr : (width - (n + extra + max 0 (precision - n))).toNat = 0 := by omega
    simp only [ha, false_and, ite_false, hl, hr]

def BitIntegerExactReasonable : Prop :=
  ∀ (t : IntTy) (v : JInt t) (c : Nat),
    ReasonableJInt v → ReasonableInt (c : Int) →
    c ∈ integerConversions → ∀ (out : Bytes),
    renderSpec {conv := c} (.int (.bits t v)) = .ok out →
      readInteger (integerRadix c) out = some v.val

theorem BitIntegerExactReasonable_weaken :
    BitIntegerExact → BitIntegerExactReasonable := by
  intro h t v c _ _ hc out hout
  apply h t v c hc out hout

def BitIntegerCanonicalReasonable : Prop :=
  ∀ (t : IntTy) (v : JInt t) (c : Nat),
    ReasonableJInt v → ReasonableInt (c : Int) →
    c ∈ integerConversions → ∀ (out : Bytes),
    renderSpec {conv := c} (.int (.bits t v)) = .ok out →
      let magnitude := if out.head? = some 45 then out.drop 1 else out
      magnitude.length > 1 → magnitude.head? ≠ some 48

theorem BitIntegerCanonicalReasonable_weaken :
    BitIntegerCanonical → BitIntegerCanonicalReasonable := by
  intro h t v c _ _ hc out hout
  apply h t v c hc out hout

def IntegerExactReasonable : Prop :=
  ∀ (c : Nat), ReasonableInt (c : Int) → c ∈ integerConversions →
    ∀ (v : IntegerValue) (out : Bytes),
    ReasonableInt v.value →
    renderSpec {conv := c} (.int v) = .ok out →
      readInteger (integerRadix c) out = some v.value

theorem IntegerExactReasonable_weaken :
    IntegerExact → IntegerExactReasonable := by
  intro h c _ hc v out _ hout
  apply h c hc v out hout

def IntegerCanonicalReasonable : Prop :=
  ∀ (c : Nat), ReasonableInt (c : Int) → c ∈ integerConversions →
    ∀ (v : IntegerValue) (out : Bytes),
    ReasonableInt v.value →
    renderSpec {conv := c} (.int v) = .ok out →
    let magnitude := if out.head? = some 45 then out.drop 1 else out
    magnitude.length > 1 → magnitude.head? ≠ some 48

theorem IntegerCanonicalReasonable_weaken :
    IntegerCanonical → IntegerCanonicalReasonable := by
  intro h c _ hc v out _ hout
  apply h c hc v out hout

def IntegerPrecisionOverridesZeroReasonable : Prop :=
  ∀ (w : I) (v : IntegerValue), ReasonableJInt w → ReasonableInt v.value → 0 ≤ w.val →
    sprintf "%0*.0d" [.int (.bits .i64 w), .int v] =
    sprintf "%*.0d" [.int (.bits .i64 w), .int v]

theorem IntegerPrecisionOverridesZeroReasonable_weaken :
    IntegerPrecisionOverridesZero → IntegerPrecisionOverridesZeroReasonable :=
  fun h w v _ _ => h w v

theorem IntegerPrecisionOverridesZeroReasonable_refuted : ¬ IntegerPrecisionOverridesZeroReasonable := by
  intro h
  have observed :
      sprintf "%0*.0d" [.int (.bits .i64 (ix 5)), .int (.big 1)] ≠
      sprintf "%*.0d" [.int (.bits .i64 (ix 5)), .int (.big 1)] := by decide +kernel
  exact observed (h (ix 5) (.big 1) (by decide) (by decide) (by decide))

def OctalPrecisionPrefixReasonable : Prop :=
  ∀ (p : I) (v : IntegerValue) (body : Bytes),
    ReasonableJInt p → ReasonableInt v.value → 0 ≤ v.value →
    sprintf "%o" [.int v] = .ok body → (body.length : Int) < p.val →
    sprintf "%#.*o" [.int (.bits .i64 p), .int v] =
    sprintf "%.*o" [.int (.bits .i64 p), .int v]

theorem OctalPrecisionPrefixReasonable_weaken :
    OctalPrecisionPrefix → OctalPrecisionPrefixReasonable :=
  fun h p v body _ _ => h p v body

theorem OctalPrecisionPrefixReasonable_refuted : ¬ OctalPrecisionPrefixReasonable := by
  intro h
  have observed :
      sprintf "%#.*o" [.int (.bits .i64 (ix 3)), .int (.big 1)] ≠
      sprintf "%.*o" [.int (.bits .i64 (ix 3)), .int (.big 1)] := by decide +kernel
  exact observed (h (ix 3) (.big 1) [49] (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide))

def IntegerLeftWidthReasonable : Prop :=
  ∀ (s : Spec) (v : IntegerValue) (body : Bytes),
    reasonableSpec s → ReasonableInt v.value →
    s.conv ∈ integerConversions →
    s.leftalign = true → s.zero = false →
    0 ≤ s.width.val → 0 ≤ s.precision.val →
    s.dynamicWidth = false → s.dynamicPrecision = false →
    renderSpec {s with width := ix 0} (.int v) = .ok body →
    renderSpec s (.int v) =
      .ok (body ++ List.replicate (s.width.val - (body.length : Int)).toNat 32)

theorem IntegerLeftWidthReasonable_weaken :
    IntegerLeftWidth → IntegerLeftWidthReasonable := by
  intro h s v body _ _ hc hl hz hw hp hdw hdp hb
  apply h s v body hc hl hz hw hp hdw hdp hb

def IntegerWidthMinimumReasonable : Prop :=
  ∀ (s : Spec) (v : IntegerValue) (out : Bytes),
    reasonableSpec s → ReasonableInt v.value →
    s.conv ∈ integerConversions → 0 ≤ s.width.val →
    (0 < s.precision.val → s.zero = false) →
    renderSpec s (.int v) = .ok out → s.width.val.toNat ≤ out.length

theorem IntegerWidthMinimumReasonable_weaken :
    IntegerWidthMinimum → IntegerWidthMinimumReasonable := by
  intro h s v out _ _ hc hw hz hout
  apply h s v out hc hw hz hout

def BitIntegerTotalReasonable : Prop :=
  ∀ (t : IntTy) (v : JInt t) (c : Nat),
    ReasonableJInt v → ReasonableInt (c : Int) → c ∈ integerConversions →
    ∃ out, renderSpec {conv := c} (.int (.bits t v)) = .ok out

theorem BitIntegerTotalReasonable_weaken :
    BitIntegerTotal → BitIntegerTotalReasonable := by
  intro h t v c _ _ hc
  apply h t v c hc

private theorem integer_dispatch {c : Nat} (h : c ∈ integerConversions) :
    isChars c = false ∧ isStrings c = false ∧ isInts c = true ∧
    base c = integerRadix c ∧ 2 ≤ base c ∧ base c ≤ 16 := by
  simp [integerConversions] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem ix_inRange (n : Int)
    (h : -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807) :
    (ix n).val = n := by
  change wrapInt .i64 n = n
  exact wrapInt_of_inRange .i64 n h

private theorem cadd_inRange (a b : I)
    (h : -9223372036854775808 ≤ a.val + b.val ∧
      a.val + b.val ≤ 9223372036854775807) :
    cadd a b = .ok (ix (a.val + b.val)) := by
  exact if_pos h

private theorem zero_add_checked (x : I) : cadd (ix 0) x = .ok x := by
  rw [cadd_inRange _ _ (by
    change _ ≤ 0 + x.val ∧ 0 + x.val ≤ _
    simp only [Int.zero_add]
    exact x.property)]
  congr 1
  apply Subtype.ext
  change wrapInt .i64 (0 + x.val) = x.val
  simpa only [Int.zero_add] using wrapInt_of_inRange .i64 x.val x.property

private theorem put_empty (st : St) (h : st.out.length ≤ st.cap) :
    put true [] st = .ok st := by
  cases st
  simpa [put] using h

private theorem render_static_int (s : Spec) (v : IntegerValue)
    (hc : s.conv ∈ integerConversions)
    (hw : s.dynamicWidth = false) (hp : s.dynamicPrecision = false) :
    renderSpec s (.int v) = (do
      let cap ← plengthArg s (.int v)
      if cap.val < 0 then .error (.julia (.inexactError "convert")) else
      let st ← fmtInt s v ⟨[], cap.val.toNat⟩
      let st ← put true [] st
      pure st.out) := by
  rcases s with ⟨c, left, plus, space, zero, hash, w, p, dw, dp⟩
  dsimp at hw hp hc
  subst dw
  subst dp
  obtain ⟨hchar, hstr, hint, _⟩ := integer_dispatch hc
  let s : Spec := ⟨c, left, plus, space, zero, hash, w, p, false, false⟩
  have hr (args : List Arg) : rmdynamic s args = .ok (s, args) := rfl
  have hf (st : St) : fmtArg s (.int v) st = fmtInt s v st := by
    unfold fmtArg
    change (if isChars c then _ else _) = _
    simp [hchar, hstr, hint, s]
  change (Printf.format ⟨[[], []], [s], 1⟩ [.int v]) = _
  simp [format, computelen, computelen.go, formatLoop, litBytes, hr, hf,
    zero_add_checked, result_bind_ok, Except.bind, Except.pure]
  cases hcap : plengthArg s (.int v) with
  | error e => rfl
  | ok cap =>
    by_cases hn : cap.val < 0
    · rfl
    · simp [hn, put_empty ⟨[], cap.val.toNat⟩ (Nat.zero_le _), result_bind_ok, show
        (⟨c, left, plus, space, zero, hash, w, p, false, false⟩ : Spec) = s from rfl]
      cases fmtInt s v ⟨[], cap.val.toNat⟩ <;> rfl

private theorem render_plain_small (c : Nat) (v : IntegerValue)
    (hc : c ∈ integerConversions) (hn : ndigits (base c) v.value.natAbs ≤ 128) :
    renderSpec {conv := c} (.int v) =
      .ok ((if v.value < 0 then [45] else []) ++
        digits (base c) (c != cx) v.value.natAbs) := by
  obtain ⟨hchar, hstr, hint, _⟩ := integer_dispatch hc
  rw [render_static_int _ _ hc rfl rfl]
  let n := ndigits (base c) v.value.natAbs
  have hv : (ix (n : Int)).val = n := ix_inRange _ (by change n ≤ 128 at hn; omega)
  have hv5 : (ix ((n : Int) + 5)).val = (n : Int) + 5 :=
    ix_inRange _ (by change n ≤ 128 at hn; omega)
  have hp : plengthArg {conv := c} (.int v) = .ok (ix ((n : Int) + 5)) := by
    simp only [plengthArg, hchar, hstr, hint, Bool.false_eq_true, ↓reduceIte]
    rw [zero_add_checked, result_bind_ok, cadd_inRange]
    · change (.ok (imax (ix 0) (ix ((ix (n : Int)).val + 5))) : Result I) =
          .ok (ix ((n : Int) + 5))
      simp [hv, imax, hv5, show (ix 0).val = 0 by rfl,
        show (0 : Int) < (n : Int) + 5 by omega]
    · change -9223372036854775808 ≤ (ix (n : Int)).val + 5 ∧
          (ix (n : Int)).val + 5 ≤ 9223372036854775807
      rw [hv]
      change n ≤ 128 at hn
      omega
  rw [hp, result_bind_ok, hv5, if_neg (by omega)]
  have hnat : ((n : Int) + 5).toNat = n + 5 := by omega
  rw [hnat, fmtInt_plain_small _ _ hn]
  simp only [result_bind_ok]
  rw [put_empty]
  · rfl
  · simp [digits, lowDigits_length, n]
    split <;> simp <;> omega

private theorem exact_of_plain (c : Nat) (v : IntegerValue)
    (hc : c ∈ integerConversions) :
    readInteger (integerRadix c)
      ((if v.value < 0 then [45] else []) ++ digits (base c) (c != cx) v.value.natAbs) =
        some v.value := by
  obtain ⟨_, _, _, hbase, hlo, hhi⟩ := integer_dispatch hc
  rw [← hbase]
  by_cases hn : v.value < 0
  · simp only [if_pos hn, List.singleton_append, readInteger]
    rw [readUnsigned_digits _ _ hlo hhi]
    change some (-(v.value.natAbs : Int)) = some v.value
    congr 1
    omega
  · simpa only [if_neg hn, List.nil_append, show (v.value.natAbs : Int) = v.value by omega]
      using readInteger_digits (base c) (c != cx) hlo hhi v.value.natAbs

private theorem canonical_of_plain (c : Nat) (v : IntegerValue)
    (hc : c ∈ integerConversions) :
    let out := (if v.value < 0 then [45] else []) ++ digits (base c) (c != cx) v.value.natAbs
    let magnitude := if out.head? = some 45 then out.drop 1 else out
    magnitude.length > 1 → magnitude.head? ≠ some 48 := by
  obtain ⟨_, _, _, _, hlo, _⟩ := integer_dispatch hc
  by_cases hn : v.value < 0
  · simpa [hn] using digits_canonical (base c) (c != cx) hlo v.value.natAbs
  · have hd : (digits (base c) (c != cx) v.value.natAbs).head? ≠ some 45 := by
      intro hh
      have hm : 45 ∈ digits (base c) (c != cx) v.value.natAbs := by
        revert hh
        cases digits (base c) (c != cx) v.value.natAbs <;> simp_all
      have hb := lowDigits_byte_ge _ _ _ _ _ hm
      omega
    simpa [hn, hd] using digits_canonical (base c) (c != cx) hlo v.value.natAbs

private theorem reasonable_digits (c : Nat) (v : IntegerValue)
    (hc : c ∈ integerConversions) (hv : ReasonableInt v.value) :
    ndigits (base c) v.value.natAbs ≤ 128 := by
  obtain ⟨_, _, _, _, hlo, _⟩ := integer_dispatch hc
  have hm : v.value.natAbs ≤ 2147483648 := hv
  have hp := Nat.pow_le_pow_left hlo 128
  exact ndig_le_of_lt_pow _ _ _ _ hlo (by decide) (by omega)

theorem bitIntegerTotal_proven : BitIntegerTotal := by
  intro t v c hc
  obtain ⟨_, _, _, _, hlo, _⟩ := integer_dispatch hc
  exact ⟨_, render_plain_small c (.bits t v) hc (bitInteger_ndigits_le t v _ hlo)⟩

theorem bitIntegerExact_proven : BitIntegerExact := by
  intro t v c hc out hout
  obtain ⟨_, _, _, _, hlo, _⟩ := integer_dispatch hc
  rw [render_plain_small c (.bits t v) hc (bitInteger_ndigits_le t v _ hlo)] at hout
  cases hout
  exact exact_of_plain c (.bits t v) hc

theorem bitIntegerCanonical_proven : BitIntegerCanonical := by
  intro t v c hc out hout
  obtain ⟨_, _, _, _, hlo, _⟩ := integer_dispatch hc
  rw [render_plain_small c (.bits t v) hc (bitInteger_ndigits_le t v _ hlo)] at hout
  cases hout
  exact canonical_of_plain c (.bits t v) hc

theorem BitIntegerTotalReasonable_proven : BitIntegerTotalReasonable :=
  BitIntegerTotalReasonable_weaken bitIntegerTotal_proven

theorem BitIntegerExactReasonable_proven : BitIntegerExactReasonable :=
  BitIntegerExactReasonable_weaken bitIntegerExact_proven

theorem BitIntegerCanonicalReasonable_proven : BitIntegerCanonicalReasonable :=
  BitIntegerCanonicalReasonable_weaken bitIntegerCanonical_proven

theorem IntegerExactReasonable_proven : IntegerExactReasonable := by
  intro c _ hc v out hv hout
  rw [render_plain_small c v hc (reasonable_digits c v hc hv)] at hout
  cases hout
  exact exact_of_plain c v hc

theorem IntegerCanonicalReasonable_proven : IntegerCanonicalReasonable := by
  intro c _ hc v out hv hout
  rw [render_plain_small c v hc (reasonable_digits c v hc hv)] at hout
  cases hout
  exact canonical_of_plain c v hc

private def Writes (st : St) (bs : Bytes) (r : Result St) : Prop :=
  ∀ out, r = .ok out ↔ out = { st with out := st.out ++ bs } ∧
    st.out.length + bs.length ≤ st.cap

private theorem writes_put (checked : Bool) (st : St) (bs : Bytes) :
    Writes st bs (put checked bs st) := by
  intro out
  unfold put
  split <;> simp_all [eq_comm]

private theorem writes_empty (st : St) (h : st.out.length ≤ st.cap) :
    Writes st [] (.ok st) := by
  intro out
  cases st
  simp [h, eq_comm]

private theorem writes_ite (p : Prop) [Decidable p] {st : St} {u v : Bytes}
    {r q : Result St} (h : Writes st u r) (k : Writes st v q) :
    Writes st (if p then u else v) (if p then r else q) := by
  split <;> assumption

private theorem writes_prefix_ite (p : Prop) [Decidable p] {st : St} {u v tail : Bytes}
    {r q : Result St} (h : Writes st (u ++ tail) r) (k : Writes st (v ++ tail) q) :
    Writes st ((if p then u else v) ++ tail) (if p then r else q) := by
  split <;> assumption

private theorem writes_bind {st : St} {u v : Bytes} {r : Result St}
    {f : St → Result St} (h : Writes st u r)
    (k : ∀ m, m.out.length ≤ m.cap → Writes m v (f m)) :
    Writes st (u ++ v) (r >>= f) := by
  intro out
  cases hr : r with
  | error e =>
    have hn : ¬ st.out.length + u.length ≤ st.cap := by
      intro hc
      have hh := (h { st with out := st.out ++ u }).2 ⟨rfl, hc⟩
      have he := hr.symm.trans hh
      cases he
    change (Except.error e = .ok out) ↔ _
    simp only [reduceCtorEq, false_iff, List.length_append]
    intro ⟨_, hc⟩
    omega
  | ok mid =>
    obtain ⟨hm, hc⟩ := (h mid).1 hr
    have hk := k mid (by rw [hm]; simpa using hc) out
    rw [result_bind_ok]
    rw [hm] at hk ⊢
    simpa only [List.length_append, List.append_assoc, Nat.add_assoc] using hk

private def integerOutput (s : Spec) (v : IntegerValue) : Bytes :=
  let c := s.conv
  let n := ix (ndigits (base c) v.value.natAbs)
  let neg := decide (v.value < 0)
  let a := n + ix (if neg || (s.plus || s.space) then 1 else 0) +
    ix (if c == co && s.hash then 1 else 0) +
    ix (if c == cx && s.hash then 2 else 0) + ix (if c == cX && s.hash then 2 else 0)
  let w := s.width
  let p := s.precision
  let a₂ := if a.val < w.val && p.val > 0 then
    a + imin (imax (ix 0) (p - n)) (w - a) else a
  (if !s.leftalign && !s.zero && a₂.val < w.val then rep 32 (w - a₂).val else []) ++
  (if neg then [45] else if s.plus then [43] else if s.space then [32] else []) ++
  (if c == co && s.hash then [48] else if c == cx && s.hash then [48, 120]
    else if c == cX && s.hash then [48, 88] else []) ++
  (if s.zero && a₂.val < w.val then rep 48 (w - a₂).val
    else if n.val < p.val then rep 48 (p - n).val
    else if a.val < a₂.val then rep 48 (a₂ - a).val else []) ++
  digits (base c) (c != cx) v.value.natAbs ++
  (if s.leftalign && a₂.val < w.val then rep 32 (w - a₂).val else [])

private theorem writes_layout (st : St) (hl : st.out.length ≤ st.cap)
    (left neg plus space oct hex HEX zero right : Bool)
    (fill carry : Prop) [Decidable fill] [Decidable carry]
    (lp zp pp cp : Int) (ds : Bytes) :
    Writes st
      ((if left then rep 32 lp else []) ++
        ((if neg then [45] else if plus then [43] else if space then [32] else []) ++
        ((if oct then [48] else if hex then [48, 120] else if HEX then [48, 88] else []) ++
        ((if zero then rep 48 lp else if fill then rep 48 pp else if carry then rep 48 cp else []) ++
        (ds ++ if right then rep 32 zp else [])))))
      (do
        let st ← if left then put true (rep 32 lp) st else pure st
        let st ← if neg then put true [45] st else if plus then put true [43] st
          else if space then put true [32] st else pure st
        let st ← if oct then put true [48] st else if hex then put true [48, 120] st
          else if HEX then put true [48, 88] st else pure st
        let st ← if zero then put true (rep 48 lp) st else if fill then put true (rep 48 pp) st
          else if carry then put true (rep 48 cp) st else pure st
        let st ← put false ds st
        if right then put true (rep 32 zp) st else pure st) := by
  have bind_pure (x : St) (f : St → Result St) : (pure x >>= f) = f x := rfl
  repeat' first
    | rw [List.nil_append]
    | rw [bind_pure]
    | apply writes_prefix_ite
    | apply writes_ite
    | apply writes_put
    | exact writes_empty _ (by assumption)
    | refine writes_bind (writes_put _ _ _) (fun next hnext => ?_)

private theorem fmtInt_writes (s : Spec) (v : IntegerValue) (st : St)
    (h : st.out.length ≤ st.cap) : Writes st (integerOutput s v) (fmtInt s v st) := by
  let c := s.conv
  let n := ix (ndigits (base c) v.value.natAbs)
  let neg := decide (v.value < 0)
  let a := n + ix (if neg || (s.plus || s.space) then 1 else 0) +
    ix (if c == co && s.hash then 1 else 0) +
    ix (if c == cx && s.hash then 2 else 0) + ix (if c == cX && s.hash then 2 else 0)
  let w := s.width
  let p := s.precision
  let a₂ := if a.val < w.val && p.val > 0 then
    a + imin (imax (ix 0) (p - n)) (w - a) else a
  simp only [fmtInt, integerOutput, digits, List.append_assoc]
  exact writes_layout st h
    (!s.leftalign && !s.zero && decide (a₂.val < w.val)) neg s.plus s.space
    (c == co && s.hash) (c == cx && s.hash) (c == cX && s.hash)
    (s.zero && decide (a₂.val < w.val)) (s.leftalign && decide (a₂.val < w.val))
    (n.val < p.val) (a.val < a₂.val) (w - a₂).val (w - a₂).val
    (p - n).val (a₂ - a).val (lowDigits (base c) (c != cx) (ndigits (base c) v.value.natAbs) v.value.natAbs)

private theorem render_static_observed (s : Spec) (v : IntegerValue) (out : Bytes)
    (hc : s.conv ∈ integerConversions) (hw : s.dynamicWidth = false)
    (hp : s.dynamicPrecision = false) (h : renderSpec s (.int v) = .ok out) :
    out = integerOutput s v ∧
      ∃ cap, plengthArg s (.int v) = .ok cap ∧ (integerOutput s v).length ≤ cap.val.toNat := by
  rw [render_static_int _ _ hc hw hp] at h
  cases hcap : plengthArg s (.int v) with
  | error e =>
    rw [hcap] at h
    cases h
  | ok cap =>
    simp only [hcap, result_bind_ok] at h
    split at h
    · cases h
    · let st : St := ⟨[], cap.val.toNat⟩
      change (do
        let o ← fmtInt s v st
        let o ← put true [] o
        pure o.out) = .ok out at h
      cases hf : fmtInt s v st with
      | error e =>
        rw [hf] at h
        cases h
      | ok mid =>
        obtain ⟨he, hl⟩ := (fmtInt_writes s v st (Nat.zero_le _) mid).1 hf
        have hlen : (integerOutput s v).length ≤ cap.val.toNat := by
          simpa only [st, List.length_nil, Nat.zero_add] using hl
        have hmid : mid.out.length ≤ mid.cap := by simpa [he, st] using hlen
        rw [hf, result_bind_ok, put_empty mid hmid] at h
        have eq : mid.out = out := Except.ok.inj h
        exact ⟨by rw [← eq, he]; rfl, cap, rfl, hlen⟩

private theorem digits_le_output (s : Spec) (v : IntegerValue) :
    ndigits (base s.conv) v.value.natAbs ≤ (integerOutput s v).length := by
  simp only [integerOutput, List.length_append, digits, lowDigits_length]
  omega

private theorem plain_observed (c : Nat) (v : IntegerValue) (out : Bytes)
    (hc : c ∈ integerConversions) (h : renderSpec {conv := c} (.int v) = .ok out) :
    out = (if v.value < 0 then [45] else []) ++ digits (base c) (c != cx) v.value.natAbs := by
  let s : Spec := {conv := c}
  obtain ⟨hout, cap, hcap, hlen⟩ := render_static_observed s v out hc rfl rfl h
  have hcmax : cap.val ≤ 9223372036854775807 := cap.property.2
  let n := ndigits (base c) v.value.natAbs
  have hn : n ≤ 9223372036854775807 :=
    Nat.le_trans (digits_le_output s v) (Nat.le_trans hlen (by omega))
  have hnv : (ix (n : Int)).val = n := ix_inRange _ (by omega)
  obtain ⟨hchar, hstr, hint, _⟩ := integer_dispatch hc
  change plengthArg {conv := c} (.int v) = .ok cap at hcap
  simp only [plengthArg, hchar, hstr, hint, Bool.false_eq_true, ↓reduceIte] at hcap
  rw [zero_add_checked, result_bind_ok] at hcap
  have hn5 : n + 5 ≤ 9223372036854775807 := by
    by_cases h : n + 5 ≤ 9223372036854775807
    · exact h
    · have he : cadd (ix (n : Int)) (ix 5) = .error (.julia (.overflowError "checked_add")) := by
        unfold cadd
        have hg : ¬ (IntTy.min .i64 ≤ (ix (n : Int)).val + (ix 5).val ∧
            (ix (n : Int)).val + (ix 5).val ≤ IntTy.max .i64) := by
          rw [hnv]
          change ¬ (-9223372036854775808 ≤ (n : Int) + 5 ∧ (n : Int) + 5 ≤ 9223372036854775807)
          omega
        exact if_neg hg
      rw [show ndigits (base c) v.value.natAbs = n from rfl, he] at hcap
      cases hcap
  have hzero : (ix 0).val = 0 := rfl
  have hn0 (a : I) : a + ix 0 = a := by
    apply Subtype.ext
    change wrapInt .i64 (a.val + 0) = a.val
    simpa only [Int.add_zero] using wrapInt_of_inRange .i64 a.val a.property
  have hadd (z : Int) (hz : z = 0 ∨ z = 1) :
      (ix (n : Int) + ix z).val = (n : Int) + z := by
    have hzv := ix_inRange z (by omega)
    change wrapInt .i64 ((ix (n : Int)).val + (ix z).val) = _
    rw [hnv, hzv, wrapInt_of_inRange .i64 _ (by
      change -9223372036854775808 ≤ (n : Int) + z ∧ (n : Int) + z ≤ 9223372036854775807
      omega)]
  rw [hout]
  have hnn : ¬ (ndigits (base c) v.value.natAbs : Int) < 0 := by omega
  by_cases hneg : v.value < 0
  · have hskip : ¬ (ix (n : Int) + ix 1).val < 0 := by rw [hadd 1 (Or.inr rfl)]; omega
    simp [integerOutput, s, hneg, n, hn0, hnv, hzero, hskip, hnn]
  · have hskip : ¬ (ix (n : Int) + ix 0).val < 0 := by rw [hn0, hnv]; omega
    simp [integerOutput, s, hneg, n, hn0, hnv, hzero, hskip, hnn]

theorem integerExact_proven : IntegerExact := by
  intro c hc v out h
  rw [plain_observed c v out hc h]
  exact exact_of_plain c v hc

theorem integerCanonical_proven : IntegerCanonical := by
  intro c hc v out h
  rw [plain_observed c v out hc h]
  exact canonical_of_plain c v hc

private def appendix_Writes (st : St) (bs : Bytes) (r : Result St) : Prop :=
  ∀ out, r = .ok out ↔ out = { st with out := st.out ++ bs } ∧
    st.out.length + bs.length ≤ st.cap

private theorem appendix_writes_put (checked : Bool) (st : St) (bs : Bytes) :
    appendix_Writes st bs (put checked bs st) := by
  intro out
  unfold put
  split <;> simp_all [eq_comm]

private theorem appendix_writes_empty (st : St) (h : st.out.length ≤ st.cap) :
    appendix_Writes st [] (.ok st) := by
  intro out
  cases st
  simp [h, eq_comm]

private theorem appendix_writes_ite (p : Prop) [Decidable p] {st : St} {u v : Bytes}
    {r q : Result St} (h : appendix_Writes st u r) (k : appendix_Writes st v q) :
    appendix_Writes st (if p then u else v) (if p then r else q) := by
  split <;> assumption

private theorem appendix_writes_prefix_ite (p : Prop) [Decidable p] {st : St} {u v tail : Bytes}
    {r q : Result St} (h : appendix_Writes st (u ++ tail) r) (k : appendix_Writes st (v ++ tail) q) :
    appendix_Writes st ((if p then u else v) ++ tail) (if p then r else q) := by
  split <;> assumption

private theorem appendix_writes_bind {st : St} {u v : Bytes} {r : Result St}
    {f : St → Result St} (h : appendix_Writes st u r)
    (k : ∀ m, m.out.length ≤ m.cap → appendix_Writes m v (f m)) :
    appendix_Writes st (u ++ v) (r >>= f) := by
  intro out
  cases hr : r with
  | error e =>
    have hn : ¬ st.out.length + u.length ≤ st.cap := by
      intro hc
      have hh := (h { st with out := st.out ++ u }).2 ⟨rfl, hc⟩
      have he := hr.symm.trans hh
      cases he
    change (Except.error e = .ok out) ↔ _
    simp only [reduceCtorEq, false_iff, List.length_append]
    intro ⟨_, hc⟩
    omega
  | ok mid =>
    obtain ⟨hm, hc⟩ := (h mid).1 hr
    have hk := k mid (by rw [hm]; simpa using hc) out
    rw [result_bind_ok]
    rw [hm] at hk ⊢
    simpa only [List.length_append, List.append_assoc, Nat.add_assoc] using hk

private def appendix_integerOutput (s : Spec) (v : IntegerValue) : Bytes :=
  let c := s.conv
  let n := ix (ndigits (base c) v.value.natAbs)
  let neg := decide (v.value < 0)
  let a := n + ix (if neg || (s.plus || s.space) then 1 else 0) +
    ix (if c == co && s.hash then 1 else 0) +
    ix (if c == cx && s.hash then 2 else 0) + ix (if c == cX && s.hash then 2 else 0)
  let w := s.width
  let p := s.precision
  let a₂ := if a.val < w.val && p.val > 0 then
    a + imin (imax (ix 0) (p - n)) (w - a) else a
  (if !s.leftalign && !s.zero && a₂.val < w.val then rep 32 (w - a₂).val else []) ++
  (if neg then [45] else if s.plus then [43] else if s.space then [32] else []) ++
  (if c == co && s.hash then [48] else if c == cx && s.hash then [48, 120]
    else if c == cX && s.hash then [48, 88] else []) ++
  (if s.zero && a₂.val < w.val then rep 48 (w - a₂).val
    else if n.val < p.val then rep 48 (p - n).val
    else if a.val < a₂.val then rep 48 (a₂ - a).val else []) ++
  digits (base c) (c != cx) v.value.natAbs ++
  (if s.leftalign && a₂.val < w.val then rep 32 (w - a₂).val else [])

private theorem appendix_writes_layout (st : St) (hl : st.out.length ≤ st.cap)
    (left neg plus space oct hex HEX zero right : Bool)
    (fill carry : Prop) [Decidable fill] [Decidable carry]
    (lp zp pp cp : Int) (ds : Bytes) :
    appendix_Writes st
      ((if left then rep 32 lp else []) ++
        ((if neg then [45] else if plus then [43] else if space then [32] else []) ++
        ((if oct then [48] else if hex then [48, 120] else if HEX then [48, 88] else []) ++
        ((if zero then rep 48 lp else if fill then rep 48 pp else if carry then rep 48 cp else []) ++
        (ds ++ if right then rep 32 zp else [])))))
      (do
        let st ← if left then put true (rep 32 lp) st else pure st
        let st ← if neg then put true [45] st else if plus then put true [43] st
          else if space then put true [32] st else pure st
        let st ← if oct then put true [48] st else if hex then put true [48, 120] st
          else if HEX then put true [48, 88] st else pure st
        let st ← if zero then put true (rep 48 lp) st else if fill then put true (rep 48 pp) st
          else if carry then put true (rep 48 cp) st else pure st
        let st ← put false ds st
        if right then put true (rep 32 zp) st else pure st) := by
  have bind_pure (x : St) (f : St → Result St) : (pure x >>= f) = f x := rfl
  repeat' first
    | rw [List.nil_append]
    | rw [bind_pure]
    | apply appendix_writes_prefix_ite
    | apply appendix_writes_ite
    | apply appendix_writes_put
    | exact appendix_writes_empty _ (by assumption)
    | refine appendix_writes_bind (appendix_writes_put _ _ _) (fun next hnext => ?_)

private theorem appendix_fmtInt_writes (s : Spec) (v : IntegerValue) (st : St)
    (h : st.out.length ≤ st.cap) : appendix_Writes st (appendix_integerOutput s v) (fmtInt s v st) := by
  let c := s.conv
  let n := ix (ndigits (base c) v.value.natAbs)
  let neg := decide (v.value < 0)
  let a := n + ix (if neg || (s.plus || s.space) then 1 else 0) +
    ix (if c == co && s.hash then 1 else 0) +
    ix (if c == cx && s.hash then 2 else 0) + ix (if c == cX && s.hash then 2 else 0)
  let w := s.width
  let p := s.precision
  let a₂ := if a.val < w.val && p.val > 0 then
    a + imin (imax (ix 0) (p - n)) (w - a) else a
  simp only [fmtInt, appendix_integerOutput, digits, List.append_assoc]
  exact appendix_writes_layout st h
    (!s.leftalign && !s.zero && decide (a₂.val < w.val)) neg s.plus s.space
    (c == co && s.hash) (c == cx && s.hash) (c == cX && s.hash)
    (s.zero && decide (a₂.val < w.val)) (s.leftalign && decide (a₂.val < w.val))
    (n.val < p.val) (a.val < a₂.val) (w - a₂).val (w - a₂).val
    (p - n).val (a₂ - a).val (lowDigits (base c) (c != cx) (ndigits (base c) v.value.natAbs) v.value.natAbs)

private theorem appendix_render_static_observed (s : Spec) (v : IntegerValue) (out : Bytes)
    (hc : s.conv ∈ integerConversions) (hw : s.dynamicWidth = false)
    (hp : s.dynamicPrecision = false) (h : renderSpec s (.int v) = .ok out) :
    out = appendix_integerOutput s v ∧
      ∃ cap, plengthArg s (.int v) = .ok cap ∧ (appendix_integerOutput s v).length ≤ cap.val.toNat := by
  rw [render_static_int _ _ hc hw hp] at h
  cases hcap : plengthArg s (.int v) with
  | error e =>
    rw [hcap] at h
    cases h
  | ok cap =>
    simp only [hcap, result_bind_ok] at h
    split at h
    · cases h
    · let st : St := ⟨[], cap.val.toNat⟩
      change (do
        let o ← fmtInt s v st
        let o ← put true [] o
        pure o.out) = .ok out at h
      cases hf : fmtInt s v st with
      | error e =>
        rw [hf] at h
        cases h
      | ok mid =>
        obtain ⟨he, hl⟩ := (appendix_fmtInt_writes s v st (Nat.zero_le _) mid).1 hf
        have hlen : (appendix_integerOutput s v).length ≤ cap.val.toNat := by
          simpa only [st, List.length_nil, Nat.zero_add] using hl
        have hmid : mid.out.length ≤ mid.cap := by simpa [he, st] using hlen
        rw [hf, result_bind_ok, put_empty mid hmid] at h
        have eq : mid.out = out := Except.ok.inj h
        exact ⟨by rw [← eq, he]; rfl, cap, rfl, hlen⟩


private def appendix_sign (s : Spec) (v : IntegerValue) : Bytes :=
  if decide (v.value < 0) then [45] else if s.plus then [43] else if s.space then [32] else []

private def appendix_prefix (s : Spec) : Bytes :=
  if s.conv == co && s.hash then [48]
  else if s.conv == cx && s.hash then [48, 120]
  else if s.conv == cX && s.hash then [48, 88] else []

private def appendix_extra (s : Spec) (v : IntegerValue) : Nat :=
  (appendix_sign s v).length + (appendix_prefix s).length

private theorem appendix_sign_length (s : Spec) (v : IntegerValue) :
    (appendix_sign s v).length =
      (if decide (v.value < 0) || (s.plus || s.space) then 1 else 0) := by
  by_cases hn : v.value < 0 <;> cases hp : s.plus <;> cases hs : s.space <;>
    simp [appendix_sign, hn, hp, hs]

private theorem appendix_prefix_length (s : Spec) (hc : s.conv ∈ integerConversions) :
    (appendix_prefix s).length =
      (if s.conv == co && s.hash then 1 else 0) +
      (if s.conv == cx && s.hash then 2 else 0) +
      (if s.conv == cX && s.hash then 2 else 0) := by
  simp only [integerConversions, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with hc | hc | hc | hc | hc | hc <;>
    cases hh : s.hash <;> simp [appendix_prefix, hc, hh, cd, ci, cu, co, cx, cX]

private theorem appendix_extra_le (s : Spec) (v : IntegerValue) : appendix_extra s v ≤ 3 := by
  unfold appendix_extra appendix_sign appendix_prefix
  repeat' split <;> simp_all

private theorem appendix_prefix_digits_le (s : Spec) (v : IntegerValue) :
    appendix_extra s v + ndigits (base s.conv) v.value.natAbs ≤
      (appendix_integerOutput s v).length := by
  simp only [appendix_integerOutput, appendix_extra, appendix_sign, appendix_prefix,
    List.length_append, digits, lowDigits_length]
  omega

private theorem appendix_add_five (n e₁ e₂ e₃ e₄ : Int)
    (hn0 : 0 ≤ n) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃) (he₄ : 0 ≤ e₄)
    (h : n + e₁ + e₂ + e₃ + e₄ ≤ 9223372036854775807) :
    (ix n + ix e₁ + ix e₂ + ix e₃ + ix e₄).val = n + e₁ + e₂ + e₃ + e₄ := by
  have hn := ix_val n (by omega) (by omega)
  have h₁ := ix_val e₁ (by omega) (by omega)
  have h₂ := ix_val e₂ (by omega) (by omega)
  have h₃ := ix_val e₃ (by omega) (by omega)
  have h₄ := ix_val e₄ (by omega) (by omega)
  have ha : (ix n + ix e₁).val = n + e₁ := by
    rw [add_val _ _ (by rw [hn, h₁]; omega) (by rw [hn, h₁]; omega), hn, h₁]
  have hb : (ix n + ix e₁ + ix e₂).val = n + e₁ + e₂ := by
    rw [add_val _ _ (by rw [ha, h₂]; omega) (by rw [ha, h₂]; omega), ha, h₂]
  have hd : (ix n + ix e₁ + ix e₂ + ix e₃).val = n + e₁ + e₂ + e₃ := by
    rw [add_val _ _ (by rw [hb, h₃]; omega) (by rw [hb, h₃]; omega), hb, h₃]
  rw [add_val _ _ (by rw [hd, h₄]; omega) (by rw [hd, h₄]; omega), hd, h₄]

private def appendix_arglen (s : Spec) (v : IntegerValue) : I :=
  ix (ndigits (base s.conv) v.value.natAbs) +
    ix (if decide (v.value < 0) || (s.plus || s.space) then 1 else 0) +
    ix (if s.conv == co && s.hash then 1 else 0) +
    ix (if s.conv == cx && s.hash then 2 else 0) +
    ix (if s.conv == cX && s.hash then 2 else 0)

private theorem appendix_arglen_val (s : Spec) (v : IntegerValue)
    (hc : s.conv ∈ integerConversions)
    (h : ndigits (base s.conv) v.value.natAbs + appendix_extra s v ≤ 9223372036854775807) :
    (appendix_arglen s v).val =
      (ndigits (base s.conv) v.value.natAbs : Int) + appendix_extra s v := by
  have he : appendix_extra s v =
      (if decide (v.value < 0) || (s.plus || s.space) then 1 else 0) +
      ((if s.conv == co && s.hash then 1 else 0) +
      (if s.conv == cx && s.hash then 2 else 0) +
      (if s.conv == cX && s.hash then 2 else 0)) := by
    rw [appendix_extra, appendix_sign_length, appendix_prefix_length s hc]
  have he' : (appendix_extra s v : Int) =
      (if decide (v.value < 0) || (s.plus || s.space) then 1 else 0) +
      ((if s.conv == co && s.hash then 1 else 0) +
      (if s.conv == cx && s.hash then 2 else 0) +
      (if s.conv == cX && s.hash then 2 else 0)) := by
    rw [he]
    generalize (decide (v.value < 0) || (s.plus || s.space)) = sign
    generalize (s.conv == co && s.hash) = oct
    generalize (s.conv == cx && s.hash) = hex
    generalize (s.conv == cX && s.hash) = upperHex
    cases sign <;> cases oct <;> cases hex <;> cases upperHex <;> rfl
  unfold appendix_arglen
  rw [appendix_add_five _ _ _ _ _ (by omega)
    (by split <;> omega) (by split <;> omega) (by split <;> omega) (by split <;> omega)
    (by
      have hh : (ndigits (base s.conv) v.value.natAbs : Int) + appendix_extra s v ≤
          9223372036854775807 := by omega
      rw [he'] at hh
      omega)]
  rw [he']
  omega

private def appendix_clip (n a w p : Int) : Int :=
  if a < w ∧ 0 < p then a + min (max 0 (p - n)) (w - a) else a

private theorem appendix_clip_bounds (n a w p : Int) (han : 0 ≤ a) :
    a ≤ appendix_clip n a w p ∧ appendix_clip n a w p ≤ max a w := by
  unfold appendix_clip
  split
  · rename_i h
    simp only [Int.min_def, Int.max_def]
    repeat' split <;> omega
  · simp only [Int.max_def]
    split <;> omega

private theorem appendix_clip_val (n a w p : I)
    (hn : 0 ≤ n.val) (hna : n.val ≤ a.val) (hw : 0 ≤ w.val) :
    (if a.val < w.val && p.val > 0 then
      a + imin (imax (ix 0) (p - n)) (w - a) else a).val =
        appendix_clip n.val a.val w.val p.val := by
  by_cases ha : a.val < w.val
  · by_cases hp : 0 < p.val
    · have bn := I_bounds n
      have ba := I_bounds a
      have bw := I_bounds w
      have bp := I_bounds p
      have hpn : (p - n).val = p.val - n.val := sub_val _ _ (by omega) (by omega)
      have hwa : (w - a).val = w.val - a.val := sub_val _ _ (by omega) (by omega)
      have hm : (imax (ix 0) (p - n)).val = max 0 (p.val - n.val) := by
        rw [imax_val, ix_zero, hpn]
        simp only [Int.max_def] <;> (repeat' split <;> omega)
      have ht : (imin (imax (ix 0) (p - n)) (w - a)).val =
          min (max 0 (p.val - n.val)) (w.val - a.val) := by
        unfold imin
        split <;> simp only [hwa, hm, Int.min_def] at * <;>
          (repeat' split <;> omega)
      have hc : a.val ≤ a.val + min (max 0 (p.val - n.val)) (w.val - a.val) ∧
          a.val + min (max 0 (p.val - n.val)) (w.val - a.val) ≤ w.val := by
        simp only [Int.min_def, Int.max_def]
        repeat' split <;> omega
      simp only [ha, hp, decide_true, Bool.true_and, ↓reduceIte, ite_true,
        appendix_clip, and_self]
      rw [add_val _ _ (by rw [ht]; omega) (by rw [ht]; omega), ht]
    · simp [ha, hp, appendix_clip]
  · simp [ha, appendix_clip]

private theorem appendix_rep_exact (a b : I) (h : b.val ≤ a.val)
    (hb : 0 ≤ b.val) (byte : Nat) :
    rep byte (a - b).val = rep byte (a.val - b.val) := by
  have ba := I_bounds a
  rw [sub_val _ _ (by omega) (by omega)]

private theorem appendix_fill_exact (n a a₂ p w : I)
    (hn : 0 ≤ n.val) (ha : 0 ≤ a.val) (ha₂ : 0 ≤ a₂.val)
    (zero : Bool) :
    (if zero && a₂.val < w.val then rep 48 (w - a₂).val
     else if n.val < p.val then rep 48 (p - n).val
     else if a.val < a₂.val then rep 48 (a₂ - a).val else []) =
    (if zero && a₂.val < w.val then rep 48 (w.val - a₂.val)
     else if n.val < p.val then rep 48 (p.val - n.val)
     else if a.val < a₂.val then rep 48 (a₂.val - a.val) else []) := by
  split
  · rename_i h
    have hlt : a₂.val < w.val := by simpa using (Bool.and_eq_true_iff.mp h).2
    rw [appendix_rep_exact _ _ (by omega) ha₂]
  · split
    · rename_i h
      rw [appendix_rep_exact _ _ (by omega) hn]
    · split
      · rename_i h
        rw [appendix_rep_exact _ _ (by omega) ha]
      · rfl

private def appendix_normalOutput (s : Spec) (v : IntegerValue) : Bytes :=
  let n : Int := ndigits (base s.conv) v.value.natAbs
  let a : Int := n + appendix_extra s v
  let a₂ := appendix_clip n a s.width.val s.precision.val
  (if !s.leftalign && !s.zero && a₂ < s.width.val then rep 32 (s.width.val - a₂) else []) ++
  appendix_sign s v ++ appendix_prefix s ++
  (if s.zero && a₂ < s.width.val then rep 48 (s.width.val - a₂)
   else if n < s.precision.val then rep 48 (s.precision.val - n)
   else if a < a₂ then rep 48 (a₂ - a) else []) ++
  digits (base s.conv) (s.conv != cx) v.value.natAbs ++
  (if s.leftalign && a₂ < s.width.val then rep 32 (s.width.val - a₂) else [])

private theorem appendix_output_normal (s : Spec) (v : IntegerValue)
    (hc : s.conv ∈ integerConversions)
    (h : ndigits (base s.conv) v.value.natAbs + appendix_extra s v ≤ 9223372036854775807)
    (hw : 0 ≤ s.width.val) :
    appendix_integerOutput s v = appendix_normalOutput s v := by
  let n : I := ix (ndigits (base s.conv) v.value.natAbs)
  let a : I := appendix_arglen s v
  let a₂ : I := if a.val < s.width.val && s.precision.val > 0 then
    a + imin (imax (ix 0) (s.precision - n)) (s.width - a) else a
  have hn : n.val = ndigits (base s.conv) v.value.natAbs := ix_val _ (by omega) (by omega)
  have ha : a.val = (ndigits (base s.conv) v.value.natAbs : Int) + appendix_extra s v :=
    appendix_arglen_val s v hc h
  have hn0 : 0 ≤ n.val := by rw [hn]; omega
  have ha0 : 0 ≤ a.val := by rw [ha]; omega
  have hna : n.val ≤ a.val := by rw [hn, ha]; omega
  have ha₂ : a₂.val = appendix_clip n.val a.val s.width.val s.precision.val :=
    appendix_clip_val n a s.width s.precision hn0 hna hw
  have ha₂0 : 0 ≤ a₂.val := by
    rw [ha₂]
    have := (appendix_clip_bounds n.val a.val s.width.val s.precision.val ha0).1
    omega
  have hl :
      (if !s.leftalign && !s.zero && a₂.val < s.width.val then rep 32 (s.width - a₂).val else []) =
      (if !s.leftalign && !s.zero && a₂.val < s.width.val then rep 32 (s.width.val - a₂.val) else []) := by
    split
    · rename_i hh
      have ht : a₂.val < s.width.val := by simpa using (Bool.and_eq_true_iff.mp hh).2
      rw [appendix_rep_exact _ _ (by omega) ha₂0]
    · rfl
  have hr :
      (if s.leftalign && a₂.val < s.width.val then rep 32 (s.width - a₂).val else []) =
      (if s.leftalign && a₂.val < s.width.val then rep 32 (s.width.val - a₂.val) else []) := by
    split
    · rename_i hh
      have ht : a₂.val < s.width.val := by simpa using (Bool.and_eq_true_iff.mp hh).2
      rw [appendix_rep_exact _ _ (by omega) ha₂0]
    · rfl
  have hf := appendix_fill_exact n a a₂ s.precision s.width hn0 ha0 ha₂0 s.zero
  change
    (if !s.leftalign && !s.zero && a₂.val < s.width.val then rep 32 (s.width - a₂).val else []) ++
      appendix_sign s v ++ appendix_prefix s ++
      (if s.zero && a₂.val < s.width.val then rep 48 (s.width - a₂).val
       else if n.val < s.precision.val then rep 48 (s.precision - n).val
       else if a.val < a₂.val then rep 48 (a₂ - a).val else []) ++
      digits (base s.conv) (s.conv != cx) v.value.natAbs ++
      (if s.leftalign && a₂.val < s.width.val then rep 32 (s.width - a₂).val else []) = _
  rw [hl, hf, hr, ha₂, hn, ha] <;> rfl

private theorem appendix_clip_le_full (n a w p : Int) :
    appendix_clip n a w p ≤ a + max 0 (p - n) := by
  unfold appendix_clip
  split
  · rw [Int.min_def]
    split <;> omega
  · rw [Int.max_def]
    split <;> omega

private theorem appendix_normal_length (s : Spec) (v : IntegerValue)
    (hw : 0 ≤ s.width.val) (hz : 0 < s.precision.val → s.zero = false) :
    s.width.val.toNat ≤ (appendix_normalOutput s v).length := by
  let n : Int := ndigits (base s.conv) v.value.natAbs
  let e : Int := appendix_extra s v
  let a : Int := n + e
  let w := s.width.val
  let p := s.precision.val
  let k := appendix_clip n a w p
  have hn : 0 ≤ n := by dsimp [n]; omega
  have he : 0 ≤ e := by dsimp [e]; omega
  have hb : ((appendix_sign s v).length : Int) + (appendix_prefix s).length = e := by
    change ((appendix_sign s v).length : Int) + (appendix_prefix s).length =
      (((appendix_sign s v).length + (appendix_prefix s).length : Nat) : Int)
    omega
  have hklo : a ≤ k := (appendix_clip_bounds n a w p (by dsimp [a]; omega)).1
  have hkhi : k ≤ a + max 0 (p - n) := appendix_clip_le_full n a w p
  have hzpos : s.zero = true → p ≤ 0 := by
    intro hzero
    by_cases hp : 0 < p
    · have hh : s.zero = false := hz hp
      rw [hzero] at hh
      cases hh
    · omega
  simp only [appendix_normalOutput, List.length_append, List.length_nil,
    rep_len, digits, lowDigits_length]
  change w.toNat ≤
    (if !s.leftalign && !s.zero && k < w then rep 32 (w - k) else []).length +
    (appendix_sign s v).length + (appendix_prefix s).length +
    (if s.zero && k < w then rep 48 (w - k)
     else if n < p then rep 48 (p - n)
     else if a < k then rep 48 (k - a) else []).length +
    ndigits (base s.conv) v.value.natAbs +
    (if s.leftalign && k < w then rep 32 (w - k) else []).length
  by_cases hk : k < w
  all_goals
    by_cases hp : n < p
    all_goals
      by_cases ha : a < k
      all_goals
        cases hz0 : s.zero <;> cases hl : s.leftalign <;>
          simp only [hz0, hl, Bool.not_false, Bool.not_true, Bool.true_and,
            Bool.false_and, decide_eq_true_eq, Bool.false_eq_true,
            hk, hp, ha, ite_true, ite_false, List.length_nil, rep_len]
        all_goals try have hp0 : p ≤ 0 := hzpos hz0
        all_goals
          rw [Int.max_def] at hkhi
          have hae : a = n + e := rfl
          split at hkhi <;> omega

private theorem appendix_static_of_success (s : Spec) (v : IntegerValue) (out : Bytes)
    (h : renderSpec s (.int v) = .ok out) :
    s.dynamicWidth = false ∧ s.dynamicPrecision = false := by
  cases hw : s.dynamicWidth with
  | false =>
    cases hp : s.dynamicPrecision with
    | false => exact ⟨rfl, rfl⟩
    | true =>
      cases ht : toInt (.int v) <;>
        simp [renderSpec, format, Spec.nargs, computelen, computelen.go, rmdynamic,
          hw, hp, ht, Except.bind, Except.pure] at h
  | true =>
    cases hp : s.dynamicPrecision <;> cases ht : toInt (.int v) <;>
      simp [renderSpec, format, Spec.nargs, computelen, computelen.go, rmdynamic,
        hw, hp, ht, Except.bind, Except.pure] at h

private theorem appendix_width_minimum (s : Spec) (v : IntegerValue) (out : Bytes)
    (hc : s.conv ∈ integerConversions) (hw : 0 ≤ s.width.val)
    (hz : 0 < s.precision.val → s.zero = false)
    (hout : renderSpec s (.int v) = .ok out) : s.width.val.toNat ≤ out.length := by
  obtain ⟨hdw, hdp⟩ := appendix_static_of_success s v out hout
  obtain ⟨ho, _, _, _⟩ := appendix_render_static_observed s v out hc hdw hdp hout
  rw [ho]
  by_cases hb : (ndigits (base s.conv) v.value.natAbs + appendix_extra s v : Int) < s.width.val
  · have bw := I_bounds s.width
    have hfit : ndigits (base s.conv) v.value.natAbs + appendix_extra s v ≤
        9223372036854775807 := by omega
    rw [appendix_output_normal s v hc hfit hw]
    exact appendix_normal_length s v hw hz
  · have he := appendix_prefix_digits_le s v
    omega

private def appendix_body (s : Spec) (v : IntegerValue) : Bytes :=
  appendix_sign s v ++ appendix_prefix s ++
    rep 48 (s.precision.val - (ndigits (base s.conv) v.value.natAbs : Int)) ++
    digits (base s.conv) (s.conv != cx) v.value.natAbs

private theorem appendix_body_length (s : Spec) (v : IntegerValue) :
    ((appendix_body s v).length : Int) =
      (ndigits (base s.conv) v.value.natAbs : Int) + appendix_extra s v +
      max 0 (s.precision.val - (ndigits (base s.conv) v.value.natAbs : Int)) := by
  simp only [appendix_body, appendix_extra, List.length_append, rep_len,
    digits, lowDigits_length]
  rw [Int.max_def]
  split <;> omega

private theorem appendix_clipped_padding (n extra width precision : Int)
    (hn : 0 ≤ n) :
    (width - appendix_clip n (n + extra) width precision).toNat =
      (width - (n + extra + max 0 (precision - n))).toNat := by
  unfold appendix_clip
  by_cases ha : n + extra < width
  · by_cases hp : 0 < precision
    · simp only [ha, hp, and_self, ite_true]
      rw [Int.min_def]
      split
      · rfl
      · omega
    · have hm : max 0 (precision - n) = 0 := by
        rw [Int.max_def]
        split <;> omega
      simp [ha, hp, hm]
  · have hk : 0 ≤ max 0 (precision - n) := by
      rw [Int.max_def]
      split <;> omega
    have hl : (width - (n + extra)).toNat = 0 := by omega
    have hr : (width - (n + extra + max 0 (precision - n))).toNat = 0 := by omega
    simp only [ha, false_and, ite_false, hl, hr]

private theorem appendix_normal_left (s : Spec) (v : IntegerValue)
    (hl : s.leftalign = true) (hz : s.zero = false) :
    appendix_normalOutput s v =
      appendix_body s v ++ rep 32 (s.width.val - ((appendix_body s v).length : Int)) := by
  let n : Int := ndigits (base s.conv) v.value.natAbs
  let a : Int := n + appendix_extra s v
  let a₂ := appendix_clip n a s.width.val s.precision.val
  have hn : 0 ≤ n := by dsimp [n]; omega
  have hf :
      (if n < s.precision.val then rep 48 (s.precision.val - n)
       else if a < a₂ then rep 48 (a₂ - a) else []) = rep 48 (s.precision.val - n) := by
    by_cases hp : n < s.precision.val
    · simp only [hp, ite_true]
    · have hm : max 0 (s.precision.val - n) = 0 := by
        rw [Int.max_def]
        split <;> omega
      have he : a₂ = a := by
        dsimp [a₂, appendix_clip]
        split
        · rename_i h
          rw [hm, Int.min_def]
          split <;> omega
        · rfl
      have hr : (s.precision.val - n).toNat = 0 := by omega
      simp [hp, he, rep, hr]
  have hr :
      (if a₂ < s.width.val then rep 32 (s.width.val - a₂) else []) =
        rep 32 (s.width.val - a₂) := by
    split
    · rfl
    · rename_i h
      have ht : (s.width.val - a₂).toNat = 0 := by omega
      simp [rep, ht]
  have ht : rep 32 (s.width.val - a₂) =
      rep 32 (s.width.val - ((appendix_body s v).length : Int)) := by
    unfold rep
    congr 1
    rw [appendix_body_length]
    exact appendix_clipped_padding n (appendix_extra s v) s.width.val s.precision.val hn
  simp only [appendix_normalOutput, hl, hz, Bool.not_true, Bool.false_and,
    Bool.false_eq_true, Bool.true_and, decide_eq_true_eq, ↓reduceIte, List.nil_append]
  change appendix_sign s v ++ appendix_prefix s ++
      (if n < s.precision.val then rep 48 (s.precision.val - n)
       else if a < a₂ then rep 48 (a₂ - a) else []) ++
      digits (base s.conv) (s.conv != cx) v.value.natAbs ++
      (if a₂ < s.width.val then rep 32 (s.width.val - a₂) else []) = _
  rw [hf, hr, ht] <;> rfl

private theorem appendix_normal_left_zero (s : Spec) (v : IntegerValue)
    (hl : s.leftalign = true) (hz : s.zero = false) :
    appendix_normalOutput {s with width := ix 0} v = appendix_body s v := by
  rw [appendix_normal_left {s with width := ix 0} v hl hz]
  have hb : appendix_body {s with width := ix 0} v = appendix_body s v := rfl
  rw [hb]
  have h0 : ((ix 0).val - ((appendix_body s v).length : Int)).toNat = 0 := by
    rw [ix_zero]
    omega
  simp [rep, h0]

private theorem appendix_cadd_observed (a b c : I) (h : cadd a b = .ok c) :
    c.val = a.val + b.val := by
  dsimp only [cadd] at h
  split at h
  · rename_i hr
    have he := Except.ok.inj h
    rw [← he]
    change wrapInt .i64 (a.val + b.val) = a.val + b.val
    exact wrapInt_of_inRange .i64 _ hr
  · cases h

private theorem appendix_integer_budget (s : Spec) (v : IntegerValue) (cap : I)
    (hc : s.conv ∈ integerConversions)
    (hn : ndigits (base s.conv) v.value.natAbs ≤ 9223372036854775807)
    (hcap : plengthArg s (.int v) = .ok cap) :
    s.precision.val + (ndigits (base s.conv) v.value.natAbs : Int) + 5 ≤
      9223372036854775807 := by
  obtain ⟨hchar, hstr, hint, _⟩ := integer_dispatch hc
  have hnv : (ix (ndigits (base s.conv) v.value.natAbs : Int)).val =
      ndigits (base s.conv) v.value.natAbs := ix_val _ (by omega) (by omega)
  simp only [plengthArg, hchar, hstr, hint, Bool.false_eq_true, ↓reduceIte] at hcap
  cases hfirst : cadd s.precision (ix (ndigits (base s.conv) v.value.natAbs)) with
  | error e => rw [hfirst] at hcap; cases hcap
  | ok l =>
    simp only [hfirst, result_bind_ok] at hcap
    cases hsecond : cadd l (ix 5) with
    | error e => rw [hsecond] at hcap; cases hcap
    | ok m =>
      have hl := appendix_cadd_observed _ _ _ hfirst
      have hm := appendix_cadd_observed _ _ _ hsecond
      have bm := I_bounds m
      rw [hnv] at hl
      have h5 : (ix 5).val = 5 := rfl
      rw [h5] at hm
      omega

private theorem appendix_integer_capacity (s : Spec) (v : IntegerValue)
    (hc : s.conv ∈ integerConversions) (hp : 0 ≤ s.precision.val)
    (hbudget : s.precision.val + (ndigits (base s.conv) v.value.natAbs : Int) + 5 ≤
      9223372036854775807) :
    plengthArg s (.int v) =
      .ok (imax s.width (ix (s.precision.val + (ndigits (base s.conv) v.value.natAbs : Int) + 5))) := by
  obtain ⟨hchar, hstr, hint, _⟩ := integer_dispatch hc
  let n : Int := ndigits (base s.conv) v.value.natAbs
  have hn : 0 ≤ n := by dsimp [n]; omega
  have hnv : (ix n).val = n := ix_val _ (by omega) (by change s.precision.val + n + 5 ≤ _ at hbudget; omega)
  have hpn : (ix (s.precision.val + n)).val = s.precision.val + n :=
    ix_val _ (by omega) (by change s.precision.val + n + 5 ≤ _ at hbudget; omega)
  have hfirst : cadd s.precision (ix n) = .ok (ix (s.precision.val + n)) := by
    rw [cadd_ok _ _ (by rw [hnv]; omega) (by rw [hnv]; change s.precision.val + n + 5 ≤ _ at hbudget; omega), hnv]
  have hsecond : cadd (ix (s.precision.val + n)) (ix 5) =
      .ok (ix (s.precision.val + n + 5)) := by
    have h5 : (ix 5).val = 5 := rfl
    rw [cadd_ok _ _ (by rw [hpn, h5]; omega) (by rw [hpn, h5]; exact hbudget), hpn, h5]
  simp only [plengthArg, hchar, hstr, hint, Bool.false_eq_true, ↓reduceIte]
  change (do let l ← cadd s.precision (ix n); pure (imax s.width (← cadd l (ix 5)))) = _
  rw [hfirst, result_bind_ok, hsecond, result_bind_ok]
  rfl

private theorem appendix_left_width (s : Spec) (v : IntegerValue) (body : Bytes)
    (hc : s.conv ∈ integerConversions) (hl : s.leftalign = true) (hz : s.zero = false)
    (hw : 0 ≤ s.width.val) (hp : 0 ≤ s.precision.val)
    (hdw : s.dynamicWidth = false) (hdp : s.dynamicPrecision = false)
    (hbody : renderSpec {s with width := ix 0} (.int v) = .ok body) :
    renderSpec s (.int v) =
      .ok (body ++ List.replicate (s.width.val - (body.length : Int)).toNat 32) := by
  let n := ndigits (base s.conv) v.value.natAbs
  obtain ⟨hb, cap₀, hc₀, hlen₀⟩ :=
    appendix_render_static_observed {s with width := ix 0} v body hc hdw hdp hbody
  have hdigits := appendix_prefix_digits_le {s with width := ix 0} v
  have bcap := I_bounds cap₀
  have hn : n ≤ 9223372036854775807 := by
    change appendix_extra {s with width := ix 0} v + n ≤ _ at hdigits
    omega
  have hbudget : s.precision.val + (n : Int) + 5 ≤ 9223372036854775807 :=
    appendix_integer_budget {s with width := ix 0} v cap₀ hc hn hc₀
  have hextra := appendix_extra_le s v
  have hfit : n + appendix_extra s v ≤ 9223372036854775807 := by omega
  have hfit₀ : ndigits (base ({s with width := ix 0} : Spec).conv) v.value.natAbs +
      appendix_extra {s with width := ix 0} v ≤ 9223372036854775807 := hfit
  rw [appendix_output_normal {s with width := ix 0} v hc hfit₀ (by rw [ix_zero]; omega),
    appendix_normal_left_zero s v hl hz] at hb
  let cap : I := imax s.width (ix (s.precision.val + (n : Int) + 5))
  have hcapacity : plengthArg s (.int v) = .ok cap := appendix_integer_capacity s v hc hp hbudget
  have hcv : cap.val = max s.width.val (s.precision.val + (n : Int) + 5) := by
    have hv : (ix (s.precision.val + (n : Int) + 5)).val =
        s.precision.val + (n : Int) + 5 := ix_val _ (by omega) hbudget
    rw [show cap = imax s.width (ix (s.precision.val + (n : Int) + 5)) from rfl,
      imax_val, hv]
    simp only [Int.max_def] <;> (repeat' split <;> omega)
  have hcap0 : 0 ≤ cap.val := by rw [hcv, Int.max_def]; split <;> omega
  have houtput : appendix_integerOutput s v =
      body ++ rep 32 (s.width.val - (body.length : Int)) := by
    rw [appendix_output_normal s v hc hfit hw, appendix_normal_left s v hl hz, ← hb]
  have hblen := appendix_body_length s v
  have hbodycap : (body.length : Int) ≤ s.precision.val + (n : Int) + 5 := by
    rw [hb, hblen]
    change (n : Int) + appendix_extra s v + max 0 (s.precision.val - (n : Int)) ≤ _
    rw [Int.max_def]
    split <;> omega
  have hlen : (appendix_integerOutput s v).length ≤ cap.val.toNat := by
    rw [houtput]
    simp only [List.length_append, rep_len]
    rw [hcv, Int.max_def]
    split <;> omega
  rw [render_static_int s v hc hdw hdp, hcapacity, result_bind_ok,
    if_neg (by omega)]
  have hf : fmtInt s v ⟨[], cap.val.toNat⟩ =
      .ok ⟨appendix_integerOutput s v, cap.val.toNat⟩ := by
    apply (appendix_fmtInt_writes s v ⟨[], cap.val.toNat⟩ (Nat.zero_le _)
      ⟨appendix_integerOutput s v, cap.val.toNat⟩).2
    exact ⟨rfl, by simpa using hlen⟩
  rw [hf, result_bind_ok, put_empty _ hlen, result_bind_ok]
  rw [houtput] <;> rfl

/-- The conversion string is the only nonconstant input in this statement. -/
def IntegerZeroPrecisionReasonable : Prop :=
  ∀ (c : String), ReasonableInt ((bytes c).length : Int) →
    (∀ b ∈ bytes c, ReasonableInt (b : Int)) →
    c ∈ ["d", "i", "u", "x", "X", "o"] →
    sprintf ("%.0" ++ c) [.int (.big 0)] = .ok []

theorem IntegerZeroPrecisionReasonable_weaken : IntegerZeroPrecision → IntegerZeroPrecisionReasonable := by
  intro h c _ _ hc
  apply h c hc

theorem IntegerZeroPrecisionReasonable_refuted : ¬ IntegerZeroPrecisionReasonable := by
  intro h
  have hb : ∀ b ∈ bytes "d", ReasonableInt (b : Int) := by
    change ∀ b ∈ ([100] : List Nat), ReasonableInt (b : Int)
    simp [ReasonableInt]
  have observed : sprintf "%.0d" [.int (.big 0)] ≠ .ok [] := by decide +kernel
  exact observed (h "d" (by decide) hb (by simp))

def HexZeroPrefixReasonable : Prop :=
  ∀ v : IntegerValue, ReasonableInt v.value → v.value = 0 →
    sprintf "%#x" [.int v] = sprintf "%x" [.int v]

theorem HexZeroPrefixReasonable_weaken : HexZeroPrefix → HexZeroPrefixReasonable := by
  intro h v _ hv
  apply h v hv

theorem HexZeroPrefixReasonable_refuted : ¬ HexZeroPrefixReasonable := by
  intro h
  have observed : sprintf "%#x" [.int (.big 0)] ≠ sprintf "%x" [.int (.big 0)] := by
    decide +kernel
  exact observed (h (.big 0) (by decide) rfl)

/-- The reasonable tier retains all public-parser flag choices. -/
theorem IntegerWidthMinimumReasonable_proven : IntegerWidthMinimumReasonable := by
  intro s v out _ _ hc hw hz hout
  exact appendix_width_minimum s v out hc hw hz hout

/-- Precision may exceed the requested width; it is never truncated by padding. -/
theorem IntegerLeftWidthReasonable_proven : IntegerLeftWidthReasonable := by
  intro s v body _ _ hc hl hz hw hp hdw hdp hb
  exact appendix_left_width s v body hc hl hz hw hp hdw hdp hb

theorem IntegerWidthMinimum_proven : IntegerWidthMinimum := by
  intro s v out hc hw hz hout
  exact appendix_width_minimum s v out hc hw hz hout

theorem IntegerLeftWidth_proven : IntegerLeftWidth := by
  intro s v body hc hl hz hw hp hdw hdp hb
  exact appendix_left_width s v body hc hl hz hw hp hdw hdp hb

def integerEntries : List Entry := [
  { id := "search-printf-bitinteger-exact", juliaFile := "stdlib/Printf/src/Printf.jl",
    juliaFns := ["%d", "%i", "%u", "%x", "%X", "%o"],
    statement := "Plain formatting of every value in all ten fixed-width integer types decodes to the exact input.",
    source := "Printf.jl:386-462,874-921; integer conversion invariant", status := .proven,
    prop := ``BitIntegerExact, thm := some ``bitIntegerExact_proven,
    rprop := some ``BitIntegerExactReasonable, rweaken := some ``BitIntegerExactReasonable_weaken, rstatus := .proven, rthm := some ``BitIntegerExactReasonable_proven },
  { id := "search-printf-bitinteger-canonical", juliaFile := "stdlib/Printf/src/Printf.jl",
    juliaFns := ["%d", "%i", "%u", "%x", "%X", "%o"],
    statement := "Plain output for every fixed-width integer has no unnecessary leading zero.",
    source := "Printf.jl:386-462; integer conversion invariant", status := .proven,
    prop := ``BitIntegerCanonical, thm := some ``bitIntegerCanonical_proven,
    rprop := some ``BitIntegerCanonicalReasonable, rweaken := some ``BitIntegerCanonicalReasonable_weaken, rstatus := .proven, rthm := some ``BitIntegerCanonicalReasonable_proven },
  { id := "search-printf-decimal-aliases", juliaFile := "stdlib/Printf/src/Printf.jl",
    juliaFns := ["@sprintf", "Printf.format", "%d", "%i"],
    statement := "Signed decimal d and i agree for all integer arguments and options.",
    source := "Printf.jl:14,386-462; C printf conversion rules", status := .proven,
    prop := ``DecimalAliases, thm := some ``decimalAliases_proven },
  { id := "search-printf-integer-exact", juliaFile := "stdlib/Printf/src/Printf.jl",
    juliaFns := ["%d", "%i", "%u", "%x", "%X", "%o"],
    statement := "Every successful plain integer output decodes to the exact input value.",
    source := "Printf.jl:68-77,386-462", status := .proven,
    prop := ``IntegerExact, thm := some ``integerExact_proven,
    rprop := some ``IntegerExactReasonable, rweaken := some ``IntegerExactReasonable_weaken, rstatus := .proven, rthm := some ``IntegerExactReasonable_proven,
    notes := "Successful output bounds the digit count by the allocated capacity." },
  { id := "search-printf-integer-canonical", juliaFile := "stdlib/Printf/src/Printf.jl",
    juliaFns := ["%d", "%i", "%u", "%x", "%X", "%o"],
    statement := "Plain integer output has no unnecessary leading zero.",
    source := "Printf.jl:386-462; integer conversion invariant", status := .proven,
    prop := ``IntegerCanonical, thm := some ``integerCanonical_proven,
    rprop := some ``IntegerCanonicalReasonable, rweaken := some ``IntegerCanonicalReasonable_weaken, rstatus := .proven, rthm := some ``IntegerCanonicalReasonable_proven },
  { id := "search-printf-integer-left-width", juliaFile := "stdlib/Printf/src/Printf.jl",
    juliaFns := ["Printf.format", "%-*.*d"],
    statement := "Left justification pads to the larger of field width and precision-expanded body length.",
    source := "Printf.jl:68-77,407-410,456-461; C printf width rule", status := .proven,
    prop := ``IntegerLeftWidth, thm := some ``IntegerLeftWidth_proven,
    rprop := some ``IntegerLeftWidthReasonable, rweaken := some ``IntegerLeftWidthReasonable_weaken, rstatus := .proven, rthm := some ``IntegerLeftWidthReasonable_proven,
    notes := "Successful zero-width output gives the capacity bound on the precision-expanded body." },
  { id := "search-printf-integer-zero-precision", juliaFile := "stdlib/Printf/src/Printf.jl",
    juliaFns := ["%.0d", "%.0i", "%.0u", "%.0x", "%.0o"],
    statement := "An explicitly zero precision suppresses the digits of a zero integer.",
    source := "Printf.jl:68-77,954-989; C printf precision rule", status := .refuted,
    prop := ``IntegerZeroPrecision, thm := some ``integerZeroPrecision_refuted,
    rprop := some ``IntegerZeroPrecisionReasonable, rweaken := some ``IntegerZeroPrecisionReasonable_weaken,
    rstatus := .refuted, rthm := some ``IntegerZeroPrecisionReasonable_refuted,
    notes := "%.0d with 0 prints 0 on Julia 1.13.2 and 1.15.0-DEV.604." },
  { id := "search-printf-integer-precision-zero-flag", juliaFile := "stdlib/Printf/src/Printf.jl",
    juliaFns := ["%0*.0d"],
    statement := "Explicit integer precision overrides zero padding even at precision zero.",
    source := "Printf.jl:68-77,241-255,297-311; C printf flags", status := .refuted,
    prop := ``IntegerPrecisionOverridesZero, thm := some ``integerPrecisionOverridesZero_refuted,
    rprop := some ``IntegerPrecisionOverridesZeroReasonable,
    rweaken := some ``IntegerPrecisionOverridesZeroReasonable_weaken,
    rstatus := .refuted, rthm := some ``IntegerPrecisionOverridesZeroReasonable_refuted
    notes := "%05.0d with 1 prints 00001 on Julia 1.13.2 and 1.15.0-DEV.604." },
  { id := "search-printf-hex-zero-prefix", juliaFile := "stdlib/Printf/src/Printf.jl",
    juliaFns := ["%#x"],
    statement := "Hexadecimal alternate form adds a prefix only for nonzero values.",
    source := "Printf.jl:68-77,954-989; C printf alternate form", status := .refuted,
    prop := ``HexZeroPrefix, thm := some ``hexZeroPrefix_refuted,
    rprop := some ``HexZeroPrefixReasonable, rweaken := some ``HexZeroPrefixReasonable_weaken,
    rstatus := .refuted, rthm := some ``HexZeroPrefixReasonable_refuted,
    notes := "%#x with 0 prints 0x0 on Julia 1.13.2 and 1.15.0-DEV.604." },
  { id := "search-printf-octal-precision-prefix", juliaFile := "stdlib/Printf/src/Printf.jl",
    juliaFns := ["%#.*o"],
    statement := "Octal alternate form does not add another zero when precision already pads.",
    source := "Printf.jl:68-77,954-989; C printf alternate form", status := .refuted,
    prop := ``OctalPrecisionPrefix, thm := some ``octalPrecisionPrefix_refuted,
    rprop := some ``OctalPrecisionPrefixReasonable, rweaken := some ``OctalPrecisionPrefixReasonable_weaken,
    rstatus := .refuted, rthm := some ``OctalPrecisionPrefixReasonable_refuted
    notes := "%#.3o with 1 prints 0001 on Julia 1.13.2 and 1.15.0-DEV.604." },
  { id := "search-printf-integer-sign-precedence", juliaFile := "stdlib/Printf/src/Printf.jl",
    juliaFns := ["Printf.format", "%+ d"],
    statement := "The plus flag overrides the space sign flag for every integer.",
    source := "Printf.jl:412-417", status := .proven, prop := ``IntegerSignPrecedence,
    thm := some ``integerSignPrecedence_proven },
  { id := "search-printf-integer-width-minimum", juliaFile := "stdlib/Printf/src/Printf.jl",
    juliaFns := ["Printf.format"],
    statement := "Successful integer output meets its nonnegative minimum field width.",
    source := "Printf.jl:68-77,954-989; C printf width rule", status := .proven,
    prop := ``IntegerWidthMinimum, thm := some ``IntegerWidthMinimum_proven,
    rprop := some ``IntegerWidthMinimumReasonable, rweaken := some ``IntegerWidthMinimumReasonable_weaken, rstatus := .proven, rthm := some ``IntegerWidthMinimumReasonable_proven,
    notes := "The emitted body and the selected padding establish the minimum field width." },
  { id := "search-printf-bitinteger-total", juliaFile := "stdlib/Printf/src/Printf.jl",
    juliaFns := ["%d", "%i", "%u", "%x", "%X", "%o"],
    statement := "Plain integer conversion succeeds for every value of every fixed-width integer type.",
    source := "Printf.jl:386-462,874-921", status := .proven, prop := ``BitIntegerTotal,
    thm := some ``bitIntegerTotal_proven,
    rprop := some ``BitIntegerTotalReasonable, rweaken := some ``BitIntegerTotalReasonable_weaken,
    rstatus := .proven, rthm := some ``BitIntegerTotalReasonable_proven }
]

end JuliaLean.Proofs.Search.printf
