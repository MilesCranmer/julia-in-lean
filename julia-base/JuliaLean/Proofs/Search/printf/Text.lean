import JuliaLean.stdlib.Printf.src.Printf
import JuliaLean.Registry.Types

set_option maxRecDepth 4096
set_option maxHeartbeats 400000

namespace JuliaLean.Proofs.Search.printf

open JuliaLean JuliaLean.Printf

/-!
Text and parser contracts from stdlib/Printf/src/Printf.jl:65-80, 318-377,
984-1009. The
specification helpers below are mathematical oracles, not new Julia models.
-/

/-- Concatenate whole glyphs without depending on a rendering implementation. -/
def textBytes (gs : List Glyph) : Bytes := gs.flatMap Glyph.bytes

/-- Longest initial sequence fitting a display-column budget. -/
def textClip (p : Nat) : List Glyph → List Glyph
  | [] => []
  | g :: gs => if g.width ≤ p then g :: textClip (p - g.width) gs else []

/-- Byte-count version of the display-width contract, valid for abstract glyphs. -/
def charExtent : Prop :=
  ∀ (s : Spec) (g : Glyph) (st out : St), fmtChar s g st = .ok out →
    out.out.length + g.width =
      st.out.length + g.bytes.length + max g.width s.width.val.toNat

/-- Character conversion is unaffected by precision, a source invariant. -/
def charPrecisionIrrelevant : Prop :=
  ∀ (s : Spec) (g : Glyph) (st : St) (p : I),
    fmtChar { s with precision := p } g st = fmtChar s g st

/-- Truncation may stop between glyphs, never inside one. -/
def stringPrefix : Prop :=
  ∀ (p : Int) (gs : List Glyph),
    ∃ kept rest : List Glyph, kept ++ rest = gs ∧
      (strLoop p gs).1 = textBytes kept

/-- A plain string without width/precision is preserved. Resource arithmetic
is required to fit Julia's signed word in the supplied abstract carrier. -/
def stringIdentity : Prop :=
  ∀ (gs : List Glyph), sizeofGlyphs gs < 2^63 → textwidth gs < 2^63 →
    sprintf "%s" [.str gs] = .ok (textBytes gs)

/-- Minimum field width applies to the displayed prefix, including when the
next wide character cannot fit in the requested precision. The contract is
conditional on a successful render, so it makes no allocation promise. -/
def stringFieldWidth : Prop :=
  ∀ (w p : I) (gs : List Glyph) (left : Bool) (out : Bytes),
    0 ≤ w.val → 0 ≤ p.val →
    sprintf (if left then "%-*.*s" else "%*.*s")
      [.int (.bits .i64 w), .int (.bits .i64 p), .str gs] = .ok out →
    let body := textClip p.val.toNat gs
    let pad := List.replicate (w.val.toNat - textwidth body) 32
    out = if left then textBytes body ++ pad else pad ++ textBytes body

/-- C's negative dynamic field width means positive width and left alignment
for every requested conversion and every argument in the supplied carrier. -/
def negativeTextWidth : Prop :=
  ∀ (conv : String), conv ∈ ["d","i","u","x","X","o","e","E","f","F","g","G","a","A","s","c"] →
  ∀ (w : I) (arg : Arg), 0 ≤ w.val →
    sprintf ("%*" ++ conv) [.int (.bits .i64 (-w)), arg] =
      sprintf ("%-*" ++ conv) [.int (.bits .i64 w), arg]

/-- C's negative dynamic precision is equivalent to omitted precision. -/
def negativeStringPrecision : Prop :=
  ∀ (p : I) (gs : List Glyph), p.val < 0 →
    sprintf "%.*s" [.int (.bits .i64 p), .str gs] = sprintf "%s" [.str gs]

/-- Escaping any number of percent signs must retain exactly one per pair. -/
def escapedPercentCount : Prop :=
  ∀ n : Nat, sprintf (String.ofList (List.replicate (2*n) '%')) [] =
    .ok (List.replicate n 37)

/-- POSIX's grouping apostrophe is outside the accepted C-format flag set;
this is a coverage fact, not a failed Julia promise. -/
def apostropheRejected : Prop :=
  ∀ tail : Bytes, parseSpec 39 tail = .error .invalidFormat

/-- The parser's documented flag precedence: '-' disables '0'. -/
def leftDisablesZero : Prop :=
  ∀ (s : Spec) (b : Nat) (tail : Bytes) (r : Spec) (c : Nat) (rest : Bytes),
    parseFlags s b tail = .ok (r,c,rest) →
    r.leftalign = true → r.zero = false

/-- Truncation cannot tear a glyph, over every abstract glyph list and budget. -/
theorem stringPrefix_proof : stringPrefix := by
  intro p gs
  induction gs generalizing p with
  | nil => exact ⟨[], [], rfl, rfl⟩
  | cons g gs ih =>
    by_cases h : p - (g.width : Int) < 0
    · exact ⟨[], g :: gs, rfl, by simp [strLoop, h, textBytes]⟩
    · obtain ⟨kept, rest, hsplit, hout⟩ := ih (p - (g.width : Int))
      refine ⟨g :: kept, rest, ?_, ?_⟩
      · exact congrArg (g :: ·) hsplit
      · simpa [strLoop, h, textBytes] using congrArg (g.bytes ++ ·) hout

/-- Progress toward stringIdentity, independent of finite search. -/
theorem stringFullBody (gs : List Glyph) (p : Int) (hp : (textwidth gs : Int) ≤ p) :
    strLoop p gs = (textBytes gs, p - textwidth gs) := by
  induction gs generalizing p with
  | nil => simp [strLoop, textBytes, textwidth]
  | cons g gs ih =>
    have hwidth : textwidth (g :: gs) = g.width + textwidth gs := by simp [textwidth]
    have hp' : (textwidth gs : Int) ≤ p - g.width := by
      rw [hwidth] at hp
      omega
    have hn : ¬ p - (g.width : Int) < 0 := by omega
    rw [strLoop, ite_eq_right hn, ih (p - g.width) hp']
    simp only [textBytes, List.flatMap_cons, hwidth, Int.natCast_add]
    congr 1
    omega

/-- Byte concatenation preserves the sum of glyph byte lengths. -/
theorem textBytesSize (gs : List Glyph) : (textBytes gs).length = sizeofGlyphs gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simpa [textBytes, sizeofGlyphs, List.length_append] using congrArg (g.bytes.length + ·) ih

/-- A pair of percent bytes emits one literal percent, for any pair count. -/
theorem percentEvenBody (n : Nat) :
    litBytes false (List.replicate (2*n) 37) = (List.replicate n 37, false) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : 2 * (n + 1) = (2*n + 1) + 1 := by omega
    rw [hn, List.replicate_succ, List.replicate_succ]
    change (37 :: (litBytes false (List.replicate (2*n) 37)).1,
      (litBytes false (List.replicate (2*n) 37)).2) = (List.replicate (n+1) 37, false)
    rw [ih]
    rfl

/-- The final percent of a parsed escaped literal may be represented alone;
it is still emitted once. -/
theorem percentOddBody (n : Nat) :
    litBytes false (List.replicate (2*n+1) 37) = (List.replicate (n+1) 37, true) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : 2 * (n + 1) + 1 = (2*n + 1 + 1) + 1 := by omega
    rw [hn, List.replicate_succ, List.replicate_succ]
    change (37 :: (litBytes false (List.replicate (2*n+1) 37)).1,
      (litBytes false (List.replicate (2*n+1) 37)).2) = (List.replicate (n+1+1) 37, true)
    rw [ih]
    rfl

theorem charPrecisionIrrelevant_proof : charPrecisionIrrelevant := by
  intro s g st p
  rfl

theorem putExtent (checked : Bool) (bs : Bytes) (st out : St)
    (h : put checked bs st = .ok out) :
    out.out.length = st.out.length + bs.length := by
  unfold put at h
  split at h
  · have he := Except.ok.inj h
    rw [← he]
    exact List.length_append
  · contradiction

theorem charExtent_proof : charExtent := by
  intro s g st out h
  cases hl : s.leftalign with
  | false =>
    by_cases hw : s.width.val > (g.width : Int)
    · cases hp : put true (rep 32 (s.width.val - g.width)) st with
      | error e => simp [fmtChar, hl, hw, hp, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      | ok mid =>
        have hm := putExtent true (rep 32 (s.width.val - g.width)) st mid hp
        have ho : put true g.bytes mid = .ok out := by
          cases he : put true g.bytes mid <;> simpa [fmtChar, hl, hw, hp, Bind.bind, Except.bind, Pure.pure, Except.pure, he] using h
        have hn := putExtent true g.bytes mid out ho
        simp only [rep, List.length_replicate] at hm
        omega
    · have ho : put true g.bytes st = .ok out := by
        cases he : put true g.bytes st <;> simpa [fmtChar, hl, hw, Bind.bind, Except.bind, Pure.pure, Except.pure, he] using h
      have hn := putExtent true g.bytes st out ho
      omega
  | true =>
    by_cases hw : s.width.val > (g.width : Int)
    · cases hp : put true g.bytes st with
      | error e => simp [fmtChar, hl, hw, hp, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      | ok mid =>
        have hm := putExtent true g.bytes st mid hp
        have ho : put true (rep 32 (s.width.val - g.width)) mid = .ok out := by
          cases he : put true (rep 32 (s.width.val - g.width)) mid <;> simpa [fmtChar, hl, hw, hp, Bind.bind, Except.bind, Pure.pure, Except.pure, he] using h
        have hn := putExtent true (rep 32 (s.width.val - g.width)) mid out ho
        simp only [rep, List.length_replicate] at hn
        omega
    · have ho : put true g.bytes st = .ok out := by
        cases he : put true g.bytes st <;> simpa [fmtChar, hl, hw, Bind.bind, Except.bind, Pure.pure, Except.pure, he] using h
      have hn := putExtent true g.bytes st out ho
      omega

theorem leftDisablesZero_proof : leftDisablesZero := by
  intro s b tail
  induction s, b, tail using parseFlags.induct with
  | case1 tail s b updateOption hnone =>
    intro r c rest h hl
    rw [parseFlags] at h
    dsimp only [updateOption] at hnone
    rw [hnone] at h
    have hr := (Prod.mk.inj (Except.ok.inj h)).1
    rw [← hr] at hl ⊢
    change s.leftalign = true at hl
    change (s.zero && !s.leftalign) = false
    simp [hl]
  | case2 s b updateOption updated hsome =>
    intro r c rest h hl
    rw [parseFlags] at h
    dsimp only [updateOption] at hsome
    rw [hsome] at h
    contradiction
  | case3 s b updateOption d tail updated hsome ih =>
    intro r c rest h hl
    apply ih r c rest
    · rw [parseFlags] at h
      dsimp only [updateOption] at hsome
      rw [hsome] at h
      exact h
    · exact hl

theorem apostropheRejected_proof : apostropheRejected := by
  intro tail
  simp [parseSpec, parseFlags, parseWidth, parseDigits, isDigit, parsePrecision,
    parseLength, finishSpec, accepted, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem stringFieldWidth_refuted : ¬ stringFieldWidth := by
  intro h
  have bad := h (ix 3) (ix 1) [⟨[231,149,140],2⟩] false [32,32]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have wrong : ([32,32] : Bytes) ≠ [32,32,32] := by decide +kernel
  exact wrong bad

theorem negativeTextWidth_refuted : ¬ negativeTextWidth := by
  intro h
  have bad := h "s" (by decide +kernel) (ix 4) (.str [⟨[120],1⟩]) (by decide +kernel)
  have wrong : sprintf "%*s" [.int (.bits .i64 (ix (-4))), .str [⟨[120],1⟩]] ≠
    sprintf "%-*s" [.int (.bits .i64 (ix 4)), .str [⟨[120],1⟩]] := by decide +kernel
  exact wrong bad

/-- Every successful character conversion keeps the existing buffer and the
entire character byte sequence. The only added material is a field-width gap
of spaces, located on the side selected by alignment.
Source: Printf.jl:318-337 and 1003-1006. -/
def charContent : Prop :=
  ∀ (s : Spec) (g : Glyph) (st out : St), fmtChar s g st = .ok out →
    ∃ before after : Bytes,
      out.out = st.out ++ before ++ g.bytes ++ after ∧
      before = List.replicate before.length 32 ∧
      after = List.replicate after.length 32 ∧
      before.length + after.length = max g.width s.width.val.toNat - g.width ∧
      (if s.leftalign then before = [] else after = [])

theorem charPutContent (checked : Bool) (bs : Bytes) (st out : St)
    (h : put checked bs st = .ok out) : out.out = st.out ++ bs := by
  unfold put at h
  split at h
  · have he := Except.ok.inj h
    rw [← he]
  · contradiction

theorem charContent_proven : charContent := by
  intro s g st out h
  cases hl : s.leftalign with
  | false =>
    by_cases hw : s.width.val > (g.width : Int)
    · cases hp : put true (rep 32 (s.width.val - g.width)) st with
      | error e =>
        simp [fmtChar, hl, hw, hp, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      | ok mid =>
        have hm := charPutContent true (rep 32 (s.width.val - g.width)) st mid hp
        have ho : put true g.bytes mid = .ok out := by
          cases he : put true g.bytes mid <;>
            simpa [fmtChar, hl, hw, hp, Bind.bind, Except.bind, Pure.pure, Except.pure, he] using h
        have hn := charPutContent true g.bytes mid out ho
        refine ⟨rep 32 (s.width.val - g.width), [], ?_, ?_, ?_, ?_, ?_⟩
        · simp [hn, hm, List.append_assoc]
        · simp [rep]
        · rfl
        · simp only [rep, List.length_replicate, List.length_nil, Nat.add_zero]
          omega
        · simp [hl]
    · have ho : put true g.bytes st = .ok out := by
        cases he : put true g.bytes st <;>
          simpa [fmtChar, hl, hw, Bind.bind, Except.bind, Pure.pure, Except.pure, he] using h
      have hn := charPutContent true g.bytes st out ho
      refine ⟨[], [], ?_, rfl, rfl, ?_, ?_⟩
      · simpa using hn
      · simp only [List.length_nil]
        omega
      · simp [hl]
  | true =>
    by_cases hw : s.width.val > (g.width : Int)
    · cases hp : put true g.bytes st with
      | error e =>
        simp [fmtChar, hl, hw, hp, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      | ok mid =>
        have hm := charPutContent true g.bytes st mid hp
        have ho : put true (rep 32 (s.width.val - g.width)) mid = .ok out := by
          cases he : put true (rep 32 (s.width.val - g.width)) mid <;>
            simpa [fmtChar, hl, hw, hp, Bind.bind, Except.bind, Pure.pure, Except.pure, he] using h
        have hn := charPutContent true (rep 32 (s.width.val - g.width)) mid out ho
        refine ⟨[], rep 32 (s.width.val - g.width), ?_, rfl, ?_, ?_, ?_⟩
        · simpa [hm] using hn
        · simp [rep]
        · simp only [rep, List.length_replicate, List.length_nil, Nat.zero_add]
          omega
        · simp [hl]
    · have ho : put true g.bytes st = .ok out := by
        cases he : put true g.bytes st <;>
          simpa [fmtChar, hl, hw, Bind.bind, Except.bind, Pure.pure, Except.pure, he] using h
      have hn := charPutContent true g.bytes st out ho
      refine ⟨[], [], ?_, rfl, rfl, ?_, ?_⟩
      · simpa using hn
      · simp only [List.length_nil]
        omega
      · simp [hl]

/-- ASCII, combining accent, CJK wide, emoji, and ordinary spaces. -/
def textGlyphGrid : List Glyph :=
  [⟨[65],1⟩, ⟨[32],1⟩, ⟨[204,129],0⟩,
   ⟨[231,149,140],2⟩, ⟨[240,159,152,128],2⟩]

def textStringGrid : List (List Glyph) :=
  [[]] ++ textGlyphGrid.map (fun g => [g]) ++
  textGlyphGrid.flatMap (fun g => textGlyphGrid.map (fun h => [g,h]))

def textWidthGrid : List Int := [0,1,2,3,4,8]
def textPrecisionGrid : List Int := [-1,0,1,2,3,4,8]

def textFmt (left : Bool) (w p : Int) (gs : List Glyph) : Result Bytes :=
  sprintf (if left then "%-*.*s" else "%*.*s")
    [.int (.big w), .int (.big p), .str gs]

def textExpected (left : Bool) (w p : Int) (gs : List Glyph) : Bytes :=
  let clipped := if p < 0 then gs else textClip p.toNat gs
  let pad := List.replicate (w.natAbs - textwidth clipped) 32
  if left || w < 0 then textBytes clipped ++ pad else pad ++ textBytes clipped

/-- Report only counts and the first case per predicate; the complete grids
are explicit above. This search is not used as a proof. -/
def textSearch : IO Unit := do
  let mut tested := 0
  let mut failed := 0
  let mut nonnegativeFailures := 0
  let mut first : Option (Bool × Int × Int × Bytes × Result Bytes × Bytes) := none
  for left in [false,true] do
    for w in textWidthGrid do
      for p in textPrecisionGrid do
        for gs in textStringGrid do
          tested := tested + 1
          let got := textFmt left w p gs
          let want := textExpected left w p gs
          if got != .ok want then
            failed := failed + 1
            if 0 ≤ w && 0 ≤ p then nonnegativeFailures := nonnegativeFailures + 1
            if first.isNone then first := some (left,w,p,textBytes gs,got,want)
  IO.println s!"Text grid: tested={tested}, mismatches={failed}"
  IO.println s!"Text first mismatch: {repr first}"
  IO.println s!"Text nonnegative-width/precision mismatches={nonnegativeFailures}"
  let percentFailures := (List.range 33).filter (fun n =>
    sprintf (String.ofList (List.replicate (2*n) '%')) [] != .ok (List.replicate n 37))
  IO.println s!"Literal percent counts 0..32 failures={percentFailures}"


#eval textSearch

private def textEntry (id statement source : String) (prop : Lean.Name)
    (status : JuliaLean.Registry.Status) (thm : Option Lean.Name := none)
    (notes : String := "")
    (juliaFns : List String := ["@sprintf", "Printf.format", "%s", "%c"]) : JuliaLean.Registry.Entry :=
  { id := id, juliaFile := "stdlib/Printf/src/Printf.jl",
    juliaFns := juliaFns,
    statement := statement, source := source, status := status, prop := prop,
    thm := thm, notes := notes }

def textEntries : List JuliaLean.Registry.Entry :=
  [textEntry "search-printf-char-extent"
    "Character output has byte length accounting for its textwidth and field width."
    "Printf.jl:318-337,1003-1006" ``charExtent .proven (some ``charExtent_proof),
   textEntry "search-printf-char-content"
    "Every successful character conversion preserves the existing buffer and the entire glyph, with exactly the field-width deficit in spaces on the alignment-selected side."
    "Printf.jl:318-337,1003-1006" ``charContent .proven (some ``charContent_proven)
    (juliaFns := ["@sprintf", "Printf.format", "%c"]),
   textEntry "search-printf-char-precision"
    "Character formatting does not truncate a character when precision changes."
    "Printf.jl:318-337 source invariant" ``charPrecisionIrrelevant .proven
    (some ``charPrecisionIrrelevant_proof),
   textEntry "search-printf-string-prefix"
    "The precision-limited string body is a byte prefix of whole glyphs."
    "Printf.jl:361-365,1003-1006" ``stringPrefix .proven (some ``stringPrefix_proof),
   textEntry "search-printf-string-identity"
    "Plain %s preserves every glyph when size and display width fit Int."
    "Printf.jl:339-377" ``stringIdentity .todo none
    "Full render proof open; stringFullBody is the compiled full-body progress lemma.",
   textEntry "search-printf-string-field-width"
    "String precision truncation is padded to the requested minimum display width."
    "Printf.jl:984,1003-1006; referenced C field-width contract"
    ``stringFieldWidth .refuted (some ``stringFieldWidth_refuted)
    "%*.*s with width 3, precision 1 and CJK character U+754C emits two spaces, not three; the equivalent %3.1s check reproduced on Julia 1.13.2.",
   textEntry "search-printf-negative-text-width"
    "A negative dynamic width means left alignment at its absolute width."
    "Printf.jl:984,1009; referenced C dynamic-width contract"
    ``negativeTextWidth .refuted (some ``negativeTextWidth_refuted)
    "%*s with width -4 and x emits x, not x followed by three spaces; Julia 1.13.2 reproduced."
    ["@sprintf", "Printf.format", "%d", "%i", "%u", "%x", "%X", "%o", "%e", "%E", "%f", "%F", "%g", "%G", "%a", "%A", "%s", "%c"],
   textEntry "search-printf-negative-string-precision"
    "A negative dynamic string precision is treated as omitted precision."
    "Printf.jl:984,1009; referenced C dynamic-precision contract"
    ``negativeStringPrecision .todo none
    "Negative precision error handling is outside the verified output-only scope.",
   textEntry "search-printf-escaped-percent"
    "Any number of doubled percent signs renders the corresponding literal percent signs."
    "Printf.jl:138-152,822-831" ``escapedPercentCount .todo none
    "Literal rendering is proved by percentEvenBody and percentOddBody; parser/composition proof remains.",
   textEntry "search-printf-apostrophe-rejected"
    "The model rejects a leading apostrophe for every remaining specification suffix."
    "Printf.jl:160-181,241" ``apostropheRejected .proven (some ``apostropheRejected_proof)
    "Unsupported POSIX extension, not counted as a Julia defect.",
   textEntry "search-printf-left-disables-zero"
    "Parsing a left-aligned conversion disables zero padding."
    "Printf.jl:178-181" ``leftDisablesZero .proven (some ``leftDisablesZero_proof)]


end JuliaLean.Proofs.Search.printf
