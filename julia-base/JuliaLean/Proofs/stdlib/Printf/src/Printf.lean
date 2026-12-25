import JuliaLean.Core
import JuliaLean.Registry.Types
import JuliaLean.stdlib.Printf.src.Printf
import JuliaLean.Proofs.stdlib.Printf.src.Printf.claims
import JuliaLean.Proofs.stdlib.Printf.src.Printf.refutations
import JuliaLean.Proofs.stdlib.Printf.src.Printf.proofs
import JuliaLean.Reasonable
import JuliaLean.Proofs.Search.printf.DigitLemmas

namespace JuliaLean.Printf

open JuliaLean.Registry

/-- The file every Printf entry is about. -/
private def file : String := "stdlib/Printf/src/Printf.jl"

/-- The duplicate searches run for every Printf entry (issues and PRs). -/
private def queries : String :=
  "queries: printf BigFloat; sprintf BigFloat; Printf mpfr; printf precision negative; printf negative width; " ++
  "printf dynamic width; printf %g exponent; printf %g style; printf %.0d; printf zero precision; printf #x; " ++
  "printf alternate form; printf octal; printf %+x; printf plus unsigned; printf BoundsError; " ++
  "Printf.Format BoundsError; printf %D; printf textwidth; printf ties even; printf %a zero; printf C compatible"

open JuliaLean JuliaLean.Float JuliaLean.Reasonable

private def appendixReasonableBytes (s : Bytes) : Prop :=
  ReasonableInt (s.length : Int) ∧ ∀ b ∈ s, ReasonableInt (b : Int)

private def appendixReasonableGlyph (g : Glyph) : Prop :=
  ReasonableInt (g.width : Int) ∧ appendixReasonableBytes g.bytes

private def appendixReasonableGlyphs (gs : List Glyph) : Prop :=
  ReasonableInt (gs.length : Int) ∧ ∀ g ∈ gs, appendixReasonableGlyph g

private def appendixReasonableArg : Arg → Prop
  | .int v => ReasonableInt v.value
  | .f64 x => ReasonableF64 x
  | .big (.finite _ n d) => ReasonableInt (n : Int) ∧ ReasonableInt (d : Int)
  | .big (.nonfinite x) => ReasonableF64 x
  | .str gs | .sym gs => appendixReasonableGlyphs gs
  | .chr g => appendixReasonableGlyph g

/-- Only the reasonable tier remains to be settled for this recorded full failure. -/
def BigFloatInBoundsReasonable : Prop :=
  ∀ (pre : Bytes) (neg : Bool) (num den : Nat),
    appendixReasonableBytes pre → ReasonableInt (num : Int) → ReasonableInt (den : Int) →
    pre.contains pc = false → 0 < den →
    sprintfB (pre ++ [pc, cf]) [.big (.finite neg num den)] ≠ .error .unsafeWrite

theorem BigFloatInBoundsReasonable_weaken : BigFloatInBounds → BigFloatInBoundsReasonable := by
  intro h pre neg num den _ _ _ hp hd
  apply h pre neg num den hp hd

private def plainFixedSpec : Spec := { conv := cf, precision := ix 6 }

private theorem scanPlainFixed (pre acc : Bytes) (last : Nat)
    (hp : pre.contains pc = false) :
    scanLoop acc last (pre ++ [pc, cf]) = .ok (acc ++ pre ++ [pc], pc, some (cf, [])) := by
  induction pre generalizing acc last with
  | nil => simp [pc, cf, scanLoop]
  | cons b pre ih =>
    have hb : b ≠ 37 := by
      intro he
      subst b
      simp [pc] at hp
    have hp' : pre.contains pc = false := by
      simp [List.contains_cons, pc] at hp ⊢
      exact hp.2
    rw [List.cons_append, scanLoop_cons _ _ _ _ hb, ih _ _ hp']
    simp [List.append_assoc]

private theorem parsePlainFixed (pre : Bytes) (hp : pre.contains pc = false) :
    parseBytes (pre ++ [pc, cf]) = .ok ⟨[pre, []], [plainFixedSpec], 1⟩ := by
  have hs := scanPlainFixed pre [] 0 hp
  have hspec : parseSpec (102 : Nat) [] = .ok (plainFixedSpec, []) := by decide +kernel
  unfold parseBytes
  rw [hs]
  simp [List.length_append, parseRest, hspec, scanLoop, range, pc, cf,
    plainFixedSpec, Spec.nargs, bind, Except.bind, pure, Except.pure]

private theorem rhe_le_succ (n d : Nat) : rhe n d ≤ n + 1 := by
  have hq := Nat.div_le_self n d
  dsimp only [rhe]
  split <;> omega

private theorem plainFixedBody_length (neg : Bool) (n d : Nat)
    (hn : n ≤ 2 ^ 31) :
    (c99FloatBody plainFixedSpec neg n d 6).length ≤ 20 := by
  have hscaled : rheScaled n d 6 ≤ n * 1000000 + 1 := by
    have h : rheScaled n d 6 = rhe (n * 1000000) d := rfl
    rw [h]
    exact rhe_le_succ _ _
  simp only [c99FloatBody, plainFixedSpec, cf, beq_self_eq_true, Bool.true_or,
    ↓reduceIte, show (0 : Nat) < 6 by decide, decide_true, Bool.false_eq_true,
    show (10 : Nat) ^ 6 = 1000000 by decide]
  generalize rheScaled n d 6 = m at hscaled ⊢
  have hwhole : m / 1000000 < 10 ^ 11 := by omega
  have hfrac : m % 1000000 < 10 ^ 6 := Nat.mod_lt _ (by decide)
  have hnd := JuliaLean.Proofs.Search.printf.ndig_le_of_lt_pow
    10 (m / 1000000) (m / 1000000) 11 (by decide) (by decide) hwhole
  have hfd := JuliaLean.Proofs.Search.printf.ndig_le_of_lt_pow
    10 (m % 1000000) (m % 1000000) 6 (by decide) (by decide) hfrac
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil,
    show (6 : Nat) ≠ 0 by decide, List.length_append, List.length_cons,
    padDigits, digits, ndigits, zeros, List.length_replicate,
    JuliaLean.Proofs.Search.printf.lowDigits_length] <;> omega

set_option maxRecDepth 4096 in
private theorem plainFixedArgLength (neg : Bool) (n d : Nat) :
    plengthArg plainFixedSpec (.big (.finite neg n d)) = .ok (ix 320) := by
  have add0 : cadd (ix 0) (ix 309) = .ok (ix 309) := by decide +kernel
  have add6 : cadd (ix 309) (ix 6) = .ok (ix 315) := by decide +kernel
  have add5 : cadd (ix 315) (ix 5) = .ok (ix 320) := by decide +kernel
  have max320 : imax (ix 0) (ix 320) = ix 320 := by decide +kernel
  change (do let l ← cadd (ix 0) (ix 309); let l ← cadd l (ix 6)
             pure (imax (ix 0) (← cadd l (ix 5)))) = .ok (ix 320)
  simp only [add0, add6, add5, max320, ok_bind, pure, Except.pure]

private theorem computelenSingle (s : Spec) (a : Arg) (start l cap : I)
    (hw : s.dynamicWidth = false) (hp : s.dynamicPrecision = false)
    (hl : plengthArg s a = .ok l) (hc : cadd start l = .ok cap) :
    computelen.go [s] [a] start = .ok cap := by
  rw [computelen.go]
  simp only [rmdynamic_static s _ hw hp, ok_bind, hl, hc]
  rw [computelen.go]
  rfl

private theorem computelenLiteral1 (pre : Bytes) (s : Spec) (a : Arg) (l cap : I)
    (hw : s.dynamicWidth = false) (hp : s.dynamicPrecision = false)
    (hl : plengthArg s a = .ok l) (hc : cadd (ix (pre.length : Int)) l = .ok cap) :
    computelen ⟨[pre, []], [s], 1⟩ [a] = .ok cap := by
  have hsum : (([pre, []] : List Bytes).map List.length).sum = pre.length := by simp
  have hinit := congrArg (fun n : Nat => computelen.go [s] [a] (ix (n : Int))) hsum
  exact hinit.trans (computelenSingle s a _ l cap hw hp hl hc)

private theorem plainFixedCapacity (pre : Bytes) (neg : Bool) (n d : Nat)
    (hpLen : pre.length ≤ 2 ^ 31) :
    computelen ⟨[pre, []], [plainFixedSpec], 1⟩ [.big (.finite neg n d)] =
        .ok (ix ((pre.length : Int) + 320)) := by
  have hpVal : (ix (pre.length : Int)).val = pre.length := ix_val _ (by omega) (by omega)
  have h320 : (ix 320).val = 320 := ix_val _ (by decide) (by decide)
  have hl : -9223372036854775808 ≤ (ix (pre.length : Int)).val + (ix 320).val := by
    rw [hpVal, h320]
    omega
  have hh : (ix (pre.length : Int)).val + (ix 320).val ≤ 9223372036854775807 := by
    rw [hpVal, h320]
    omega
  have hc := cadd_ok (ix (pre.length : Int)) (ix 320) hl hh
  rw [hpVal, h320] at hc
  exact computelenLiteral1 _ _ _ _ _ rfl rfl (plainFixedArgLength _ _ _) hc

private theorem plainFixedRender (neg : Bool) (n d : Nat) :
    c99Float plainFixedSpec neg n d = .ok (c99FloatBody plainFixedSpec neg n d 6) := by
  change (Except.ok (c99Pad plainFixedSpec _) : Result Bytes) = _
  unfold c99Pad
  rw [if_pos (by change 0 - (List.length _ : Int) ≤ 0; omega)]
  have hprec : plainFixedSpec.precision.val = 6 := by decide +kernel
  rw [hprec, if_neg (by decide : ¬ (6 : Int) < 0)]
  rfl

private theorem plainFixedWrite (neg : Bool) (n d : Nat) (front rendered : Bytes)
    (cap : Nat) (hc : front.length + rendered.length < cap)
    (hout : c99Float plainFixedSpec neg n d = .ok rendered) :
    fmtArg plainFixedSpec (.big (.finite neg n d)) ⟨front, cap⟩ =
      .ok ⟨front ++ rendered, cap⟩ := by
  have h : (rendered.length : Int) < (cap : Int) - (front.length + 1 : Nat) + 1 := by omega
  have h' : ¬ (cap : Int) - (front.length + 1 : Nat) + 1 < rendered.length := by omega
  unfold fmtArg
  simp only [show isChars plainFixedSpec.conv = false by decide,
    show isStrings plainFixedSpec.conv = false by decide,
    show isInts plainFixedSpec.conv = false by decide,
    show isFloats plainFixedSpec.conv = true by decide, Bool.false_eq_true, ↓reduceIte,
    fmtFloat, toFloat, ok_bind, fmtBigFloat, hout, if_neg h', if_pos h]

private theorem plainFixedFormatOk (pre rendered : Bytes) (neg : Bool) (n d : Nat)
    (len : I) (hc : pre.length + rendered.length < len.val)
    (hlen : computelen ⟨[pre, []], [plainFixedSpec], 1⟩ [.big (.finite neg n d)] = .ok len)
    (hout : c99Float plainFixedSpec neg n d = .ok rendered) :
    format ⟨[pre, []], [plainFixedSpec], 1⟩ [.big (.finite neg n d)] =
      .ok ((litBytes false pre).1 ++ rendered) := by
  let front := (litBytes false pre).1
  have hLit : front.length ≤ pre.length := litBytes_length false pre
  have hFirst : put true front ⟨[], len.val.toNat⟩ = .ok ⟨front, len.val.toNat⟩ := by
    rw [put_ok _ _ _ (by simp only [List.length_nil, Nat.zero_add]; omega), List.nil_append]
  have hLast : put true [] ⟨front ++ rendered, len.val.toNat⟩ =
      .ok ⟨front ++ rendered, len.val.toNat⟩ := by
    rw [put_ok _ _ _ (by simp only [List.length_append, List.length_nil, Nat.add_zero]; omega),
      List.append_nil]
  have hwrite := plainFixedWrite neg n d front rendered len.val.toNat (by omega) hout
  simp only [format, List.length_singleton, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hlen, ok_bind, if_neg (show ¬ len.val < 0 by omega), List.headD, List.tail,
    formatLoop, rmdynamic_static plainFixedSpec _ rfl rfl, litBytes,
    pure, Except.pure]
  change (do
    let st ← put true front ⟨[], len.val.toNat⟩
    let st ← (do
      let st ← fmtArg plainFixedSpec (.big (.finite neg n d)) st
      let st ← put true [] st
      (Except.ok st : Result St))
    (Except.ok st.out : Result Bytes)) = .ok (front ++ rendered)
  simp only [hFirst, ok_bind, hwrite, hLast]

theorem BigFloatInBoundsReasonable_proven : BigFloatInBoundsReasonable := by
  intro pre neg n d hpre hn _ hp _
  let body := c99FloatBody plainFixedSpec neg n d 6
  let len := ix ((pre.length : Int) + 320)
  have hpLen : pre.length ≤ 2 ^ 31 := hpre.1
  have hlen : len.val = (pre.length : Int) + 320 := ix_val _ (by omega) (by omega)
  have hBody : body.length ≤ 20 := plainFixedBody_length neg n d hn
  have hcap : pre.length + body.length < len.val := by rw [hlen]; omega
  have hFormat := plainFixedFormatOk pre body neg n d len hcap
    (plainFixedCapacity pre neg n d hpLen) (plainFixedRender neg n d)
  rw [sprintfB, parsePlainFixed pre hp, ok_bind, hFormat]
  intro he
  cases he

/-- Width and both rational fields are input integers. -/
def BigFloatWidthReasonable : Prop :=
  ∀ (W : Nat) (neg : Bool) (num den : Nat),
    ReasonableInt (W : Int) → ReasonableInt (num : Int) → ReasonableInt (den : Int) →
    0 < den →
    sprintfB ([pc] ++ dec W ++ [cf]) [.big (.finite neg num den)] =
      c99Float {conv := cf, width := ix W, precision := ix 6} neg num den

theorem BigFloatWidthReasonable_weaken : BigFloatWidth → BigFloatWidthReasonable := by
  intro h W neg num den _ _ _ hd
  apply h W neg num den hd

theorem BigFloatWidthReasonable_refuted : ¬ BigFloatWidthReasonable := by
  intro h
  exact absurd (h 320 false 2 1 (by decide) (by decide) (by decide) (by decide))
    (by decide +kernel)

def IntDigitsInBoundsReasonable : Prop :=
  ∀ (c : Nat) (p : Int) (t : IntTy) (x : JInt t),
    ReasonableInt (c : Int) → ReasonableInt p → ReasonableJInt x → isInts c = true →
    sprintfB [pc, dot, star, c] [iarg p, intArg x] ≠ .error .unsafeWrite

theorem IntDigitsInBoundsReasonable_weaken : IntDigitsInBounds → IntDigitsInBoundsReasonable := by
  intro h c p t x _ _ _ hc
  apply h c p t x hc

theorem IntDigitsInBoundsReasonable_refuted : ¬ IntDigitsInBoundsReasonable := by
  intro h
  exact h cd (-6) .i64 (ix 42) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)

def NegativePrecisionReasonable : Prop :=
  ∀ (p : Int) (s : Bytes), ReasonableInt p → appendixReasonableBytes s →
    (∀ b ∈ s, b < 128) → p < 0 →
    sprintfB [pc, dot, star, cs] [iarg p, asciiArg s] = sprintfB [pc, cs] [asciiArg s]

theorem NegativePrecisionReasonable_weaken : NegativePrecision → NegativePrecisionReasonable := by
  intro h p s _ _ hs hp
  apply h p s hs hp

theorem NegativePrecisionReasonable_refuted : ¬ NegativePrecisionReasonable := by
  intro h
  have hs : appendixReasonableBytes [104, 101, 108, 108, 111] := by
    simp [appendixReasonableBytes, ReasonableInt]
  exact absurd (h (-2) [104, 101, 108, 108, 111] (by decide) hs
    (by decide) (by decide)) (by decide +kernel)

def NegativeWidthReasonable : Prop :=
  ∀ (w : Nat) (t : IntTy) (x : JInt t),
    ReasonableInt (w : Int) → ReasonableJInt x → 0 < w →
    sprintfB [pc, star, cd] [iarg (-(w : Int)), intArg x] =
      sprintfB ([pc, minusC] ++ dec w ++ [cd]) [intArg x]

theorem NegativeWidthReasonable_weaken : NegativeWidth → NegativeWidthReasonable := by
  intro h w t x _ _ hw
  apply h w t x hw

theorem NegativeWidthReasonable_refuted : ¬ NegativeWidthReasonable := by
  intro h
  exact absurd (h 5 .i64 (ix 42) (by decide) (by decide) (by decide)) (by decide +kernel)

def GeneralStyleReasonable : Prop :=
  ∀ (P : Nat) (x : F64), ReasonableInt (P : Int) → ReasonableF64 x →
    0 < P → F64.isfinite x = true →
    sprintfB ([pc, dot] ++ dec P ++ [cg]) [.f64 x] =
      .ok (c99FloatBody {conv := cg} (F64.signbit x) (F64.toRat x).1.natAbs (F64.toRat x).2 P)

theorem GeneralStyleReasonable_weaken : GeneralStyle → GeneralStyleReasonable := by
  intro h P x _ _ hp hx
  apply h P x hp hx

theorem GeneralStyleReasonable_refuted : ¬ GeneralStyleReasonable := by
  intro h
  exact absurd (h 3 (F64.ofBits 0x408f3c0000000000) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel)

def HexZeroPrefixReasonable : Prop :=
  ∀ (c : Nat) (t : IntTy) (x : JInt t),
    ReasonableInt (c : Int) → ReasonableJInt x → c ∈ [cx, cX] → x.val = 0 →
    sprintfB [pc, hashC, c] [intArg x] = .ok [48]

theorem HexZeroPrefixReasonable_weaken : HexZeroPrefix → HexZeroPrefixReasonable := by
  intro h c t x _ _ hc hx
  apply h c t x hc hx

theorem HexZeroPrefixReasonable_refuted : ¬ HexZeroPrefixReasonable := by
  intro h
  exact absurd (h cx .u32 (JInt.lit .u32 0) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel)

def HexZeroHashReasonable : Prop :=
  ∀ x : F64, ReasonableF64 x → F64.iszero x = true →
    (sprintfB [pc, hashC, ca] [.f64 x]).map (·.contains 46) = .ok true

theorem HexZeroHashReasonable_weaken : HexZeroHash → HexZeroHashReasonable := by
  intro h x _ hx
  apply h x hx

theorem HexZeroHashReasonable_refuted : ¬ HexZeroHashReasonable := by
  intro h
  exact absurd (h (F64.ofBits 0) (by decide) (by decide)) (by decide +kernel)

def FormatErrorsAreInvalidFormatReasonable : Prop :=
  ∀ (f : Bytes) (e : Error), appendixReasonableBytes f →
    parseBytes f = .error e → e = .invalidFormat

theorem FormatErrorsAreInvalidFormatReasonable_weaken :
    FormatErrorsAreInvalidFormat → FormatErrorsAreInvalidFormatReasonable := by
  intro h f e _ he
  apply h f e he

theorem FormatErrorsAreInvalidFormatReasonable_refuted : ¬ FormatErrorsAreInvalidFormatReasonable := by
  intro h
  have hf : appendixReasonableBytes [37, 49] := by
    simp [appendixReasonableBytes, ReasonableInt]
  exact absurd (h [37, 49] (.julia .boundsError) hf (by decide +kernel)) (by decide)

def IntegerZeroPrecisionReasonable : Prop :=
  ∀ (c : Nat) (t : IntTy) (x : JInt t),
    ReasonableInt (c : Int) → ReasonableJInt x → isInts c = true → x.val = 0 →
    sprintfB [pc, dot, zeroC, c] [intArg x] = .ok []

theorem IntegerZeroPrecisionReasonable_weaken : IntegerZeroPrecision → IntegerZeroPrecisionReasonable := by
  intro h c t x _ _ hc hx
  apply h c t x hc hx

theorem IntegerZeroPrecisionReasonable_refuted : ¬ IntegerZeroPrecisionReasonable := by
  intro h
  exact absurd (h cd .u32 (JInt.lit .u32 0) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel)

def OctalHashPrecisionReasonable : Prop :=
  ∀ (P : Nat) (t : IntTy) (x : JInt t),
    ReasonableInt (P : Int) → ReasonableJInt x → 0 < x.val →
    sprintfB ([pc, hashC, dot] ++ dec P ++ [co]) [intArg x] =
      .ok (zeros (max P (ndigits 8 x.val.natAbs + 1) - ndigits 8 x.val.natAbs) ++
        digits 8 false x.val.natAbs)

theorem OctalHashPrecisionReasonable_weaken : OctalHashPrecision → OctalHashPrecisionReasonable := by
  intro h P t x _ _ hx
  apply h P t x hx

theorem OctalHashPrecisionReasonable_refuted : ¬ OctalHashPrecisionReasonable := by
  intro h
  exact absurd (h 5 .u32 (JInt.lit .u32 1) (by decide) (by decide) (by decide))
    (by decide +kernel)

def PlusUnsignedReasonable : Prop :=
  ∀ (c fl : Nat) (t : IntTy) (x : JInt t),
    ReasonableInt (c : Int) → ReasonableInt (fl : Int) → ReasonableJInt x →
    c ∈ [co, cu, cx, cX] → fl ∈ [plusC, spaceC] → 0 ≤ x.val →
    sprintfB [pc, fl, c] [intArg x] = sprintfB [pc, c] [intArg x]

theorem PlusUnsignedReasonable_weaken : PlusUnsigned → PlusUnsignedReasonable := by
  intro h c fl t x _ _ _ hc hf hx
  apply h c fl t x hc hf hx

theorem PlusUnsignedReasonable_refuted : ¬ PlusUnsignedReasonable := by
  intro h
  exact absurd (h cx plusC .i64 (ix 42) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by decide +kernel)

def TiesAwayReasonable : Prop :=
  ∀ (P : Nat) (x : F64), ReasonableInt (P : Int) → ReasonableF64 x →
    F64.isfinite x = true → halfway x P = true →
    sprintfB ([pc, dot] ++ dec P ++ [cf]) [.f64 x] = .ok (fixedAway x P)

theorem TiesAwayReasonable_weaken : TiesAway → TiesAwayReasonable := by
  intro h P x _ _ hx hh
  apply h P x hx hh

theorem TiesAwayReasonable_refuted : ¬ TiesAwayReasonable := by
  intro h
  exact absurd (h 0 (F64.ofBits 0x3fe0000000000000) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel)

def AcceptedHaveMethodsReasonable : Prop :=
  ∀ (f : Bytes) (F : Format), appendixReasonableBytes f → parseBytes f = .ok F →
    ∀ s ∈ F.formats, ∀ a : Arg, appendixReasonableArg a →
      plengthArg s a ≠ .error (.julia (.methodError "plength"))

theorem AcceptedHaveMethodsReasonable_weaken : AcceptedHaveMethods → AcceptedHaveMethodsReasonable := by
  intro h f F _ hf s hs a _
  apply h f F hf s hs a

theorem AcceptedHaveMethodsReasonable_refuted : ¬ AcceptedHaveMethodsReasonable := by
  intro h
  have hf : appendixReasonableBytes [37, 68] := by
    simp [appendixReasonableBytes, ReasonableInt]
  have hp : parseBytes [37, 68] = .ok ⟨[[], []], [{conv := 68}], 1⟩ := by decide +kernel
  have ha : appendixReasonableArg (iarg 1) := by
    change ReasonableInt 1
    decide
  exact h _ _ hf hp {conv := 68} (by simp) (iarg 1) ha (by decide +kernel)

def StringFieldWidthReasonable : Prop :=
  ∀ (W P : Nat) (gs : List Glyph),
    ReasonableInt (W : Int) → ReasonableInt (P : Int) → appendixReasonableGlyphs gs →
    ∃ k, sprintfB ([pc] ++ dec W ++ [dot] ++ dec P ++ [cs]) [.str gs] =
      .ok (List.replicate (W - textwidth (gs.take k)) 32 ++ (gs.take k).flatMap Glyph.bytes)

theorem StringFieldWidthReasonable_weaken : StringFieldWidth → StringFieldWidthReasonable := by
  intro h W P gs _ _ _
  apply h W P gs

theorem StringFieldWidthReasonable_refuted : ¬ StringFieldWidthReasonable := by
  intro h
  have hg : appendixReasonableGlyphs [glyphNi] := by
    simp [appendixReasonableGlyphs, appendixReasonableGlyph, appendixReasonableBytes,
      glyphNi, ReasonableInt]
  obtain ⟨k, hk⟩ := h 5 1 [glyphNi] (by decide) (by decide) hg
  cases k with
  | zero => exact absurd hk (by decide +kernel)
  | succ k =>
    simp only [List.take_succ_cons, List.take_nil] at hk
    exact absurd hk (by decide +kernel)

def ZeroFlagPrecisionReasonable : Prop :=
  ∀ (W P : Nat) (t : IntTy) (x : JInt t),
    ReasonableInt (W : Int) → ReasonableInt (P : Int) → ReasonableJInt x →
    sprintfB ([pc, zeroC] ++ dec W ++ [dot] ++ dec P ++ [cd]) [intArg x] =
      sprintfB ([pc] ++ dec W ++ [dot] ++ dec P ++ [cd]) [intArg x]

theorem ZeroFlagPrecisionReasonable_weaken : ZeroFlagPrecision → ZeroFlagPrecisionReasonable := by
  intro h W P t x _ _ _
  apply h W P t x

theorem ZeroFlagPrecisionReasonable_refuted : ¬ ZeroFlagPrecisionReasonable := by
  intro h
  exact absurd (h 5 0 .i32 (JInt.lit .i32 3) (by decide) (by decide) (by decide))
    (by decide +kernel)

/-- Registry entries of this area. -/
def entries : List Entry := [
  -- proven
  { id := "printf-flags-any-order", juliaFile := file
    juliaFns := ["Printf.Format(::AbstractString)"]
    statement := "The flags - + space 0 # may appear in any order and repeat; the parsed Spec records each one, with 0 ignored after -."
    source := "C99 7.19.6.1p4,p6; Printf.jl:160-181", status := .proven
    prop := ``FlagsAnyOrder, thm := some ``flagsAnyOrder_proven },
  { id := "printf-literal-percent", juliaFile := file
    juliaFns := ["Printf.Format(::AbstractString)", "Printf.format(::Printf.Format)"]
    statement := "A format string without conversions prints its text, with each %% written as %, for every text below 2^40 bytes."
    source := "C99 7.19.6.1p8 (% conversion); Printf.jl:138-153,822-831", status := .proven
    prop := ``LiteralPercent, thm := some ``literalPercent_proven },
  { id := "printf-char-width", juliaFile := file
    juliaFns := ["Printf.fmt(buf, pos, arg, ::Spec{<:Chars})", "Printf.plength"]
    statement := "@sprintf(\"%Wc\", c) and @sprintf(\"%-Wc\", c) are c padded with spaces to W textwidth columns, inside the computed buffer."
    source := "C99 7.19.6.1p4 (field width); Printf.jl:1002-1006 (textwidth)", status := .proven
    prop := ``CharWidth, thm := some ``charWidth_proven },
  { id := "printf-string-width", juliaFile := file
    juliaFns := ["Printf.fmt(buf, pos, arg, ::Spec{<:Strings})", "Printf.plength"]
    statement := "@sprintf(\"%Ws\", s) and @sprintf(\"%-Ws\", s) are s padded with spaces to W textwidth columns, inside the computed buffer."
    source := "C99 7.19.6.1p4 (field width); Printf.jl:1002-1006 (textwidth)", status := .proven
    prop := ``StringWidth, thm := some ``stringWidth_proven },
  -- refuted
  { id := "printf-bigfloat-buffer-overflow", juliaFile := file
    juliaFns := ["Printf.format", "Printf.fmt(buf, pos, arg, ::Spec{<:Floats})"]
    statement := "Printing a finite BigFloat with %f after literal text never stores outside the buffer format allocated."
    source := "invariant (safe Julia code does not write out of bounds); Printf.jl:504-519", status := .refuted
    prop := ``BigFloatInBounds, thm := some ``bigFloatInBounds_refuted
    rprop := some ``BigFloatInBoundsReasonable, rweaken := some ``BigFloatInBoundsReasonable_weaken,
    rstatus := .proven, rthm := some ``BigFloatInBoundsReasonable_proven,
    issue := "none found; related #44823 (open), #22126 (closed). " ++ queries
    notes := "\"a\"^100 then %f of a BigFloat with 401 integer digits: resize!(buf, 409) but mpfr_snprintf writes 409 bytes from index 101. The reproducer uses big\"1e400\" (same output length); its result differs from byte 410. Same in both versions." },
  { id := "printf-bigfloat-exact-fit-nul", juliaFile := file
    juliaFns := ["Printf.format", "Printf.fmt(buf, pos, arg, ::Spec{<:Floats})"]
    statement := "@sprintf(\"%Wf\", x) for a finite BigFloat x equals the C99 (MPFR) text of x with field width W."
    source := "C99 7.19.6.1p4,p8; Printf.jl:68 (C printf-compatible)", status := .refuted
    prop := ``BigFloatWidth, thm := some ``bigFloatWidth_refuted
    rprop := some ``BigFloatWidthReasonable, rweaken := some ``BigFloatWidthReasonable_weaken, rstatus := .refuted, rthm := some ``BigFloatWidthReasonable_refuted,
    issue := "none found; related #22126 (closed, same symptom before the 2020 rewrite). " ++ queries
    notes := "@sprintf(\"%320f\", big\"2.0\") ends in NUL: the output exactly fills the 320 reserved bytes, and snprintf stores 319 characters plus NUL (Printf.jl:510 tests > instead of >=). Same in both versions." },
  { id := "printf-negative-precision-int-oob", juliaFile := file
    juliaFns := ["Printf.format", "Printf.plength(::Spec{<:Ints}, x)", "Printf.fmt(buf, pos, arg, ::Spec{<:Ints})"]
    statement := "Integer conversions with a dynamic precision (%.*d etc.) never store outside the buffer format allocated."
    source := "C99 7.19.6.1p5 (negative precision is omitted); invariant (no out-of-bounds stores)", status := .refuted
    prop := ``IntDigitsInBounds, thm := some ``intDigitsInBounds_refuted
    rprop := some ``IntDigitsInBoundsReasonable, rweaken := some ``IntDigitsInBoundsReasonable_weaken, rstatus := .refuted, rthm := some ``IntDigitsInBoundsReasonable_refuted,
    issue := "none found. " ++ queries
    notes := "@sprintf(\"%.*d\", -6, 42) == \"4\\0\": plength gives max(0, -6 + 2 + 5) = 1 byte and the @inbounds digit loop stores 2. With --check-bounds=yes, %.*d with -24 and typemax(Int64) throws BoundsError. Same in both versions." },
  { id := "printf-dynamic-negative-precision", juliaFile := file
    juliaFns := ["Printf.format", "Printf.rmdynamic", "Printf.fmt(buf, pos, arg, ::Spec{<:Strings})"]
    statement := "For every negative p and ASCII string s, @sprintf(\"%.*s\", p, s) == @sprintf(\"%s\", s)."
    source := "C99 7.19.6.1p5: a negative precision argument is taken as if the precision were omitted", status := .refuted
    prop := ``NegativePrecision, thm := some ``negativePrecision_refuted
    rprop := some ``NegativePrecisionReasonable, rweaken := some ``NegativePrecisionReasonable_weaken, rstatus := .refuted, rthm := some ``NegativePrecisionReasonable_refuted,
    issue := "none found. " ++ queries
    notes := "@sprintf(\"%.*s\", -2, \"hello\") throws BoundsError. Floats: 1.13.2 prints \"0\" for %.*f with -1 and 0.5, master throws ArgumentError from Ryu (the model mirrors master)." },
  { id := "printf-dynamic-negative-width", juliaFile := file
    juliaFns := ["Printf.format", "Printf.rmdynamic"]
    statement := "For w > 0, @sprintf(\"%*d\", -w, x) == @sprintf(\"%-wd\", x)."
    source := "C99 7.19.6.1p5: a negative field width is a - flag and a positive width", status := .refuted
    prop := ``NegativeWidth, thm := some ``negativeWidth_refuted
    rprop := some ``NegativeWidthReasonable, rweaken := some ``NegativeWidthReasonable_weaken, rstatus := .refuted, rthm := some ``NegativeWidthReasonable_refuted,
    issue := "none found. " ++ queries
    notes := "@sprintf(\"%*d\", -5, 42) == \"42\", @sprintf(\"%-5d\", 42) == \"42   \". Same for %*s and %*f. Same in both versions." },
  { id := "printf-general-style-rounding", juliaFile := file
    juliaFns := ["Printf.fmt(buf, pos, arg, ::Spec{<:Floats})"]
    statement := "For P >= 1 and finite x, @sprintf(\"%.Pg\", x) chooses style f or e from the exponent of the style-e conversion with precision P - 1, as C99 does."
    source := "C99 7.19.6.1p8 (g); Printf.jl:530 (\"C11-compliant general format\")", status := .refuted
    prop := ``GeneralStyle, thm := some ``generalStyle_refuted
    rprop := some ``GeneralStyleReasonable, rweaken := some ``GeneralStyleReasonable_weaken, rstatus := .refuted, rthm := some ``GeneralStyleReasonable_refuted,
    issue := "none found; related #14360, #43129 (closed), PR #40689 (merged). " ++ queries
    notes := "@sprintf(\"%.3g\", 999.5) == \"1000\" (C: \"1e+03\"); @sprintf(\"%g\", 9.999999e-5) == \"1e-04\" (C: \"0.0001\"). Printf.jl:533 rounds to P + 1 digits. Same in both versions." },
  { id := "printf-hex-alternate-zero", juliaFile := file
    juliaFns := ["Printf.fmt(buf, pos, arg, ::Spec{<:Ints})"]
    statement := "@sprintf(\"%#x\", 0) and @sprintf(\"%#X\", 0) are \"0\" for zero of every integer type."
    source := "C99 7.19.6.1p6 (#: a nonzero result has 0x prefixed)", status := .refuted
    prop := ``HexZeroPrefix, thm := some ``hexZeroPrefix_refuted
    rprop := some ``HexZeroPrefixReasonable, rweaken := some ``HexZeroPrefixReasonable_weaken, rstatus := .refuted, rthm := some ``HexZeroPrefixReasonable_refuted,
    issue := "none found. " ++ queries
    notes := "Prints \"0x0\"; stdlib/Printf/test/runtests.jl:656-657 assert this, so P3. Same in both versions." },
  { id := "printf-hex-zero-alternate-point", juliaFile := file
    juliaFns := ["Printf.fmt(buf, pos, arg, ::Spec{<:Floats})"]
    statement := "@sprintf(\"%#a\", x) contains a decimal point for x = 0.0 and x = -0.0."
    source := "C99 7.19.6.1p6 (# with a/A: always a decimal-point character)", status := .refuted
    prop := ``HexZeroHash, thm := some ``hexZeroHash_refuted
    rprop := some ``HexZeroHashReasonable, rweaken := some ``HexZeroHashReasonable_weaken, rstatus := .refuted, rthm := some ``HexZeroHashReasonable_refuted,
    issue := "none found. " ++ queries
    notes := "@sprintf(\"%#a\", 0.0) == \"0x0p+0\": the zero branch (Printf.jl:581-596) ignores hash. Same in both versions." },
  { id := "printf-incomplete-bounds", juliaFile := file
    juliaFns := ["Printf.Format(::AbstractString)"]
    statement := "Printf.Format(f) either succeeds or throws InvalidFormatStringError, for every format string f."
    source := "invariant of Format validation, Printf.jl:143-241; stdlib/Printf/test/runtests.jl:359-361", status := .refuted
    prop := ``FormatErrorsAreInvalidFormat, thm := some ``formatErrorsAreInvalidFormat_refuted
    rprop := some ``FormatErrorsAreInvalidFormatReasonable, rweaken := some ``FormatErrorsAreInvalidFormatReasonable_weaken, rstatus := .refuted, rthm := some ``FormatErrorsAreInvalidFormatReasonable_refuted,
    issue := "PR #62674 (open) fixes it. " ++ queries
    notes := "Format(\"%1\"), Format(\"%5\"), Format(\"%*\") throw BoundsError (Printf.jl:188,193 read past the end). Same in both versions." },
  { id := "printf-integer-zero-precision", juliaFile := file
    juliaFns := ["Printf.fmt(buf, pos, arg, ::Spec{<:Ints})"]
    statement := "%.0d %.0i %.0o %.0u %.0x %.0X print no characters for a zero value of every integer type."
    source := "C99 7.19.6.1p8 (a zero value with precision zero is no characters)", status := .refuted
    prop := ``IntegerZeroPrecision, thm := some ``integerZeroPrecision_refuted
    rprop := some ``IntegerZeroPrecisionReasonable, rweaken := some ``IntegerZeroPrecisionReasonable_weaken, rstatus := .refuted, rthm := some ``IntegerZeroPrecisionReasonable_refuted,
    issue := "none found. " ++ queries
    notes := "All six print \"0\" (ndigits(..., pad=1) at Printf.jl:391). Same in both versions." },
  { id := "printf-octal-alternate-precision", juliaFile := file
    juliaFns := ["Printf.fmt(buf, pos, arg, ::Spec{<:Ints})"]
    statement := "For x > 0, @sprintf(\"%#.Po\", x) is the octal digits of x padded with zeros to max(P, ndigits + 1) digits."
    source := "C99 7.19.6.1p6 (# with o increases the precision only if necessary)", status := .refuted
    prop := ``OctalHashPrecision, thm := some ``octalHashPrecision_refuted
    rprop := some ``OctalHashPrecisionReasonable, rweaken := some ``OctalHashPrecisionReasonable_weaken, rstatus := .refuted, rthm := some ``OctalHashPrecisionReasonable_refuted,
    issue := "none found. " ++ queries
    notes := "@sprintf(\"%#.5o\", UInt32(1)) == \"000001\" (C: \"00001\"); also %#o of 0 is \"00\" (tested in runtests.jl:655). Same in both versions." },
  { id := "printf-plus-unsigned", juliaFile := file
    juliaFns := ["Printf.fmt(buf, pos, arg, ::Spec{<:Ints})"]
    statement := "For x >= 0 and c in o u x X, the + and space flags do not change @sprintf(\"%c\", x)."
    source := "C99 7.19.6.1p6 (+ and space apply to signed conversions)", status := .refuted
    prop := ``PlusUnsigned, thm := some ``plusUnsigned_refuted
    rprop := some ``PlusUnsignedReasonable, rweaken := some ``PlusUnsignedReasonable_weaken, rstatus := .refuted, rthm := some ``PlusUnsignedReasonable_refuted,
    issue := "none found. " ++ queries
    notes := "@sprintf(\"%+x\", 42) == \"+2a\"; asserted by stdlib/Printf/test/runtests.jl:617-621, so P3. Same in both versions." },
  { id := "printf-tie-rounding-doc", juliaFile := file
    juliaFns := ["Printf.@printf"]
    statement := "For finite x exactly halfway between two P-decimal strings, @sprintf(\"%.Pf\", x) is the one further from zero."
    source := "Printf.jl:989-991 (@printf caveat)", status := .refuted
    prop := ``TiesAway, thm := some ``tiesAway_refuted
    rprop := some ``TiesAwayReasonable, rweaken := some ``TiesAwayReasonable_weaken, rstatus := .refuted, rthm := some ``TiesAwayReasonable_refuted,
    issue := "none found. " ++ queries
    notes := "@sprintf(\"%.0f\", 0.5) == \"0\"; ties go to even, as the docstring's own example (Printf.jl:998-999) shows. Documentation bug, P3." },
  { id := "printf-uppercase-integer-dispatch", juliaFile := file
    juliaFns := ["Printf.Format(::AbstractString)", "Printf.format", "Printf.plength"]
    statement := "Every conversion Printf.Format accepts has a plength/fmt method, so formatting does not throw MethodError for it."
    source := "invariant; Printf.jl:241 (accepted set) and 14 (Ints)", status := .refuted
    prop := ``AcceptedHaveMethods, thm := some ``acceptedHaveMethods_refuted
    rprop := some ``AcceptedHaveMethodsReasonable, rweaken := some ``AcceptedHaveMethodsReasonable_weaken, rstatus := .refuted, rthm := some ``AcceptedHaveMethodsReasonable_refuted,
    issue := "none found; related #41078 (closed, %n). " ++ queries
    notes := "Format(\"%D\"), \"%O\", \"%U\" succeed; format(f, 1) throws MethodError. Same in both versions." },
  { id := "printf-wide-precision-padding", juliaFile := file
    juliaFns := ["Printf.fmt(buf, pos, arg, ::Spec{<:Strings})"]
    statement := "@sprintf(\"%W.Ps\", s) is a whole-character prefix of s padded with spaces to W textwidth columns."
    source := "C99 7.19.6.1p4 (minimum field width); Printf.jl:1002-1006 (textwidth widths)", status := .refuted
    prop := ``StringFieldWidth, thm := some ``stringFieldWidth_refuted
    rprop := some ``StringFieldWidthReasonable, rweaken := some ``StringFieldWidthReasonable_weaken, rstatus := .refuted, rthm := some ``StringFieldWidthReasonable_refuted,
    issue := "none found; related #41068 (closed). " ++ queries
    notes := "@sprintf(\"%5.1s\", \"你\") is four spaces (4 columns). Same in both versions." },
  { id := "printf-zero-flag-zero-precision", juliaFile := file
    juliaFns := ["Printf.Format(::AbstractString)", "Printf.rmdynamic"]
    statement := "For integer conversions with a precision, the 0 flag is ignored: @sprintf(\"%0W.Pd\", x) == @sprintf(\"%W.Pd\", x)."
    source := "C99 7.19.6.1p6 (0 flag ignored when a precision is specified)", status := .refuted
    prop := ``ZeroFlagPrecision, thm := some ``zeroFlagPrecision_refuted
    rprop := some ``ZeroFlagPrecisionReasonable, rweaken := some ``ZeroFlagPrecisionReasonable_weaken, rstatus := .refuted, rthm := some ``ZeroFlagPrecisionReasonable_refuted,
    issue := "none found. " ++ queries
    notes := "@sprintf(\"%05.0d\", Int32(3)) == \"00003\" (C: \"    3\"); positive precisions are handled (Printf.jl:243,305 test > 0). Same in both versions." }
]

end JuliaLean.Printf
