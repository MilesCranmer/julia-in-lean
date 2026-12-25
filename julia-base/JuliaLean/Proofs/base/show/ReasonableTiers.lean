import JuliaLean.Reasonable
import JuliaLean.Proofs.base.show.properties
import JuliaLean.Proofs.base.show.truncation
import JuliaLean.Proofs.base.show.expressions

namespace JuliaLean.Show

open JuliaLean JuliaLean.Strings JuliaLean.Promotion JuliaLean.Reasonable

private def showReasonableNat (n : Nat) : Prop := ReasonableInt (n : Int)

private def showReasonableString (s : String) : Prop :=
  showReasonableNat (u8 s).length

private def showDecimalMagnitude (ip : Nat) (fp : List Nat) : Nat :=
  fp.foldl (fun n d => 10 * n + d) ip

/-- The decimal spelling represented by `JE.flt`, rounded to binary64.
The final argument preserves the sign of an exact zero. -/
private def showDecimalFloat (neg : Bool) (ip : Nat) (fp : List Nat) : Fl double :=
  let n : Int := showDecimalMagnitude ip fp
  JuliaLean.Promotion.Fl.roundRat (if neg then -n else n) (10 ^ fp.length) neg

mutual
/-- Semantic integer inputs and lengths. Decimal float components are an
encoding of a float, so they are not bounded as independent integer values. -/
private def showIntegerInputs : JE → List Int
  | .sym s => [(u8 s).length]
  | .int n => [n]
  | .flt _ _ fp => [fp.length]
  | .str s => [(u8 s).length]
  | .qn x => showIntegerInputs x
  | .node h args => (u8 h).length :: args.length :: showIntegerListInputs args

private def showIntegerListInputs : List JE → List Int
  | [] => []
  | x :: xs => showIntegerInputs x ++ showIntegerListInputs xs
end

mutual
private def showFloatInputs : JE → List (Fl double)
  | .flt neg ip fp => [showDecimalFloat neg ip fp]
  | .qn x => showFloatInputs x
  | .node _ args => showFloatListInputs args
  | _ => []

private def showFloatListInputs : List JE → List (Fl double)
  | [] => []
  | x :: xs => showFloatInputs x ++ showFloatListInputs xs
end

private def showReasonableExpr (e : JE) : Prop :=
  showReasonableNat e.size ∧
  (∀ n ∈ showIntegerInputs e, ReasonableInt n) ∧
  (∀ x ∈ showFloatInputs e, ReasonableFl x)

private theorem show_reasonable_int_one : showReasonableExpr (.int 1) := by
  refine ⟨?_, ?_, ?_⟩
  · change ReasonableInt 1
    decide
  · intro n hn
    change n ∈ ([1] : List Int) at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    subst n
    decide
  · intro x hx
    change x ∈ ([] : List (Fl double)) at hx
    cases hx

private theorem show_reasonable_int_neg_one : showReasonableExpr (.int (-1)) := by
  refine ⟨?_, ?_, ?_⟩
  · change ReasonableInt 1
    decide
  · intro n hn
    change n ∈ ([-1] : List Int) at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    subst n
    decide
  · intro x hx
    change x ∈ ([] : List (Fl double)) at hx
    cases hx

private theorem show_reasonable_int_two : showReasonableExpr (.int 2) := by
  refine ⟨?_, ?_, ?_⟩
  · change ReasonableInt 1
    decide
  · intro n hn
    change n ∈ ([2] : List Int) at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    subst n
    decide
  · intro x hx
    change x ∈ ([] : List (Fl double)) at hx
    cases hx

private theorem show_reasonable_neg_zero : showReasonableExpr (.flt true 0 [0]) := by
  refine ⟨?_, ?_, ?_⟩
  · change ReasonableInt 1
    decide
  · intro n hn
    change n ∈ ([1] : List Int) at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    subst n
    decide
  · intro x hx
    change x ∈ [showDecimalFloat true 0 [0]] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact Or.inr (Or.inl (by decide))

private theorem show_reasonable_sym_a : showReasonableExpr (.sym "a") := by
  refine ⟨?_, ?_, ?_⟩
  · change ReasonableInt 1
    decide
  · intro n hn
    change n ∈ ([1] : List Int) at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    subst n
    decide
  · intro x hx
    change x ∈ ([] : List (Fl double)) at hx
    cases hx

private theorem show_reasonable_sym_b : showReasonableExpr (.sym "b") := by
  refine ⟨?_, ?_, ?_⟩
  · change ReasonableInt 1
    decide
  · intro n hn
    change n ∈ ([1] : List Int) at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    subst n
    decide
  · intro x hx
    change x ∈ ([] : List (Fl double)) at hx
    cases hx

private theorem show_reasonable_sym_x : showReasonableExpr (.sym "x") := by
  refine ⟨?_, ?_, ?_⟩
  · change ReasonableInt 1
    decide
  · intro n hn
    change n ∈ ([1] : List Int) at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    subst n
    decide
  · intro x hx
    change x ∈ ([] : List (Fl double)) at hx
    cases hx

private theorem show_reasonable_add_ab :
    showReasonableExpr (.node "call" [.sym "+", .sym "a", .sym "b"]) := by
  refine ⟨?_, ?_, ?_⟩
  · change ReasonableInt 4
    decide
  · intro n hn
    change n ∈ ([4, 3, 1, 1, 1] : List Int) at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro x hx
    change x ∈ ([] : List (Fl double)) at hx
    cases hx

private theorem show_reasonable_neg_T :
    showReasonableExpr (.node "call" [.sym "-", .sym "T"]) := by
  refine ⟨?_, ?_, ?_⟩
  · change ReasonableInt 3
    decide
  · intro n hn
    change n ∈ ([4, 2, 1, 1] : List Int) at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> decide
  · intro x hx
    change x ∈ ([] : List (Fl double)) at hx
    cases hx

end JuliaLean.Show

namespace JuliaLean.ShowCov

open JuliaLean.Reasonable Truncate StringsIO

def TruncateFitsWidthReasonable : Prop :=
  ∀ (tw : Char → Nat) (str : List Char) (width : Int) (rpad : Bool),
    (∀ c, ReasonableInt (tw c : Int)) → ReasonableInt (str.length : Int) →
    ReasonableInt width →
    (∀ c, tw c ≤ 2) → tw '…' = 1 → 1 ≤ width →
    (textwidth tw (truncateAt tw false str width rpad) : Int) ≤ width

theorem TruncateFitsWidthReasonable_weaken :
    TruncateFitsWidth → TruncateFitsWidthReasonable := by
  intro h tw str width rpad _ _ _ htw hmark hwidth
  apply h tw str width rpad htw hmark hwidth

theorem TruncateFitsWidthReasonable_refuted : ¬ TruncateFitsWidthReasonable := by
  intro h
  have bad := h cjkTw ['a', 'b', '中'] 3 false
    (by intro c; unfold cjkTw; split <;> decide) (by decide) (by decide)
    (by intro c; unfold cjkTw; split <;> omega) (by decide) (by decide)
  revert bad
  decide

def TruncateResetOnlyWhenNeededReasonable : Prop :=
  ∀ (tw : Char → Nat) (a b : List Char) (width : Int),
    (∀ c, ReasonableInt (tw c : Int)) →
    ReasonableInt (a.length : Int) → ReasonableInt (b.length : Int) →
    ReasonableInt width →
    (∀ c ∈ a ++ b, c.toNat ≠ 0x1b) →
    (truncateAt tw true (a ++ resetSeq ++ b) width).count '\x1b' ≤ 1

theorem TruncateResetOnlyWhenNeededReasonable_weaken :
    TruncateResetOnlyWhenNeeded → TruncateResetOnlyWhenNeededReasonable := by
  intro h tw a b width _ _ _ _ hesc
  apply h tw a b width hesc

theorem TruncateResetOnlyWhenNeededReasonable_refuted :
    ¬ TruncateResetOnlyWhenNeededReasonable := by
  intro h
  have bad := h (fun _ => 1) ['a', 'b'] ['c', 'd', 'e', 'f', 'g', 'h'] 4
    (by intro c; decide) (by decide) (by decide) (by decide) (by decide)
  revert bad
  decide

def TypeDepthLimitCharParamReasonable : Prop :=
  ∀ c : Char, 0x20 ≤ c.toNat → c.toNat ≤ 0x7e →
    typeDepthLimit (fun _ => 1) (charParamType c) 0 (some 1) =
      .ok ['A', '{', '…', '}', 'B', '{', '…', '}']

theorem TypeDepthLimitCharParamReasonable_weaken :
    TypeDepthLimitCharParam → TypeDepthLimitCharParamReasonable := by
  intro h c hlo hhi
  apply h c hlo hhi

theorem TypeDepthLimitCharParamReasonable_refuted :
    ¬ TypeDepthLimitCharParamReasonable := by
  intro h
  have bad := h '\\' (by decide) (by decide)
  revert bad
  decide

def AlignmentInfReasonable : Prop :=
  ∀ (tw : Char → Nat), (∀ c, ReasonableInt (tw c : Int)) →
    ∀ s ∈ [['I', 'n', 'f'], ['-', 'I', 'n', 'f'], ['N', 'a', 'N']],
      ReasonableInt (s.length : Int) →
      Containers.alignmentReal tw s = (((s.map tw).sum : Int), (0 : Int))

theorem AlignmentInfReasonable_weaken : AlignmentInf → AlignmentInfReasonable := by
  intro h tw _ s hs _
  apply h tw s hs

theorem AlignmentInfReasonable_refuted : ¬ AlignmentInfReasonable := by
  intro h
  have bad := h (fun _ => 1) (by intro c; decide) ['I', 'n', 'f']
    (by simp) (by decide)
  revert bad
  decide

end JuliaLean.ShowCov

namespace JuliaLean.Show

open JuliaLean JuliaLean.Strings JuliaLean.Reasonable

def SymbolReprTotalReasonable : Prop :=
  ∀ (d : UData) (o : OpData), o.Faithful → ∀ name : JStr,
    ReasonableInt (name.bytes.length : Int) → 0 ∉ name.bytes →
    ∃ out, showSymbol JuliaLean.Show.printQuoted d o name = .ok out

theorem SymbolReprTotalReasonable_weaken :
    SymbolReprTotal → SymbolReprTotalReasonable := by
  intro h d o ho name _ hn
  apply h d o ho name hn

theorem SymbolReprTotalReasonable_refuted : ¬ SymbolReprTotalReasonable := by
  intro h
  obtain ⟨out, hout⟩ := h UData.empty opsFaithful opsFaithful_faithful name80
    (by decide) (by decide)
  have e : (showSymbol JuliaLean.Show.printQuoted UData.empty opsFaithful name80).isOk = false := by
    decide
  rw [hout] at e
  cases e

def NamedTupleFieldNameReasonable : Prop :=
  ∀ (d : UData) (o : OpData), o.Faithful → ∀ (name : JStr) (out : List UInt8),
    ReasonableInt (name.bytes.length : Int) →
    showSym (fun s => JuliaLean.Show.escapeRawString s) d o name = .ok out →
      (∃ t : JStr, t.bytes = out ∧ isidentifier d t = .ok true) ∨ out.take 4 = varPrefix

theorem NamedTupleFieldNameReasonable_weaken :
    NamedTupleFieldName → NamedTupleFieldNameReasonable := by
  intro h d o ho name out _ hs
  apply h d o ho name out hs

theorem NamedTupleFieldNameReasonable_refuted : ¬ NamedTupleFieldNameReasonable := by
  intro h
  have e : (showSym (fun s => JuliaLean.Show.escapeRawString s) UData.empty opsFaithful namePlus).toOption =
      some [0x2b] := by decide
  cases hs : showSym (fun s => JuliaLean.Show.escapeRawString s) UData.empty opsFaithful namePlus with
  | error _ => rw [hs] at e; simp [Except.toOption] at e
  | ok out =>
    rw [hs] at e
    have ho : out = [0x2b] := by simpa [Except.toOption] using e
    subst ho
    rcases h UData.empty opsFaithful opsFaithful_faithful namePlus [0x2b]
        (by decide) hs with ⟨t, ht, hid⟩ | hp
    · have htn : t = namePlus := jstr_ext ht
      subst htn
      have e2 : (isidentifier UData.empty namePlus).toOption = some false := by decide
      rw [hid] at e2
      simp [Except.toOption] at e2
    · revert hp
      decide

def ShowSymVarRoundTripReasonable : Prop :=
  ∀ (d : UData) (o : OpData) (name : JStr) (out : List UInt8),
    ReasonableInt (name.bytes.length : Int) →
    showSym (fun s => JuliaLean.Show.escapeRawString s) d o name = .ok out →
    out = name.bytes ∨ ∃ e, out = varPrefix ++ e ++ [0x22] ∧ rawDecode e = some name.bytes

theorem ShowSymVarRoundTripReasonable_weaken :
    ShowSymVarRoundTrip → ShowSymVarRoundTripReasonable := by
  intro h d o name out _ hs
  apply h d o name out hs

theorem ShowSymVarRoundTripReasonable_refuted : ¬ ShowSymVarRoundTripReasonable := by
  intro h
  have e : (showSym (fun s => JuliaLean.Show.escapeRawString s) UData.empty opsFaithful nameCR).toOption =
      some (varPrefix ++ [0x0d] ++ [0x22]) := by decide
  cases hs : showSym (fun s => JuliaLean.Show.escapeRawString s) UData.empty opsFaithful nameCR with
  | error _ => rw [hs] at e; simp [Except.toOption] at e
  | ok out =>
    rw [hs] at e
    have ho : out = varPrefix ++ [0x0d] ++ [0x22] := by simpa [Except.toOption] using e
    subst ho
    rcases h UData.empty opsFaithful nameCR _ (by decide) hs with h1 | ⟨b, hb, hd⟩
    · revert h1
      decide
    · have he : b = [0x0d] := by
        have h' := hb
        simp at h'
        have h2 : [0x0d] ++ [0x22] = b ++ [0x22] := h'
        exact (List.append_cancel_right h2).symm
      subst b
      revert hd
      decide

def UnaryCallReparsesReasonable : Prop :=
  ∀ (d : UData) (o : OpData), o.Faithful → ∀ op ∈ ["-", "+"], ∀ x,
    showReasonableExpr x → Parsed x → Reparses d o (.node "call" [.sym op, x])

theorem UnaryCallReparsesReasonable_weaken :
    UnaryCallReparses → UnaryCallReparsesReasonable := by
  intro h d o ho op hop x _ hx
  apply h d o ho op hop x hx

theorem UnaryCallReparsesReasonable_refuted : ¬ UnaryCallReparsesReasonable := by
  intro h
  have bad := h UData.empty opsFaithful opsFaithful_faithful "-" (by decide) (.int 1)
    show_reasonable_int_one ⟨u8 "1", by decide +kernel⟩ (u8 "-1")
    unaryCallReparses_witness.1
  rw [unaryCallReparses_witness.2.1] at bad
  revert bad
  decide +kernel

def PowerBaseReparsesReasonable : Prop :=
  ∀ (d : UData) (o : OpData), o.Faithful → ∀ x y,
    showReasonableExpr x → showReasonableExpr y →
    (x matches .int _ | .flt _ _ _) → (y matches .int _ | .flt _ _ _) →
    Parsed x → Parsed y → Reparses d o (.node "call" [.sym "^", x, y])

theorem PowerBaseReparsesReasonable_weaken :
    PowerBaseReparses → PowerBaseReparsesReasonable := by
  intro h d o ho x y _ _ hx hy hpx hpy
  apply h d o ho x y hx hy hpx hpy

theorem PowerBaseReparsesReasonable_refuted : ¬ PowerBaseReparsesReasonable := by
  intro h
  have bad := h UData.empty opsFaithful opsFaithful_faithful (.flt true 0 [0]) (.int 2)
    show_reasonable_neg_zero show_reasonable_int_two rfl rfl
    ⟨u8 "-0.0", by decide +kernel⟩ ⟨u8 "2", by decide +kernel⟩
    (u8 "-0.0 ^ 2") powerBaseReparses_witness.1
  rw [powerBaseReparses_witness.2] at bad
  revert bad
  decide +kernel

def TypedConcatReparsesReasonable : Prop :=
  ∀ (d : UData) (o : OpData), o.Faithful → ∀ T a b,
    showReasonableExpr T → showReasonableExpr a → showReasonableExpr b →
    Parsed T → Parsed a → Parsed b → Reparses d o (.node "typed_hcat" [T, a, b])

theorem TypedConcatReparsesReasonable_weaken :
    TypedConcatReparses → TypedConcatReparsesReasonable := by
  intro h d o ho T a b _ _ _ hT ha hb
  apply h d o ho T a b hT ha hb

theorem TypedConcatReparsesReasonable_refuted : ¬ TypedConcatReparsesReasonable := by
  intro h
  have bad := h UData.empty opsFaithful opsFaithful_faithful
    (.node "call" [.sym "+", .sym "a", .sym "b"]) (.sym "a") (.sym "b")
    show_reasonable_add_ab show_reasonable_sym_a show_reasonable_sym_b
    ⟨u8 "a + b", by decide +kernel⟩ ⟨u8 "a", by decide +kernel⟩ ⟨u8 "b", by decide +kernel⟩
    (u8 "a + b[a b]") typedConcatReparses_witness.1
  rw [typedConcatReparses_witness.2] at bad
  revert bad
  decide +kernel

def TransposeReparsesReasonable : Prop :=
  ∀ (d : UData) (o : OpData), o.Faithful → ∀ x,
    showReasonableExpr x → Parsed x → Reparses d o (.node "'" [x])

theorem TransposeReparsesReasonable_weaken :
    TransposeReparses → TransposeReparsesReasonable := by
  intro h d o ho x _ hx
  apply h d o ho x hx

theorem TransposeReparsesReasonable_refuted : ¬ TransposeReparsesReasonable := by
  intro h
  have bad := h UData.empty opsFaithful opsFaithful_faithful (.int (-1))
    show_reasonable_int_neg_one ⟨u8 "-1", by decide +kernel⟩
    (u8 "-1'") transposeReparses_witness.1
  rw [transposeReparses_witness.2] at bad
  cases bad

def DeclReparsesReasonable : Prop :=
  ∀ (d : UData) (o : OpData), o.Faithful → ∀ a b,
    showReasonableExpr a → showReasonableExpr b →
    Parsed a → Parsed b → Reparses d o (.node "::" [a, b])

theorem DeclReparsesReasonable_weaken : DeclReparses → DeclReparsesReasonable := by
  intro h d o ho a b _ _ ha hb
  apply h d o ho a b ha hb

theorem DeclReparsesReasonable_refuted : ¬ DeclReparsesReasonable := by
  intro h
  have bad := h UData.empty opsFaithful opsFaithful_faithful
    (.sym "a") (.node "call" [.sym "-", .sym "T"])
    show_reasonable_sym_a show_reasonable_neg_T
    ⟨u8 "a", by decide +kernel⟩ ⟨u8 "-T", by decide +kernel⟩
    (u8 "a::-T") declReparses_witness.1
  rw [declReparses_witness.2] at bad
  cases bad

def OperatorKwCallReparsesReasonable : Prop :=
  ∀ (d : UData) (o : OpData), o.Faithful → ∀ op ∈ ["+", "-", "!"], ∀ k v b,
    showReasonableExpr k → showReasonableExpr v → showReasonableExpr b →
    Parsed k → Parsed v → Parsed b →
    Reparses d o (.node "call" [.sym op, .node "parameters" [.node "kw" [k, v]], b])

theorem OperatorKwCallReparsesReasonable_weaken :
    OperatorKwCallReparses → OperatorKwCallReparsesReasonable := by
  intro h d o ho op hop k v b _ _ _ hk hv hb
  apply h d o ho op hop k v b hk hv hb

theorem OperatorKwCallReparsesReasonable_refuted : ¬ OperatorKwCallReparsesReasonable := by
  intro h
  have bad := h UData.empty opsFaithful opsFaithful_faithful "+" (by decide)
    (.sym "a") (.sym "b") (.sym "b")
    show_reasonable_sym_a show_reasonable_sym_b show_reasonable_sym_b
    ⟨u8 "a", by decide +kernel⟩ ⟨u8 "b", by decide +kernel⟩ ⟨u8 "b", by decide +kernel⟩
    (u8 "+(b; a = b)") operatorKwCallReparses_witness.1
  rw [operatorKwCallReparses_witness.2] at bad
  revert bad
  decide +kernel

def DottedShortCircuitReparsesReasonable : Prop :=
  ∀ (d : UData) (o : OpData), o.Faithful → ∀ h ∈ [".&&", ".||"], ∀ a b,
    showReasonableExpr a → showReasonableExpr b → Parsed a → Parsed b →
    Reparses d o (.node h [a, b])

theorem DottedShortCircuitReparsesReasonable_weaken :
    DottedShortCircuitReparses → DottedShortCircuitReparsesReasonable := by
  intro h d o ho hd hhd a b _ _ ha hb
  apply h d o ho hd hhd a b ha hb

theorem DottedShortCircuitReparsesReasonable_refuted :
    ¬ DottedShortCircuitReparsesReasonable := by
  intro h
  have bad := h UData.empty opsFaithful opsFaithful_faithful ".&&" (by decide)
    (.sym "a") (.sym "b") show_reasonable_sym_a show_reasonable_sym_b
    ⟨u8 "a", by decide +kernel⟩ ⟨u8 "b", by decide +kernel⟩
    (u8 "$(Expr(:.&&, :a, :b))") dottedShortCircuitReparses_witness.1
  rw [dottedShortCircuitReparses_witness.2] at bad
  revert bad
  decide +kernel

def QuotedSymbolReparsesReasonable : Prop :=
  ∀ (d : UData) (o : OpData), o.Faithful → ∀ name : String,
    showReasonableString name → '\x00' ∉ name.toList →
    Reparses d o (.node "call" [.sym "f", .qn (.sym name)])

theorem QuotedSymbolReparsesReasonable_weaken :
    QuotedSymbolReparses → QuotedSymbolReparsesReasonable := by
  intro h d o ho name _ hn
  apply h d o ho name hn

theorem QuotedSymbolReparsesReasonable_refuted : ¬ QuotedSymbolReparsesReasonable := by
  intro h
  have hn : showReasonableString "a b" := by
    unfold showReasonableString showReasonableNat
    decide
  have bad := h UData.empty opsFaithful opsFaithful_faithful "a b" hn (by decide)
    (u8 "f(Symbol(\"a b\"))") quotedSymbolReparses_witness.1
  rw [quotedSymbolReparses_witness.2] at bad
  revert bad
  decide +kernel

def CmdLiteralLexesReasonable : Prop :=
  ∀ (d : UData) (o : OpData), o.Faithful → ∀ text,
    showReasonableString text → Parsed (cmdNode text) →
    ∀ out, printE JuliaLean.Show.printQuoted (fun s => JuliaLean.Show.escapeRawString s)
      d o (cmdNode text) = .ok out → lexCmdEnd out = some out.length

theorem CmdLiteralLexesReasonable_weaken : CmdLiteralLexes → CmdLiteralLexesReasonable := by
  intro h d o ho text _ ht out hout
  apply h d o ho text ht out hout

theorem CmdLiteralLexesReasonable_refuted : ¬ CmdLiteralLexesReasonable := by
  intro h
  have ht : showReasonableString "echo `x`" := by
    unfold showReasonableString showReasonableNat
    decide
  have bad := h UData.empty opsFaithful opsFaithful_faithful "echo `x`" ht
    ⟨u8 "`echo \\`x\\``", by decide +kernel⟩
    (u8 "`echo `x``") cmdLiteralLexes_witness.1
  rw [cmdLiteralLexes_witness.2] at bad
  revert bad
  decide +kernel

def DottedUnaryReparsesReasonable : Prop :=
  ∀ (d : UData) (o : OpData), o.Faithful → ∀ op ∈ [".-", ".+"], ∀ x,
    showReasonableExpr x → Parsed x → Reparses d o (.node "call" [.sym op, x])

theorem DottedUnaryReparsesReasonable_weaken :
    DottedUnaryReparses → DottedUnaryReparsesReasonable := by
  intro h d o ho op hop x _ hx
  apply h d o ho op hop x hx

theorem DottedUnaryReparsesReasonable_refuted : ¬ DottedUnaryReparsesReasonable := by
  intro h
  have bad := h UData.empty opsFaithful opsFaithful_faithful ".-" (by decide) (.sym "x")
    show_reasonable_sym_x ⟨u8 "x", by decide +kernel⟩
    (u8 "(.-)(x)") dottedUnaryReparses_witness.1
  rw [dottedUnaryReparses_witness.2] at bad
  revert bad
  decide +kernel

def RangeQuotedReparsesReasonable : Prop :=
  ∀ (d : UData) (o : OpData), o.Faithful → ∀ a b,
    showReasonableExpr a → showReasonableExpr b → Parsed a → Parsed (.qn b) →
    Reparses d o (.node "call" [.sym ":", a, .qn b])

theorem RangeQuotedReparsesReasonable_weaken :
    RangeQuotedReparses → RangeQuotedReparsesReasonable := by
  intro h d o ho a b _ _ ha hb
  apply h d o ho a b ha hb

theorem RangeQuotedReparsesReasonable_refuted : ¬ RangeQuotedReparsesReasonable := by
  intro h
  have bad := h UData.empty opsFaithful opsFaithful_faithful (.sym "a") (.sym "b")
    show_reasonable_sym_a show_reasonable_sym_b
    ⟨u8 "a", by decide +kernel⟩ ⟨u8 ":b", by decide +kernel⟩
    (u8 "a::b") rangeQuotedReparses_witness.1
  rw [rangeQuotedReparses_witness.2] at bad
  revert bad
  decide +kernel

def PrefixSyntacticReparsesReasonable : Prop :=
  ∀ (d : UData) (o : OpData), o.Faithful → ∀ h ∈ ["::", "$", "&"], ∀ x,
    showReasonableExpr x → Parsed x → Reparses d o (.node h [x])

theorem PrefixSyntacticReparsesReasonable_weaken :
    PrefixSyntacticReparses → PrefixSyntacticReparsesReasonable := by
  intro h d o ho hd hhd x _ hx
  apply h d o ho hd hhd x hx

theorem PrefixSyntacticReparsesReasonable_refuted :
    ¬ PrefixSyntacticReparsesReasonable := by
  intro h
  have bad := h UData.empty opsFaithful opsFaithful_faithful "::" (by decide) (.int (-1))
    show_reasonable_int_neg_one ⟨u8 "-1", by decide +kernel⟩
    (u8 "::-1") prefixSyntacticReparses_witness.1
  rw [prefixSyntacticReparses_witness.2] at bad
  cases bad

end JuliaLean.Show
