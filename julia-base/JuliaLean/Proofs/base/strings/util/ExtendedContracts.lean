import JuliaLean.Proofs.base.strings.util
import JuliaLean.Proofs.base.strings.util.split

namespace JuliaLean.Proofs.base.strings.util.ExtendedContracts

open JuliaLean.Registry
open JuliaLean.base.strings.basic (Index int StringOps)
open JuliaLean.Reasonable (ReasonableInt)
open JuliaLean.base.strings.util
open Layer6 (Lawful ViewErrors StripResult stripOps viewStripOps leadingRun trailingRun charsIn
  StreamLaws Prepared DenseArg preparedBytes equalByteVectors)

private def BoundedText {C : Type} (xs : List (Index × C)) : Prop :=
  ReasonableInt xs.length ∧ ∀ p ∈ xs, ReasonableInt p.1.val

def LeftAt {S R C CU CT : Type} (prim : StringOps S R C CU CT JuliaLean.JlError)
    (errs : ViewErrors S JuliaLean.JlError) (space : C → JuliaLean.Jl Bool)
    (s : S) (xs : List (Index × C)) : Prop :=
  Lawful prim s xs → StripResult prim errs s (leadingRun space (charsIn xs))
    (lstripDefault (stripOps prim errs) space s)

def RightAt {S R C CU CT : Type} (prim : StringOps S R C CU CT JuliaLean.JlError)
    (errs : ViewErrors S JuliaLean.JlError) (space : C → JuliaLean.Jl Bool)
    (s : S) (xs : List (Index × C)) : Prop :=
  Lawful prim s xs → StripResult prim errs s (trailingRun space (charsIn xs))
    (rstripDefault (stripOps prim errs) space s)

def BothAt {S R C CU CT : Type} (prim : StringOps S R C CU CT JuliaLean.JlError)
    (errs : ViewErrors S JuliaLean.JlError) (space : C → JuliaLean.Jl Bool)
    (s : S) (xs : List (Index × C)) : Prop :=
  Lawful prim s xs → StripResult prim errs s (do leadingRun space (← trailingRun space (charsIn xs)))
    (stripDefault (stripOps prim errs) (viewStripOps prim errs) space s)

def WhitespaceStrip : Prop := ∀ {S R C CU CT : Type}
    (prim : StringOps S R C CU CT JuliaLean.JlError) errs space s xs,
  LeftAt prim errs space s xs ∧ RightAt prim errs space s xs ∧ BothAt prim errs space s xs

def WhitespaceStripReasonable : Prop := ∀ {S R C CU CT : Type}
    (prim : StringOps S R C CU CT JuliaLean.JlError) errs space s xs,
  BoundedText xs →
    LeftAt prim errs space s xs ∧ RightAt prim errs space s xs ∧ BothAt prim errs space s xs

theorem whitespaceStrip_proven : WhitespaceStrip := by
  intro S R C CU CT prim errs space s xs
  refine ⟨Layer6.lstripMaximalRun_proven prim errs space s xs,
    Layer6.rstripMaximalRun_proven prim errs space s xs, ?_⟩
  intro h
  exact (Layer6.stripChars_proven prim errs space (fun c (_ : Unit) => space c) () s xs h).1

theorem whitespaceStrip_weaken : WhitespaceStrip → WhitespaceStripReasonable := by
  intro h S R C CU CT prim errs space s xs _
  exact h prim errs space s xs

theorem whitespaceStrip_reasonable : WhitespaceStripReasonable :=
  whitespaceStrip_weaken whitespaceStrip_proven

private def bothStrings : String :=
  "Both arguments are strings. The second argument should be a `Char` or collection of `Char`s"

def StripRejectsString : Prop := ∀ {S P R : Type} (s : S) (p : P),
  let error := some (Except.error (JuliaLean.JlError.argumentError bothStrings) : JuliaLean.Jl R)
  lstripStringError JuliaLean.JlError.argumentError s p = error ∧
    rstripStringError JuliaLean.JlError.argumentError s p = error ∧
    stripStringError JuliaLean.JlError.argumentError s p = error

def StripRejectsStringReasonable := StripRejectsString

theorem stripRejectsString_proven : StripRejectsString := fun _ _ => ⟨rfl, rfl, rfl⟩
theorem stripRejectsString_weaken : StripRejectsString → StripRejectsStringReasonable := id
theorem stripRejectsString_reasonable : StripRejectsStringReasonable := stripRejectsString_proven

abbrev BindSecond (A B R : Type) := (A → B → R) → B → A → R

private def bindSecond {A B R : Type} : BindSecond A B R := fun f b a => f a b

private def AffixAt (text suffix pref needle : List UInt8) : Prop :=
  (endswithFix bindSecond (E := Unit) (fun s p => .ok (p.reverse.isPrefixOf s.reverse)) suffix text = .ok true ↔
    ∃ pre, pre ++ suffix = text) ∧
  (startswithFix bindSecond (E := Unit) (fun s p => .ok (p.isPrefixOf s)) pref text = .ok true ↔
    ∃ post, pref ++ post = text) ∧
  (containsFix bindSecond (fun s p => (List.range (s.length + 1)).any
    (fun k => p.isPrefixOf (s.drop k))) needle text = true ↔
    ∃ k ≤ text.length, (text.drop k).take needle.length = needle)

def AffixPredicates : Prop := ∀ text suffix pref needle, AffixAt text suffix pref needle

def AffixPredicatesReasonable : Prop := ∀ (text suffix pref needle : List UInt8),
  ReasonableInt text.length → ReasonableInt suffix.length →
  ReasonableInt pref.length → ReasonableInt needle.length → AffixAt text suffix pref needle

theorem affixPredicates_proven : AffixPredicates := by
  intro text suffix pref needle
  simp only [AffixAt, endswithFix, startswithFix, containsFix, bindSecond, Except.ok.injEq,
    List.isPrefixOf_iff_prefix, List.any_eq_true, List.mem_range, Nat.lt_succ_iff]
  constructor
  · change (∃ post, suffix.reverse ++ post = text.reverse) ↔ _
    constructor
    · rintro ⟨post, h⟩
      exact ⟨post.reverse, by simpa using congrArg List.reverse h⟩
    · rintro ⟨pre, h⟩
      exact ⟨pre.reverse, by simpa using congrArg List.reverse h⟩
  · refine ⟨Iff.rfl, ?_⟩
    simp only [List.prefix_iff_eq_take, eq_comm]

theorem affixPredicates_weaken : AffixPredicates → AffixPredicatesReasonable :=
  fun h s a b c _ _ _ _ => h s a b c

theorem affixPredicates_reasonable : AffixPredicatesReasonable :=
  affixPredicates_weaken affixPredicates_proven

def PrefixPeekAt {IO E P : Type} (ops : PrefixIOOps IO UInt32 E) (eof : E)
    (unread : IO → List UInt8) (marked : IO → Option (List UInt8))
    (convert : P → Except E Prepared) (io : IO) (p : P) : Prop :=
  StreamLaws ops eof unread marked →
  match convert p with
  | .error e => startswithIOAbstract ops (fun s => s.view.ncodeunits) preparedBytes
      equalByteVectors convert io p = .error e
  | .ok s => DenseArg s → ∃ out,
      startswithIOAbstract ops (fun q => q.view.ncodeunits) preparedBytes equalByteVectors convert io p =
        .ok ((preparedBytes s).isPrefixOf (unread io), out) ∧
      unread out = unread io ∧ marked out = none
def PrefixPeek : Prop := Layer6.StartswithIoPeek ∧
  ∀ {IO E P : Type} (ops : PrefixIOOps IO UInt32 E) eof unread marked
    (convert : P → Except E Prepared) io p, PrefixPeekAt ops eof unread marked convert io p

def PrefixPeekReasonable : Prop := Layer6.StartswithIoPeek ∧
  ∀ {IO E P : Type} (ops : PrefixIOOps IO UInt32 E) eof unread marked
    (convert : P → Except E Prepared) io p,
    ReasonableInt (unread io).length → PrefixPeekAt ops eof unread marked convert io p

theorem prefixPeek_proven : PrefixPeek := by
  have h := JuliaLean.Derived.Topic9.Group20.StringutilStartswithIoMark_proven.1
  refine ⟨h, ?_⟩
  intro IO E P ops eof unread marked convert io p
  unfold PrefixPeekAt
  intro laws
  cases hc : convert p with
  | error e => simp [startswithIOAbstract, hc, bind, Except.bind]
  | ok s =>
    intro hd
    obtain ⟨out, hr, hu, hm⟩ := h.2 ops eof unread marked io s laws hd
    exact ⟨out, by simpa [startswithIOAbstract, hc, bind, Except.bind] using hr, hu, hm⟩

theorem prefixPeek_weaken : PrefixPeek → PrefixPeekReasonable := by
  intro h
  refine ⟨h.1, ?_⟩
  intro IO E P ops eof unread marked convert io p _
  exact h.2 ops eof unread marked convert io p

theorem prefixPeek_reasonable : PrefixPeekReasonable := prefixPeek_weaken prefixPeek_proven

private def AsciiAt {S : Type} (convert : S → Layer6.Result Layer6.Raw) (s : S) : Prop :=
  match convert s with
  | .error e => asciiAbstract Layer6.asciiOps convert s = .error e
  | .ok raw => asciiAbstract Layer6.asciiOps convert s = .ok raw ↔
      ∀ b ∈ raw.bytes, b.toNat < 128

def AsciiAfterConversion : Prop := ∀ {S : Type} (convert : S → Layer6.Result Layer6.Raw) s,
  AsciiAt convert s
def AsciiAfterConversionReasonable : Prop := ∀ {S : Type} (convert : S → Layer6.Result Layer6.Raw) s,
  (∀ raw, convert s = .ok raw → ReasonableInt raw.bytes.length) → AsciiAt convert s

theorem asciiAfterConversion_proven : AsciiAfterConversion := by
  intro S convert s
  unfold AsciiAt
  cases h : convert s with
  | error e => simp [asciiAbstract, h, bind, Except.bind]
  | ok raw =>
    simpa only [asciiAbstract, h, bind, Except.bind, Layer6.asciiCall] using
      (Layer6.asciiAllBytesProven raw).1

theorem asciiAfterConversion_weaken : AsciiAfterConversion → AsciiAfterConversionReasonable := by
  intro h S convert s _
  exact h convert s

theorem asciiAfterConversion_reasonable : AsciiAfterConversionReasonable :=
  asciiAfterConversion_weaken asciiAfterConversion_proven

private def WriteBytes (io bytes : List UInt8) : Except Unit (List UInt8 × Index) :=
  .ok (io ++ bytes, int bytes.length)

private def ReplaceAt (io replacement source : List UInt8) (r : ReplaceRange) : Prop :=
  replaceLiteral WriteBytes io replacement source r () = .ok (io ++ replacement, int replacement.length) ∧
  replaceFunction
    (fun s a b => .ok ((s.drop (a.val - 1).toNat).take (b.val - a.val + 1).toNat))
    (fun io bytes _ _ _ => WriteBytes io bytes) (fun bytes => .ok bytes) io source r () =
      .ok (io ++ (source.drop (r.first.val - 1).toNat).take (r.last.val - r.first.val + 1).toNat,
        int ((source.drop (r.first.val - 1).toNat).take (r.last.val - r.first.val + 1).toNat).length) ∧
  (∀ c, source[(r.first.val - 1).toNat]? = some c →
    replaceCharFunction (·.first) (fun s i => match s[(i.val - 1).toNat]? with
      | some b => .ok b
      | none => .error ())
      (fun io bytes _ _ _ => WriteBytes io bytes) (fun b => .ok [b]) io source r () =
        .ok (io ++ [c], int 1))

def ReplacementBytes : Prop := ∀ io replacement source r, ReplaceAt io replacement source r
def ReplacementBytesReasonable : Prop := ∀ (io replacement source : List UInt8) r,
  ReasonableInt source.length → ReasonableInt replacement.length → ReasonableInt r.first.val →
    ReasonableInt r.last.val → ReplaceAt io replacement source r

theorem replacementBytes_proven : ReplacementBytes := by
  intro io replacement source r
  refine ⟨rfl, rfl, ?_⟩
  intro c hc
  simp only [replaceCharFunction, hc, bind, Except.bind, WriteBytes]
  rfl

theorem replacementBytes_weaken : ReplacementBytes → ReplacementBytesReasonable :=
  fun h io rep src r _ _ _ _ => h io rep src r

theorem replacementBytes_reasonable : ReplacementBytesReasonable :=
  replacementBytes_weaken replacementBytes_proven

private def ShowAt (positioned : Bool) (io rendered : List UInt8) (representation : String)
    (r : ReplaceRange) : Prop :=
  replaceShown (fun _ => positioned) (fun (xs : List UInt8) => .ok (int xs.length))
    (fun xs (_ : Unit) => .ok (xs ++ rendered)) (fun _ => representation)
    (fun xs text => WriteBytes xs text.toUTF8.data.toList) io () () r () =
      if positioned then .ok (io ++ rendered, int (io.length + rendered.length) - int io.length)
      else .ok (io ++ representation.toUTF8.data.toList, int representation.toUTF8.data.toList.length)

def ReplacementShown : Prop := ∀ positioned io rendered representation r,
  ShowAt positioned io rendered representation r
def ReplacementShownReasonable : Prop := ∀ positioned (io rendered : List UInt8) (representation : String) r,
  ReasonableInt io.length → ReasonableInt rendered.length → ReasonableInt representation.utf8ByteSize →
    ShowAt positioned io rendered representation r

theorem replacementShown_proven : ReplacementShown := by
  intro positioned io rendered representation r
  cases positioned <;> simp [ShowAt, replaceShown, WriteBytes, bind, Except.bind, pure, Except.pure,
    List.length_append, Int.natCast_add]

theorem replacementShown_weaken : ReplacementShown → ReplacementShownReasonable :=
  fun h p io a b r _ _ _ => h p io a b r

theorem replacementShown_reasonable : ReplacementShownReasonable :=
  replacementShown_weaken replacementShown_proven

open JuliaLean.base.operators (fixIsequal)

private def PatternAt (delim c : UInt32) (delims : List UInt32) : Prop :=
  ((patReplacerChar (fun d c => (fixIsequal (fun (x y : UInt32) => decide (x = y)) d).f c d ())
    delim c = true) ↔
    c = delim) ∧
  (patReplacerChars (fun (xs : List UInt32) (x : UInt32) => xs.contains x) delims c = true ↔ c ∈ delims)

def ReplacementPatterns : Prop := ∀ delim c delims, PatternAt delim c delims
def ReplacementPatternsReasonable : Prop := ∀ delim c (delims : List UInt32),
  ReasonableInt delims.length → PatternAt delim c delims

theorem replacementPatterns_proven : ReplacementPatterns := by
  intro delim c delims
  simp [PatternAt, patReplacerChar, fixIsequal, patReplacerChars]

theorem replacementPatterns_weaken : ReplacementPatterns → ReplacementPatternsReasonable :=
  fun h d c ds _ => h d c ds

theorem replacementPatterns_reasonable : ReplacementPatternsReasonable :=
  replacementPatterns_weaken replacementPatterns_proven

private def SplitTraitsAt {S F G : Type} (f : SplitIteratorModel S F) (r : RSplitIteratorModel S G)
    (p : PartitionIteratorModel S)
    (sf : SplitIteratorModel (JuliaLean.base.strings.substring.SubString S) F)
    (sr : RSplitIteratorModel (JuliaLean.base.strings.substring.SubString S) G)
    (sp : PartitionIteratorModel (JuliaLean.base.strings.substring.SubString S)) : Prop :=
  let View := JuliaLean.base.strings.substring.SubString S
  splitEltype f = View ∧ rsplitEltype r = View ∧ partitionEltype p = View ∧
  splitEltypeOfSubstring sf = splitEltype f ∧ rsplitEltypeOfSubstring sr = rsplitEltype r ∧
  partitionEltypeOfSubstring sp = partitionEltype p ∧
  splitIteratorSize f = .sizeUnknown ∧ rsplitIteratorSize r = .sizeUnknown

def SplitTraits : Prop := ∀ {S F G : Type} (f : SplitIteratorModel S F) (r : RSplitIteratorModel S G)
    (p : PartitionIteratorModel S) sf sr sp, SplitTraitsAt f r p sf sr sp
def SplitTraitsReasonable : Prop := ∀ {S F G : Type} (f : SplitIteratorModel S F) (r : RSplitIteratorModel S G)
    (p : PartitionIteratorModel S) (sf : SplitIteratorModel (JuliaLean.base.strings.substring.SubString S) F)
    (sr : RSplitIteratorModel (JuliaLean.base.strings.substring.SubString S) G)
    (sp : PartitionIteratorModel (JuliaLean.base.strings.substring.SubString S)),
  ReasonableInt f.limit.val → ReasonableInt r.limit.val → ReasonableInt p.n.val →
  ReasonableInt sf.limit.val → ReasonableInt sr.limit.val → ReasonableInt sp.n.val →
  SplitTraitsAt f r p sf sr sp

theorem splitTraits_proven : SplitTraits := by
  intro S F G f r p sf sr sp
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem splitTraits_weaken : SplitTraits → SplitTraitsReasonable := by
  intro h S F G f r p sf sr sp _ _ _ _ _ _
  exact h f r p sf sr sp

theorem splitTraits_reasonable : SplitTraitsReasonable := splitTraits_weaken splitTraits_proven

private def PadSourceAt (cw : List UInt8 → Int) {A B E : Type}
    (source : A → Except String E) (assertString : E → Except String (List UInt8))
    (padding : B → Except String (List UInt8)) (s : A) (p : B) (n : Index) : Prop :=
  let ops := Layer6.bytePadOps cw
  let rem := Layer6.bytePadRemainderOps cw
  let l := lpadWrapper ops rem source assertString (fun p => (padding p).map PadInput.string) s n p
  let r := rpadWrapper ops rem source assertString (fun p => (padding p).map PadInput.string) s n p
  match (source s).bind assertString with
  | .error e => l = some (.error e) ∧ r = some (.error e)
  | .ok bytes =>
    match padding p with
    | .error e => l = some (.error e) ∧ r = some (.error e)
    | .ok _ => (n - int (Layer6.byteTextwidth cw bytes)).val ≤ 0 →
        l = some (.ok bytes) ∧ r = some (.ok bytes)

def PaddingStringifies : Prop := ∀ cw {A B E : Type}
    (source : A → Except String E) assertString (padding : B → Except String (List UInt8)) s p n,
  PadSourceAt cw source assertString padding s p n
def PaddingStringifiesReasonable : Prop := ∀ cw {A B E : Type}
    (source : A → Except String E) assertString (padding : B → Except String (List UInt8)) s p n,
  ReasonableInt n.val → PadSourceAt cw source assertString padding s p n

theorem paddingStringifies_proven : PaddingStringifies := by
  intro cw A B E source assertString padding s p n
  unfold PadSourceAt lpadWrapper rpadWrapper
  cases hs : source s with
  | error e => simp [hs, partialBind, bind, Except.bind]
  | ok a =>
    cases ha : assertString a with
    | error e => simp [hs, ha, partialBind, bind, Except.bind]
    | ok bytes =>
      cases hp : padding p with
      | error e => simp [hs, ha, hp, partialBind, bind, Except.bind, Except.map]
      | ok pad =>
        simp only [hs, ha, hp, Except.bind, bind, Except.map, partialBind]
        intro hn
        simp [lpad, rpad, partialBind, Layer6.bytePadOps, hn, Layer6.bytePadBytes,
          bind, Except.bind, pure, Except.pure]

theorem paddingStringifies_weaken : PaddingStringifies → PaddingStringifiesReasonable := by
  intro h cw A B E source check pad s p n _
  exact h cw source check pad s p n

theorem paddingStringifies_reasonable : PaddingStringifiesReasonable :=
  paddingStringifies_weaken paddingStringifies_proven

private def ByteHexAt (r : Layer6.Result UInt8) : Prop :=
  match r with
  | .error _ => True
  | .ok b => b.toNat < 16

private def hexError : String → Layer6.Error := fun s => .jl (.argumentError s)

private theorem hexByteSmall (b : UInt8) :
    ByteHexAt (numberFromHexByte hexError b) := by
  unfold numberFromHexByte
  split
  · rename_i h
    change (b - 0x30).toNat < 16
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ha : 48 ≤ b.toNat := h.1
    have hb : b.toNat ≤ 57 := h.2
    simp only [UInt8.toNat_sub, show (0x30 : UInt8).toNat = 48 by decide]
    omega
  · dsimp only
    split
    · rename_i h
      change ((b ||| 0x20) - 0x61 + 0x0a).toNat < 16
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have ha : 97 ≤ (b ||| (0x20 : UInt8)).toNat := h.1
      have hb : (b ||| (0x20 : UInt8)).toNat ≤ 102 := h.2
      simp only [UInt8.toNat_add, UInt8.toNat_sub, show (0x61 : UInt8).toNat = 97 by decide,
        show (0x0a : UInt8).toNat = 10 by decide]
      omega
    · trivial

private def HexAt {A : Type} (toChar : A → Layer6.Result UInt32) (a : A) : Prop :=
  ByteHexAt (numberFromHexAbstract hexError toChar Layer6.charByte a) ∧
    (∀ e, toChar a = .error e → numberFromHexAbstract hexError toChar Layer6.charByte a = .error e)

def HexadecimalCharacters : Prop :=
  (∀ c, ByteHexAt (numberFromHexChar hexError Layer6.charByte c)) ∧
    ∀ {A : Type} (toChar : A → Layer6.Result UInt32) a, HexAt toChar a
def HexadecimalCharactersReasonable := HexadecimalCharacters

theorem hexadecimalCharacters_proven : HexadecimalCharacters := by
  have one (c : UInt32) :
      ByteHexAt (numberFromHexChar hexError Layer6.charByte c) := by
    cases hc : Layer6.charByte c with
    | error e => simp [numberFromHexChar, hc, bind, Except.bind, ByteHexAt]
    | ok b => simpa only [numberFromHexChar, hc, bind, Except.bind] using hexByteSmall b
  refine ⟨one, ?_⟩
  intro A toChar a
  unfold HexAt
  cases h : toChar a with
  | error e => simp [numberFromHexAbstract, h, bind, Except.bind, ByteHexAt]
  | ok c => simpa [numberFromHexAbstract, h, bind, Except.bind] using one c

theorem hexadecimalCharacters_weaken : HexadecimalCharacters → HexadecimalCharactersReasonable := id
theorem hexadecimalCharacters_reasonable : HexadecimalCharactersReasonable := hexadecimalCharacters_proven

private def SplitDelimitersAt {S C : Type} (members : C → List C → ExceptT Unit Option
    JuliaLean.base.operators.Truth) (equal : C → C → Except Unit Bool)
    (s : S) (chars : List C) (delimiter : C) (limit : Index) (keep : Bool) : Prop :=
  (∀ it, eachsplitCharsKw (fun _ => true) some (fun _ => ()) (fun _ => ())
      (fun _ => true) Except.ok (fun _ => ()) members s chars limit keep = .ok it →
    it.str = s ∧ it.limit = limit ∧ it.keepempty = keep ∧
    ∀ c, it.splitter c = members c chars) ∧
  (∀ it, eachsplitCharKw (fun _ => true) some (fun _ => ()) (fun _ => ())
      (fun _ => true) Except.ok (fun _ => ()) equal s delimiter limit keep = .ok it →
    it.str = s ∧ it.limit = limit ∧ it.keepempty = keep ∧
    ∀ c, it.splitter.f c it.splitter.x () = equal c delimiter) ∧
  (∀ it, eachrsplitCharKw (fun _ => true) some (fun _ => ()) (fun _ => ())
      (fun _ => true) Except.ok (fun _ => ()) equal s delimiter limit keep = .ok it →
    it.str = s ∧ it.limit = limit ∧ it.keepempty = keep ∧
    ∀ c, it.splitter.f c it.splitter.x () = equal c delimiter)

def SplitDelimiters : Prop := ∀ {S C : Type}
    (members : C → List C → ExceptT Unit Option JuliaLean.base.operators.Truth)
    (equal : C → C → Except Unit Bool) (s : S) (chars : List C) delimiter limit keep,
  SplitDelimitersAt members equal s chars delimiter limit keep
def SplitDelimitersReasonable : Prop := ∀ {S C : Type}
    (members : C → List C → ExceptT Unit Option JuliaLean.base.operators.Truth)
    (equal : C → C → Except Unit Bool) (s : S) (chars : List C) delimiter (limit : Index) keep,
  ReasonableInt limit.val → ReasonableInt chars.length →
  SplitDelimitersAt members equal s chars delimiter limit keep

theorem splitDelimiters_proven : SplitDelimiters := by
  intro S C members equal s chars delimiter limit keep
  unfold SplitDelimitersAt
  refine ⟨?_, ?_, ?_⟩ <;> intro it h
  all_goals
    have h' := Except.ok.inj h
    subst it
    exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem splitDelimiters_weaken : SplitDelimiters → SplitDelimitersReasonable := by
  intro h S C members equal s cs d l k _ _
  exact h members equal s cs d l k
theorem splitDelimiters_reasonable : SplitDelimitersReasonable :=
  splitDelimiters_weaken splitDelimiters_proven

open JuliaLean.base.strings.unicode (CharOps UnicodeError Utf8proc)

private def WhitespaceIterAt {S C E : Type} (cops : CharOps C) (p : Utf8proc)
    (liftU : UnicodeError → E) (methodError : String → E) (err : E)
    (s : S) (limit : Index) (keep : Bool) : Prop :=
  let f := fun c => ExceptT.mk (some ((JuliaLean.base.strings.unicode.isspace cops p c).mapError liftU))
  eachsplitWhitespaceKw (fun _ => true) some (fun _ => err) (fun _ => err) (fun _ => true)
      Except.ok methodError cops p liftU s limit keep =
    .ok (⟨s, f, limit, keep⟩ : SplitIteratorModel S (C → ExceptT E Option Bool)) ∧
  eachrsplitWhitespaceKw (fun _ => true) some (fun _ => err) (fun _ => err) (fun _ => true)
      Except.ok methodError cops p liftU s limit keep =
    .ok (⟨s, f, limit, keep⟩ : RSplitIteratorModel S (C → ExceptT E Option Bool))

def WhitespaceIter : Prop := ∀ {S C E : Type} (cops : CharOps C) p (liftU : UnicodeError → E)
    methodError err (s : S) limit keep, WhitespaceIterAt cops p liftU methodError err s limit keep
def WhitespaceIterReasonable : Prop := ∀ {S C E : Type} (cops : CharOps C) p (liftU : UnicodeError → E)
    methodError err (s : S) (limit : Index) keep,
  ReasonableInt limit.val → WhitespaceIterAt cops p liftU methodError err s limit keep

theorem whitespaceIter_proven : WhitespaceIter := by
  intro S C E cops p liftU m e s n k
  exact ⟨rfl, rfl⟩
theorem whitespaceIter_weaken : WhitespaceIter → WhitespaceIterReasonable := by
  intro h S C E cops p liftU m e s n k _
  exact h cops p liftU m e s n k
theorem whitespaceIter_reasonable : WhitespaceIterReasonable := whitespaceIter_weaken whitespaceIter_proven

open JuliaLean.Strings (JStr JSub substring isvalidAt_iff)
open JuliaLean.StringUtil (Good lastIdx tail_bytes lastIdx_zero lastIdx_pos valid_le_thisZ
  split_substring_empty substring_unchecked substring_checked)

private def RestAt (s : JStr) (i : Index) : Prop :=
  Good s i.val → ∃ out : JSub,
    restFast (fun t j => substring t j (lastIdx t)) s i = .ok out ∧
      out.view.bytes = s.bytes.drop (i.val - 1).toNat

def RestSuffix : Prop := ∀ s i, RestAt s i
def RestSuffixReasonable : Prop := ∀ (s : JStr) (i : Index),
  ReasonableInt s.bytes.length → ReasonableInt i.val → RestAt s i

private theorem checkedTail (s : JStr) (i : Index) (hi : Good s i.val) :
    substring s i (lastIdx s) true = substring s i (lastIdx s) false := by
  by_cases he : (lastIdx s).val < i.val
  · exact (split_substring_empty s i _ true he).trans
      (split_substring_empty s i _ false he).symm
  · have hle : i.val ≤ (lastIdx s).val := Int.not_lt.mp he
    have hne : 1 ≤ s.bytes.length := Nat.pos_of_ne_zero fun hz =>
      (by decide : ¬ (1 : Int) ≤ 0)
        (Int.le_trans hi.1 (by simpa only [lastIdx_zero s hz] using hle))
    obtain ⟨hl, hv, e, hn, _⟩ := lastIdx_pos s hne
    have hj : (lastIdx s).val ≤ s.bytes.length := by simpa only [hl] using hv.2.1
    have hvi := (isvalidAt_iff s i).2 (hi.2.2 (Int.le_trans hle hj))
    have hvj : JuliaLean.Strings.isvalidAt s (lastIdx s) = true :=
      (isvalidAt_iff s (lastIdx s)).2 (by simpa only [hl] using hv)
    exact (substring_checked s i (lastIdx s) e hi.1 hle hj hvi hvj hn).trans
      (substring_unchecked s i (lastIdx s) e hle hn).symm

theorem restSuffix_proven : RestSuffix := by
  intro s i hi
  obtain ⟨out, hout, hbytes⟩ := tail_bytes s i hi
  refine ⟨out, ?_, hbytes⟩
  rw [restFast, checkedTail s i hi]
  exact hout

theorem restSuffix_weaken : RestSuffix → RestSuffixReasonable := fun h s i _ _ => h s i
theorem restSuffix_reasonable : RestSuffixReasonable := restSuffix_weaken restSuffix_proven

open JuliaLean.base.array (MemoryLayoutMetadata MutableMemory)
open JuliaLean.base.strings.substring (SubString)

private def CollectWhitespaceAt {S C E : Type}
    (layout : MemoryLayoutMetadata) (liftA : JuliaLean.base.array.Error → E)
    (ops : SplitStringOps S (SubString S) E)
    (next prev : (C → ExceptT E Option Bool) → S → Index → ExceptT E Option (Option (Index × Index)))
    (cops : CharOps C) (p : Utf8proc) (liftU : UnicodeError → E)
    (s : S) (limit : Index) (keep : Bool) (mem : MutableMemory (SubString S)) (err : E) : Prop :=
  let invalid := fun _ : Index => false
  let valid := fun _ : Index => true
  let limitError := fun _ : Index => err
  let keepError := fun _ : Bool => err
  let method := fun _ : String => err
  let whitespace := isspaceM cops p liftU
  (splitWhitespaceKw invalid some limitError keepError valid Except.ok method
      layout liftA ops next cops p liftU s limit keep).run.run mem = some (.error err, mem) ∧
  (rsplitWhitespaceKw invalid some limitError keepError valid Except.ok method
      layout liftA ops prev cops p liftU s limit keep).run.run mem = some (.error err, mem) ∧
  (splitWhitespaceKw valid some limitError keepError valid Except.ok method layout
      liftA ops next cops p liftU s limit keep).run.run mem =
    (splitGeneric valid Except.ok method layout liftA ops next s whitespace limit keep).run.run mem ∧
  (rsplitWhitespaceKw valid some limitError keepError valid Except.ok method layout
      liftA ops prev cops p liftU s limit keep).run.run mem =
    (rsplitGeneric valid Except.ok method layout liftA ops prev s whitespace limit keep).run.run mem

def CollectWhitespace : Prop := ∀ {S C E : Type} layout liftA (ops : SplitStringOps S (SubString S) E)
    next prev (cops : CharOps C) p liftU s limit keep mem err,
  CollectWhitespaceAt layout liftA ops next prev cops p liftU s limit keep mem err
def CollectWhitespaceReasonable : Prop := ∀ {S C E : Type}
    layout liftA (ops : SplitStringOps S (SubString S) E)
    next prev (cops : CharOps C) p liftU s (limit : Index) keep mem err,
  ReasonableInt limit.val → CollectWhitespaceAt layout liftA ops next prev cops p liftU s limit keep mem err

theorem collectWhitespace_proven : CollectWhitespace := by
  intro S C E l a o n v c p u s i k m e
  exact ⟨rfl, rfl, rfl, rfl⟩
theorem collectWhitespace_weaken : CollectWhitespace → CollectWhitespaceReasonable := by
  intro h S C E l a o n v c p u s i k m e _
  exact h l a o n v c p u s i k m e
theorem collectWhitespace_reasonable : CollectWhitespaceReasonable :=
  collectWhitespace_weaken collectWhitespace_proven

private def entry (id lines summary : String) (fns : List String) (p t rp w rt : Lean.Name) : Entry :=
  { id := id, juliaFile := "base/strings/util.jl", juliaFns := fns,
    source := "base/strings/util.jl:" ++ lines, statement := summary, status := .proven,
    prop := p, thm := some t, rprop := some rp, rweaken := some w, rstatus := .proven, rthm := some rt }

def entries : List Entry := [
  entry "stringutil-default-whitespace-runs" "423,457,486"
    "Whitespace stripping returns a view of the input with exactly the maximal leading, trailing, or both whitespace runs removed; predicate errors propagate."
    ["lstrip(::AbstractString)", "rstrip(::AbstractString)", "strip(::AbstractString)"]
    ``WhitespaceStrip ``whitespaceStrip_proven ``WhitespaceStripReasonable ``whitespaceStrip_weaken ``whitespaceStrip_reasonable,
  entry "stringutil-reject-string-strip-pattern" "425,459,488"
    "A string passed as a strip pattern raises ArgumentError for every source and pattern, rather than being interpreted as a set of characters."
    ["lstrip(::AbstractString, ::AbstractString)", "rstrip(::AbstractString, ::AbstractString)",
      "strip(::AbstractString, ::AbstractString)"]
    ``StripRejectsString ``stripRejectsString_proven ``StripRejectsStringReasonable ``stripRejectsString_weaken ``stripRejectsString_reasonable,
  entry "stringutil-bound-affix-predicates" "175,198,209"
    "The fixed byte-list predicates test suffixes, prefixes, and contiguous occurrences in the subsequently supplied input."
    ["endswith(s)", "startswith(s)", "contains(needle)"]
    ``AffixPredicates ``affixPredicates_proven ``AffixPredicatesReasonable ``affixPredicates_weaken ``affixPredicates_reasonable,
  entry "stringutil-io-byte-prefix-after-conversion" "99-105"
    "String prefixes test the next unread bytes and restore the position; a failed AbstractString conversion propagates before any stream operation."
    ["startswith(io::IO, prefix::UTF8String)", "startswith(io::IO, prefix::AbstractString)"]
    ``PrefixPeek ``prefixPeek_proven ``PrefixPeekReasonable ``prefixPeek_weaken ``prefixPeek_reasonable,
  entry "stringutil-ascii-after-conversion" "1364"
    "The converted string passes ASCII validation exactly when every converted byte is below 128."
    ["ascii(::AbstractString)"]
    ``AsciiAfterConversion ``asciiAfterConversion_proven ``AsciiAfterConversionReasonable
    ``asciiAfterConversion_weaken ``asciiAfterConversion_reasonable,
  entry "stringutil-replacement-byte-payloads" "1011-1012,1023-1026"
    "Literal replacement appends its bytes; function replacement receives the matched range, or just its first character for a predicate pattern."
    ["_replace(::IO, ::Union{AbstractString,AbstractChar}, str, r, pattern)",
      "_replace(::IO, ::Function, str, r, pattern)", "_replace(::IO, ::Function, str, r, ::Function)"]
    ``ReplacementBytes ``replacementBytes_proven ``ReplacementBytesReasonable
    ``replacementBytes_weaken ``replacementBytes_reasonable,
  entry "stringutil-replacement-rendering-and-count" "1013-1022"
    "Positioned output appends the printed payload and counts by position difference; other output writes the representation bytes."
    ["_replace(io, repl, str, r, pattern)"]
    ``ReplacementShown ``replacementShown_proven ``ReplacementShownReasonable
    ``replacementShown_weaken ``replacementShown_reasonable,
  entry "stringutil-replacement-pattern-matching" "1031-1032"
    "Character patterns test equality and character collections test membership."
    ["_pat_replacer(::AbstractChar)", "_pat_replacer(::Union{Tuple,AbstractVector,Set})"]
    ``ReplacementPatterns ``replacementPatterns_proven ``ReplacementPatternsReasonable
    ``replacementPatterns_weaken ``replacementPatterns_reasonable,
  entry "stringutil-string-iterator-view-traits" "783-786,810-812,879-882"
    "Split and partition iterators report views of the original parent type even for a substring source; split iterators require dynamic result sizing."
    ["eltype(::Type{<:SplitIterator})", "eltype(::Type{PartitionIterator})",
      "eltype(::Type{<:RSplitIterator})", "IteratorSize(::Type{<:SplitIterator})",
      "IteratorSize(::Type{<:RSplitIterator})"]
    ``SplitTraits ``splitTraits_proven ``SplitTraitsReasonable ``splitTraits_weaken ``splitTraits_reasonable,
  entry "stringutil-padding-stringification-order" "511,564"
    "Source conversion errors precede pad conversion errors; if the converted source already meets the width, the result is the source bytes."
    ["lpad(s, n::Integer, p::Union{AbstractChar,AbstractString})",
      "rpad(s, n::Integer, p::Union{AbstractChar,AbstractString})"]
    ``PaddingStringifies ``paddingStringifies_proven ``PaddingStringifiesReasonable
    ``paddingStringifies_weaken ``paddingStringifies_reasonable,
  entry "stringutil-hex-character-nibble-range" "1276-1277"
    "Hexadecimal character decoding never returns more than a nibble, and propagates failures from an AbstractChar conversion."
    ["number_from_hex(::AbstractChar)", "number_from_hex(::Char)"]
    ``HexadecimalCharacters ``hexadecimalCharacters_proven ``HexadecimalCharactersReasonable
    ``hexadecimalCharacters_weaken ``hexadecimalCharacters_reasonable,
  entry "stringutil-split-delimiter-predicate-application" "823-828,891-892"
    "The iterator retains its input and keyword settings; candidates are tested using collection membership or the fixed character equality in the correct argument order."
    ["eachsplit(::AbstractString, ::Union{Tuple,AbstractVector,Set})",
      "eachsplit(::AbstractString, ::AbstractChar)", "eachrsplit(::AbstractString, ::AbstractChar)"]
    ``SplitDelimiters ``splitDelimiters_proven ``SplitDelimitersReasonable
    ``splitDelimiters_weaken ``splitDelimiters_reasonable,
  entry "stringutil-whitespace-iterator-predicates" "831-832,895-896"
    "Whitespace iterators retain their limit and empty-piece setting and classify each candidate using Julia's Unicode whitespace predicate, including its failures."
    ["eachsplit(::AbstractString)", "eachrsplit(::AbstractString)"]
    ``WhitespaceIter ``whitespaceIter_proven ``WhitespaceIterReasonable
    ``whitespaceIter_weaken ``whitespaceIter_reasonable,
  entry "stringutil-rest-checked-byte-suffix" "1366"
    "Starting at a valid character index or one past the end, rest returns a view with exactly the remaining bytes."
    ["Base.rest(::Union{String,SubString{String}}, i)"]
    ``RestSuffix ``restSuffix_proven ``RestSuffixReasonable ``restSuffix_weaken ``restSuffix_reasonable,
  entry "stringutil-whitespace-collection-keyword-order" "964-966,1007-1009"
    "Keyword rejection leaves the array store unchanged. Accepted whitespace splits use the Unicode predicate and preserve the collection direction and empty-piece option."
    ["split(::AbstractString)", "rsplit(::AbstractString)"]
    ``CollectWhitespace ``collectWhitespace_proven ``CollectWhitespaceReasonable
    ``collectWhitespace_weaken ``collectWhitespace_reasonable
]

end JuliaLean.Proofs.base.strings.util.ExtendedContracts
