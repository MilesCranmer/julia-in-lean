import JuliaLean.Proofs.base.strings.io.EscapeRoundtripHelpersHex
import JuliaLean.Proofs.base.strings.io.EscapeRoundtripHelpersDecode

namespace JuliaLean.Derived.Topic8.Group8

 theorem g8IoByteList (bs : ByteArray) : bs.toList = bs.data.toList := by
  have loop : ∀ (i : Nat) (acc : List UInt8),
      ByteArray.toList.loop bs i acc = acc.reverse ++ bs.data.toList.drop i := by
    intro i acc
    fun_induction ByteArray.toList.loop bs i acc with
    | case1 i acc h ih =>
      rw [ih, List.reverse_cons, List.append_assoc]
      have hsize : i < bs.data.toList.length := h
      rw [List.drop_eq_getElem_cons hsize]
      simp only [List.singleton_append, Array.getElem_toList]
      congr 2
      cases bs with
      | mk data => exact getElem!_pos data i h
    | case2 i acc h =>
      have hsize : bs.data.toList.length ≤ i := Nat.le_of_not_gt h
      rw [List.drop_eq_nil_of_le hsize, List.append_nil]
  unfold ByteArray.toList
  rw [loop]
  rfl

end JuliaLean.Derived.Topic8.Group8

namespace JuliaLean.Proofs.base.strings.io.EscapeRoundtrip

open JuliaLean JuliaLean.base JuliaLean.base.show JuliaLean.base.strings.io
open JuliaLean.Show.EscRT
open JuliaLean.Show (ac cpOf asc)
open JuliaLean.Proofs.base.intfuncs (exactDigitCallees)
open JuliaLean.Derived.Topic8.Group8 (g8IoByteList)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure EncodeOutput {E V : Type} {cio : CharIO (BufferShowM (StrIOError E)) Unit V}
    {io : JIO Unit V} (out : Output cio io) where
  text : ∀ s, out.emits (printStr cio.prims io s) (show.lit s)
  pair : ∀ c d, out.emits (printValues cio.prims io [printChar cio io c, printChar cio io d])
    (JuliaLean.Show.writeChar c ++ JuliaLean.Show.writeChar d)
  prefixed : ∀ s bs, out.emits (printEscapePrefixed cio io s bs) (show.lit s ++ bs)

private def encodeAct {E V : Type} (cio : CharIO (BufferShowM (StrIOError E)) Unit V)
    (io : JIO Unit V) (P : strings.unicode.Utf8proc) (c : JChar) (next : Option JChar) :
    BufferShowM (StrIOError E) Unit := do
  let isprint := fun c => ofUnicode (E := E) (strings.unicode.isprint strings.unicode.charOps P c)
  if [asciiLit 0x22].contains c then
    printValues cio.prims io [printChar cio io (asciiLit 0x5c), printChar cio io c]
  else if ([] : List JChar).contains c then
    printChar cio io c
  else if strings.basic.isasciiChar c then
    if c == asciiLit 0 then printStr cio.prims io (escapeNul next)
    else if c == asciiLit 0x1b then printStr cio.prims io "\\e"
    else if c == asciiLit 0x5c then printStr cio.prims io "\\\\"
    else if asciiLit 0x07 ≤ c ∧ c ≤ asciiLit 0x0d then do
      let l ← controlLetter (E := E) c
      printValues cio.prims io [printChar cio io (asciiLit 0x5c), printChar cio io l]
    else if ← isprint c then printChar cio io c
    else printEscapePrefixed cio io "\\x" (← hexCodepoint (E := E) exactDigitCallees c 2)
  else if !char.isoverlong_Char c && !char.ismalformedChar c then
    if !false && (← isprint c) then printChar cio io c
    else if c ≤ asciiLit 0x7f then
      printEscapePrefixed cio io "\\x" (← hexCodepoint (E := E) exactDigitCallees c 2)
    else if c ≤ (0xefbfbf00 : UInt32) then
      printEscapePrefixed cio io "\\u" (← hexCodepoint (E := E) exactDigitCallees c
        (if false || needFullHex next then 4 else 2))
    else
      printEscapePrefixed cio io "\\U" (← hexCodepoint (E := E) exactDigitCallees c
        (if false || needFullHex next then 8 else 4))
  else
    for b in charUtf8Bytes c do
      printEscapePrefixed cio io "\\x" (← show.stringBits exactDigitCallees (JInt.wrap .u8 b.toNat)
        (JInt.wrap .i64 16) (JInt.wrap .i64 2))

private theorem litNull : show.lit "\\0" = asc ['\\', '0'] := by
  simp only [show.lit, String.toUTF8_eq_toByteArray, g8IoByteList] <;> rfl

private theorem litHexNull : show.lit "\\x00" = asc ['\\', 'x', '0', '0'] := by
  simp only [show.lit, String.toUTF8_eq_toByteArray, g8IoByteList] <;> rfl

private theorem litHex : show.lit "\\x" = asc ['\\', 'x'] := by
  simp only [show.lit, String.toUTF8_eq_toByteArray, g8IoByteList] <;> rfl

private theorem litShortUnicode : show.lit "\\u" = asc ['\\', 'u'] := by
  simp only [show.lit, String.toUTF8_eq_toByteArray, g8IoByteList] <;> rfl

private theorem litLongUnicode : show.lit "\\U" = asc ['\\', 'U'] := by
  simp only [show.lit, String.toUTF8_eq_toByteArray, g8IoByteList] <;> rfl

private theorem litEscape : show.lit "\\e" = asc ['\\', 'e'] := by
  simp only [show.lit, String.toUTF8_eq_toByteArray, g8IoByteList] <;> rfl

private theorem litBackslash : show.lit "\\\\" = asc ['\\', '\\'] := by
  simp only [show.lit, String.toUTF8_eq_toByteArray, g8IoByteList] <;> rfl

private theorem nativeNul (next : Option JChar) : show.lit (escapeNul next) =
    if octB next then asc ['\\', 'x', '0', '0'] else asc ['\\', '0'] := by
  cases next with
  | none =>
    simp only [escapeNul, octB, Bool.false_eq_true, ite_false]
    exact litNull
  | some c =>
    change show.lit (if ac 0x30 ≤ c ∧ c ≤ ac 0x37 then "\\x00" else "\\0") =
      (if decide (ac 0x30 ≤ c) && decide (c ≤ ac 0x37) then asc ['\\', 'x', '0', '0']
        else asc ['\\', '0'])
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    split
    · exact litHexNull
    · exact litNull

private theorem nativeCodeHex {E : Type} (c u : UInt32) (pad : Nat) (hp : pad ≤ 8)
    (hu : JuliaLean.Strings.codepoint c = .ok u) :
    (hexCodepoint (E := E) exactDigitCallees c pad : BufferShowM (StrIOError E) Bytes) =
      pure (JuliaLean.Show.hexStr (cpOf c).toNat pad) := by
  have hn := UInt32.toNat_lt u
  have hval : (JInt.wrap .u32 (u.toNat : Int)).val = u.toNat :=
    wrapInt_of_inRange .u32 _ (by
      change 0 ≤ (u.toNat : Int) ∧ (u.toNat : Int) ≤ 4294967295; omega)
  simp only [hexCodepoint, (codepointNative hu).1, ofChar, ofUnicode, strings.unicode.liftChar,
    pure_bind, cpOf, hu]
  exact nativeHex (JInt.wrap .u32 u.toNat) _ _ rfl hval hp (by omega)

private theorem byteEscape {E V : Type} {cio : CharIO (BufferShowM (StrIOError E)) Unit V}
    {io : JIO Unit V} {out : Output cio io} (o : EncodeOutput out) (b : UInt8) :
    out.emits (do printEscapePrefixed cio io "\\x" (← show.stringBits exactDigitCallees
      (JInt.wrap .u8 b.toNat) (JInt.wrap .i64 16) (JInt.wrap .i64 2))) (hx b) := by
  have hn := UInt8.toNat_lt b
  have hv : (JInt.wrap .u8 (b.toNat : Int)).val = b.toNat :=
    wrapInt_of_inRange .u8 _ (by
      change 0 ≤ (b.toNat : Int) ∧ (b.toNat : Int) ≤ 255; omega)
  have hhex := nativeHex (E := E) (JInt.wrap .u8 b.toNat) b.toNat 2 rfl hv (by decide) (by omega)
  change (show.stringBits exactDigitCallees (JInt.wrap .u8 b.toNat)
    (JInt.wrap .i64 16) (JInt.wrap .i64 (2 : Int)) : BufferShowM (StrIOError E) Bytes) = _ at hhex
  rw [hhex]
  simpa only [pure_bind, litHex, hx] using o.prefixed "\\x" (JuliaLean.Show.hexStr b.toNat 2)

private theorem bytesEscape {E V : Type} {cio : CharIO (BufferShowM (StrIOError E)) Unit V}
    {io : JIO Unit V} {out : Output cio io} (o : EncodeOutput out) (bs : List UInt8) :
    out.emits (do
      for b in bs do
        printEscapePrefixed cio io "\\x" (← show.stringBits exactDigitCallees (JInt.wrap .u8 b.toNat)
          (JInt.wrap .i64 16) (JInt.wrap .i64 2))) (bs.flatMap hx) := by
  induction bs with
  | nil => exact out.empty
  | cons b bs ih =>
    simp only [List.forIn_cons, bind_assoc, pure_bind, List.flatMap_cons]
    simpa only [bind_assoc] using out.seq (byteEscape o b) ih

private theorem pieceToBytes (P : strings.unicode.Utf8proc) (c : JChar) (next : Option JChar)
    (h : IsA c ∨ IsX c ∨ IsM c) :
    (escapePiece P c next).flatMap JuliaLean.Show.writeChar =
      escCharP (printable P c) (octB next) (JuliaLean.Show.needFullHex next) c := by
  by_cases ha : JuliaLean.Strings.isasciiChar c = true
  · simp only [escapePiece, ha, if_true, flat_acB]
  have hn := Bool.eq_false_iff.mpr ha
  simp only [escapePiece, hn, Bool.false_eq_true, if_false, escCharC_bytes, escChar_eq]
  rcases h with ⟨b, hb, rfl⟩ | ⟨hbig, hwf⟩ | ⟨_, n, hlo, hhi, hcn⟩
  · have htab := ascii_tab ⟨b.toNat, hb⟩
    rw [u8_of b] at htab
    rw [htab] at hn
    contradiction
  · rw [escP_X _ _ _ _ hn hwf, escP_X _ _ _ _ hn hwf]
  · obtain ⟨hu, hm, _⟩ := JuliaLean.MissingChar.CharPf.dec_all c n (by omega) hcn
    have hv : n.toUInt32.toNat = n := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [printableNonAscii P hu hm (by rw [hv]; exact hlo) (by rw [hv]; exact hhi)]

private theorem asciiCode (b : UInt8) (hb : b.toNat < 128) :
    JuliaLean.Strings.codepoint (acB b) = .ok b.toUInt32 := by
  have hs : acB b < (0x80000000 : UInt32) := UInt32.lt_iff_toNat_lt.mpr (by
    rw [show (acB b).toNat = b.toNat * 2 ^ 24 from JuliaLean.Show.v1 b]
    change b.toNat * 2 ^ 24 < 2147483648
    omega)
  simp only [JuliaLean.Strings.codepoint, hs, if_true]
  apply congrArg Except.ok
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    show (acB b).toNat = b.toNat * 16777216 from JuliaLean.Show.v1 b, UInt8.toNat_toUInt32]
  change b.toNat * 16777216 / 16777216 = b.toNat
  omega

private theorem controlBytes {E V : Type} {cio : CharIO (BufferShowM (StrIOError E)) Unit V}
    {io : JIO Unit V} {out : Output cio io} (o : EncodeOutput out) (c : JChar)
    (b : UInt8) (hc : c = acB b) (hb : b.toNat < 128)
    (hr : asciiLit 0x07 ≤ c ∧ c ≤ asciiLit 0x0d) :
    out.emits (do
      let l ← controlLetter (E := E) c
      printValues cio.prims io [printChar cio io (asciiLit 0x5c), printChar cio io l])
      [0x5c, (asc ['a', 'b', 't', 'n', 'v', 'f', 'r']).getD ((cpOf c).toNat - 7) 0] := by
  subst c
  have h := asciiCode b hb
  have hlo := UInt32.le_iff_toNat_le.mp hr.1
  have hhi := UInt32.le_iff_toNat_le.mp hr.2
  rw [show (acB b).toNat = b.toNat * 2 ^ 24 from JuliaLean.Show.v1 b] at hlo hhi
  change 117440512 ≤ _ at hlo
  change _ ≤ 218103808 at hhi
  have hnat : (b.toUInt32).toNat = b.toNat := UInt8.toNat_toUInt32 b
  simp only [controlLetter, (codepointNative h).1, cpOf, h, ofChar, ofUnicode,
    strings.unicode.liftChar, pure_bind, hnat]
  have hindex : b.toNat - 7 < 7 := by omega
  have table : ∀ i : Fin 7,
      "abtnvfr".toList[i.val]?.map (fun ch => JuliaLean.Show.writeChar (asciiLit ch.toNat.toUInt32)) =
        some [(asc ['a', 'b', 't', 'n', 'v', 'f', 'r']).getD i.val 0] := by decide +kernel
  have ht := table ⟨b.toNat - 7, hindex⟩
  cases hch : "abtnvfr".toList[b.toNat - 7]? with
  | none => rw [hch] at ht; cases ht
  | some ch =>
    rw [hch] at ht
    have hb := Option.some.inj ht
    dsimp only
    rw [pure_bind]
    simpa only [hb, show JuliaLean.Show.writeChar (asciiLit 0x5c) = [0x5c] from rfl,
      List.singleton_append] using
      o.pair (asciiLit 0x5c) (asciiLit ch.toNat.toUInt32)

private theorem emitPiece {E V : Type} {cio : CharIO (BufferShowM (StrIOError E)) Unit V}
    {io : JIO Unit V} {out : Output cio io} (o : EncodeOutput out)
    (P : strings.unicode.Utf8proc) (c : JChar) (next : Option JChar) (h : IsA c ∨ IsX c ∨ IsM c) :
    out.emits (encodeAct cio io P c next) ((escapePiece P c next).flatMap JuliaLean.Show.writeChar) := by
  rw [pieceToBytes P c next h]
  have ascii_eq : strings.basic.isasciiChar c = JuliaLean.Strings.isasciiChar c := rfl
  have hn : (ofUnicode (E := E) (strings.unicode.isprint strings.unicode.charOps P c) :
      BufferShowM (StrIOError E) Bool) = pure (printable P c) := by rw [printableNative]; rfl
  have quote : ([asciiLit 0x22] : List JChar).contains c = true ↔ c = ac 0x22 := by
    rw [List.contains_iff_mem, List.mem_singleton, show asciiLit 0x22 = ac 0x22 from rfl]
  have a0 : asciiLit 0 = ac 0 := rfl
  have a7 : asciiLit 7 = ac 7 := rfl
  have a13 : asciiLit 13 = ac 13 := rfl
  have a27 : asciiLit 27 = ac 27 := rfl
  have a92 : asciiLit 92 = ac 92 := rfl
  have a127 : asciiLit 127 = ac 127 := rfl
  simp only [encodeAct, escCharP, quote, ascii_eq, malformedNative, overlongNative, fullHexNative,
    List.contains_nil, Bool.false_eq_true, List.mem_singleton, List.mem_nil_iff,
    beq_iff_eq, if_false, hn, pure_bind, Bool.not_false, Bool.true_and,
    a0, a7, a13, a27, a92, a127, Bool.and_eq_true, decide_eq_true_eq]
  change out.emits (if c = ac 0x22 then _ else _) (if c = ac 0x22 then _ else _)
  by_cases hq : c = ac 0x22
  · subst c
    simp only [if_pos (rfl : ac 0x22 = ac 0x22), ite_true]
    simpa only [show JuliaLean.Show.writeChar (ac 0x5c) = [0x5c] from rfl,
      List.singleton_append] using o.pair (ac 0x5c) (ac 0x22)
  simp only [hq, if_false]
  rcases h with ⟨b, hb, rfl⟩ | ⟨hbig, hwf⟩ | ⟨_, n, hlo, hhi, hcn⟩
  · have ha := ascii_tab ⟨b.toNat, hb⟩
    rw [u8_of b] at ha
    simp only [ha, if_true]
    by_cases h0 : acB b = ac 0
    · simp only [h0, if_true, ← nativeNul]; exact o.text (escapeNul next)
    simp only [h0, if_false]
    by_cases he : acB b = ac 0x1b
    · simp only [he, if_true, ← litEscape]; exact o.text "\\e"
    simp only [he, if_false]
    by_cases hs : acB b = ac 0x5c
    · simp only [hs, if_true, ← litBackslash]; exact o.text "\\\\"
    simp only [hs, if_false]
    by_cases hc : ac 7 ≤ acB b ∧ acB b ≤ ac 13
    · simp only [hc, if_true]
      exact controlBytes o (acB b) b rfl hb hc
    simp only [hc, if_false]
    cases hprint : printable P (acB b)
    · simp only [hprint, Bool.false_eq_true, if_false]
      rw [nativeCodeHex (E := E) (acB b) b.toUInt32 2 (by decide) (asciiCode b hb), pure_bind]
      simpa only [litHex] using o.prefixed "\\x" (JuliaLean.Show.hexStr (cpOf (acB b)).toNat 2)
    · simp only [hprint, if_true]; exact out.char (acB b)
  · have hnot : ¬ ((!JuliaLean.Strings.isoverlong c) = true ∧ (!JuliaLean.Strings.ismalformed c) = true) := by
      intro h
      have ht := Bool.and_eq_true_iff.mpr h
      rw [hwf] at ht
      cases ht
    simp only [nonascii _ hbig, Bool.false_eq_true, if_false, hnot, hexBytes_eq, bytesNative]
    exact bytesEscape o (JuliaLean.Show.writeChar c)
  · obtain ⟨hu, hm, hov⟩ := JuliaLean.MissingChar.CharPf.dec_all c n (by omega) hcn
    have hbig : 2147483648 ≤ c.toNat := by
      rw [hcn]; have := (enc_bounds n hlo (by omega)).1; omega
    have h7 : ¬ c ≤ ac 0x7f := by
      rw [UInt32.le_iff_toNat_le]; change ¬ c.toNat ≤ 2130706432; omega
    simp only [nonascii _ hbig, Bool.false_eq_true, if_false, hm, hov,
      Bool.not_false, Bool.true_and, true_and, if_true, h7]
    cases hprint : printable P c
    · simp only [hprint, Bool.false_eq_true, if_false]
      by_cases hle : c ≤ (0xefbfbf00 : UInt32)
      · let pad := if JuliaLean.Show.needFullHex next then 4 else 2
        have hp : pad ≤ 8 := by dsimp [pad]; split <;> decide
        simp only [hle, if_true, Bool.false_or]
        rw [nativeCodeHex (E := E) c _ pad hp hu, pure_bind]
        simpa only [litShortUnicode] using o.prefixed "\\u" (JuliaLean.Show.hexStr (cpOf c).toNat pad)
      · let pad := if JuliaLean.Show.needFullHex next then 8 else 4
        have hp : pad ≤ 8 := by dsimp [pad]; split <;> decide
        simp only [hle, if_false, Bool.false_or]
        rw [nativeCodeHex (E := E) c _ pad hp hu, pure_bind]
        simpa only [litLongUnicode] using o.prefixed "\\U" (JuliaLean.Show.hexStr (cpOf c).toNat pad)
    · simp only [hprint, if_true]; exact out.char c

private theorem bindIf {E α β : Type} (p : Prop) [Decidable p]
    (x y : BufferShowM E α) (f : α → BufferShowM E β) :
    ((if p then x else y) >>= f) = (if p then x >>= f else y >>= f) := by
  split <;> rfl

theorem encodeLoopNative {E V : Type} {cio : CharIO (BufferShowM (StrIOError E)) Unit V}
    {io : JIO Unit V} {out : Output cio io} (o : EncodeOutput out)
    (P : strings.unicode.Utf8proc) (step : JInt64 → Option (JChar × JInt64))
    (passes : Nat) (a : Stateful) (cs : List JChar) (ht : Trace step a cs)
    (hlen : cs.length ≤ passes) (hclass : ∀ c ∈ cs, IsA c ∨ IsX c ∨ IsM c) :
    out.emits (escapeLoop (E := E) (fun i => pure (step i)) cio P exactDigitCallees io
      [asciiLit 0x22] [] false false passes a)
      ((escapeChars P cs).flatMap JuliaLean.Show.writeChar) := by
  induction passes generalizing a cs with
  | zero =>
    have hnil : cs = [] := List.length_eq_zero_iff.mp (by omega)
    subst cs
    exact out.empty
  | succ passes ih =>
    cases cs with
    | nil =>
      cases a with
      | mk fuel next =>
        change next = none at ht
        subst next
        simpa only [escapeLoop, popfirst, pure_bind, escapeChars, List.flatMap_nil] using out.empty
    | cons c cs =>
      obtain ⟨b, hb, hpop⟩ := tracePop (m := BufferShowM (StrIOError E)) ht
      simp only [escapeLoop, hpop, pure_bind, escapeChars, List.flatMap_append]
      have hpiece := emitPiece o P c b.peek (hclass c (by simp))
      rw [tracePeek hb] at hpiece ⊢
      have hseq := out.seq hpiece
        (ih b cs hb (by simp only [List.length_cons] at hlen; omega)
          (fun x hx => hclass x (by simp [hx])))
      simp only [encodeAct, bindIf, bind_assoc] at hseq
      exact hseq

end JuliaLean.Proofs.base.strings.io.EscapeRoundtrip
