import JuliaLean.Proofs.base.strings.io.escapeRoundTrip
import JuliaLean.Proofs.base.strings.unicode
import JuliaLean.Proofs.base.intfuncs

namespace JuliaLean.Proofs.base.strings.io.EscapeRoundtrip

open JuliaLean JuliaLean.base JuliaLean.base.show JuliaLean.base.strings.io
open JuliaLean.Show.EscRT

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open JuliaLean.Show (ac cpOf charOfCp UData)

private theorem continued (s : JString) (i : JInt64) (u : UInt32) :
    strings.string.iterateContinued strings.string.stringNcodeunits
      strings.string.stringByteAt s i u = JuliaLean.Strings.iterateContinued s i u := by
  simp only [strings.string.iterateContinued, Id.run, pure, strings.string.stringNcodeunits,
    strings.string.ncodeunits, strings.string.stringCoreSizeof, strings.string.stringByteAt,
    JuliaLean.Strings.iterateContinued, JuliaLean.Strings.ncodeunits, JuliaLean.Strings.cu,
    JuliaLean.Strings.isCont]
  rfl

theorem iterateNative (s : JString) (i : JInt64) :
    strings.string.stringIterate s i = JuliaLean.Strings.iterate s i := by
  simp only [strings.string.stringIterate, strings.string.iterateString,
    strings.string.stringNcodeunits, strings.string.ncodeunits, strings.string.stringCoreSizeof,
    strings.string.stringByteAt, strings.string.stringBetweenByte, strings.string.between,
    JuliaLean.Strings.iterate, JuliaLean.Strings.cu, JuliaLean.Strings.ncodeunits,
    JuliaLean.Strings.between, continued]
  rfl

/-- The cached next result in `Stateful` followed by its remaining iterator steps. -/
def Trace (step : JInt64 → Option (JChar × JInt64)) : Stateful → List JChar → Prop
  | a, [] => a.next = none
  | a, c :: cs => ∃ i fuel, a = ⟨fuel + 1, some (c, i)⟩ ∧ Trace step ⟨fuel, step i⟩ cs

section

attribute [local irreducible] JuliaLean.Strings.iterate strings.string.stringIterate

private theorem iterateBounds (s : JString) (i : JInt64)
    (hlo : 1 ≤ i.val) (hhi : i.val ≤ s.bytes.length) :
    ∃ c j, JuliaLean.Strings.iterate s i = some (c, j) ∧
      i.val < j.val ∧ j.val ≤ s.bytes.length + 1 := by
  obtain ⟨c, j, h, m, hm, hpos, hlen, _, _⟩ := JuliaLean.Show.iterate_step s i hlo hhi
  exact ⟨c, j, h, by omega, by omega⟩

private theorem traceList (step : JInt64 → Option (JChar × JInt64))
    (lim : Int) (hstop : ∀ i, i.val = lim → step i = none)
    (hstep : ∀ i, 1 ≤ i.val → i.val < lim →
      ∃ c j, step i = some (c, j) ∧ i.val < j.val ∧ j.val ≤ lim) :
    ∀ (fuel : Nat) i, 1 ≤ i.val → i.val ≤ lim → lim - i.val ≤ (fuel : Int) →
      Trace step ⟨fuel, step i⟩ ((JuliaLean.Show.iterList step fuel i).map (·.1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hlo hhi hf
    exact hstop i (by omega)
  | succ f ih =>
    intro i hlo hhi hf
    by_cases h : i.val = lim
    · have he := hstop i h
      simpa only [JuliaLean.Show.iterList, he, List.map_nil, Trace]
    · obtain ⟨c, j, hj, hgt, hle⟩ := hstep i hlo (by omega)
      simp only [JuliaLean.Show.iterList, hj, List.map_cons, Trace]
      exact ⟨j, f, rfl, ih j (by omega) hle (by omega)⟩

private def collectChars (g : JInt64 → Option (JChar × JInt64)) : Nat → JInt64 → List JChar
  | 0, _ => []
  | n + 1, i => stringCharsLoop.match_1 (motive := fun _ => List JChar)
      (g i) (fun _ => []) (fun c j => c :: collectChars g n j)

set_option smartUnfolding false in
private theorem loopModel (s : JString) (fuel : Nat) (i : JInt64) :
    stringCharsLoop s fuel i = collectChars (strings.string.stringIterate s) fuel i := rfl

private theorem collectModel (g : JInt64 → Option (JChar × JInt64)) (fuel : Nat) (i : JInt64) :
    collectChars g fuel i = (JuliaLean.Show.iterList g fuel i).map (·.1) := by
  induction fuel generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [collectChars, JuliaLean.Show.iterList]
    cases g i with
    | none => rfl
    | some p =>
      obtain ⟨c, j⟩ := p
      exact congrArg (List.cons c) (ih j)

private theorem collectLoop (s : JString) (fuel : Nat) (i : JInt64) :
    stringCharsLoop s fuel i =
      (JuliaLean.Show.iterList (JuliaLean.Strings.iterate s) fuel i).map (·.1) := by
  rw [loopModel, collectModel]
  have h : strings.string.stringIterate s = JuliaLean.Strings.iterate s := funext (iterateNative s)
  rw [h]

private theorem enoughList (step : JInt64 → Option (JChar × JInt64))
    (lim : Int) (hstop : ∀ i, i.val = lim → step i = none)
    (hstep : ∀ i, 1 ≤ i.val → i.val < lim →
      ∃ c j, step i = some (c, j) ∧ i.val < j.val ∧ j.val ≤ lim) :
    ∀ (fuel : Nat) i, 1 ≤ i.val → i.val ≤ lim → lim - i.val ≤ (fuel : Int) →
      JuliaLean.Show.iterList step fuel i = JuliaLean.Show.iterList step (fuel + 1) i := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hlo hhi hf
    rw [JuliaLean.Show.iterList_none _ _ _ (hstop i (by omega))]
    rfl
  | succ f ih =>
    intro i hlo hhi hf
    by_cases h : i.val = lim
    · rw [JuliaLean.Show.iterList_none _ f _ (hstop i h),
        JuliaLean.Show.iterList_none _ (f + 1) _ (hstop i h)]
    · obtain ⟨c, j, hj, hgt, hle⟩ := hstep i hlo (by omega)
      rw [JuliaLean.Show.iterList_some _ f _ _ _ hj,
        JuliaLean.Show.iterList_some _ (f + 1) _ _ _ hj,
        ih j (by omega) hle (by omega)]

theorem charsNative (s : JString) : stringChars s = JuliaLean.Strings.chars s := by
  let i := JuliaLean.Strings.ix 1
  have hi : i.val = 1 := rfl
  change stringCharsLoop s s.bytes.length i = (JuliaLean.Strings.collectFrom s (s.bytes.length + 1) i).map (·.1)
  rw [collectLoop, JuliaLean.Show.collectFrom_eq_iterList]
  have e := enoughList (JuliaLean.Strings.iterate s) ((s.bytes.length : Int) + 1)
    (JuliaLean.Strings.iterate_end s) (fun j hj he => iterateBounds s j hj (by omega))
    s.bytes.length i (by omega) (by omega) (by omega)
  rw [e]

theorem initialTrace (s : JString) : Trace (JuliaLean.Strings.iterate s)
    ⟨s.bytes.length + 1, JuliaLean.Strings.iterate s (JuliaLean.Strings.ix 1)⟩
    (JuliaLean.Strings.chars s) := by
  let i := JuliaLean.Strings.ix 1
  have hi : i.val = 1 := rfl
  change Trace _ ⟨_, _⟩ ((JuliaLean.Strings.collectFrom s (s.bytes.length + 1) i).map (·.1))
  rw [JuliaLean.Show.collectFrom_eq_iterList]
  exact traceList (JuliaLean.Strings.iterate s) ((s.bytes.length : Int) + 1)
    (JuliaLean.Strings.iterate_end s) (fun j hj he => iterateBounds s j hj (by omega))
    (s.bytes.length + 1) i (by omega) (by omega) (by omega)

end

open strings.string in
private theorem hintValue (getByte : JInt64 → UInt8) (n : JInt64)
    (hn : 0 ≤ n.val) :
    ∃ hint, thisindStr (fun _ : Unit => n) stringBetweenIndex stringBetweenByte
      (fun _ _ i => .ok (getByte i)) () n = .ok hint ∧ 0 ≤ hint.val := by
  have hb : n.val = 0 ∨ stringBetweenIndex n (JuliaLean.Strings.ix 1) n = true := by
    by_cases hz : n.val = 0
    · exact .inl hz
    · right
      simp only [stringBetweenIndex, between, show (JuliaLean.Strings.ix 1).val = 1 from rfl,
        Bool.and_eq_true, decide_eq_true_eq]
      omega
  have guard (b : Bool) (h : ¬ (!b) = true) : b = true := by cases b <;> simp_all
  unfold thisindStr
  rcases hb with hz | hb
  · simp only [hz, beq_self_eq_true, if_true]
    exact ⟨_, rfl, by decide⟩
  · by_cases hz : n.val = 0
    · simp only [hz, beq_self_eq_true, if_true]
      exact ⟨_, rfl, by decide⟩
    · simp only [beq_iff_eq, hz, if_false, hb, Bool.not_true, Bool.false_eq_true,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
      split
      · exact ⟨n, rfl, hn⟩
      · split
        · exact ⟨n, rfl, hn⟩
        · rename_i h1
          have hp1 : 0 ≤ (n - JuliaLean.Strings.ix 1).val := by
            have h := Bool.and_eq_true_iff.mp (guard _ h1)
            exact Int.le_of_lt (of_decide_eq_true h.2)
          split
          · exact ⟨_, rfl, hp1⟩
          · split
            · exact ⟨n, rfl, hn⟩
            · rename_i h2
              have hp2 : 0 ≤ (n - JuliaLean.Strings.ix 2).val := by
                have h := Bool.and_eq_true_iff.mp (guard _ h2)
                exact Int.le_of_lt (of_decide_eq_true h.2)
              split
              · exact ⟨_, rfl, hp2⟩
              · split
                · exact ⟨n, rfl, hn⟩
                · rename_i h3
                  have hp3 : 0 ≤ (n - JuliaLean.Strings.ix 3).val := by
                    have h := Bool.and_eq_true_iff.mp (guard _ h3)
                    exact Int.le_of_lt (of_decide_eq_true h.2)
                  split
                  · exact ⟨_, rfl, hp3⟩
                  · exact ⟨n, rfl, hn⟩

section
attribute [local irreducible] strings.search.stringLastindex

open strings.string in
theorem lastHint (rt : strings.search.StringRuntime) (s : strings.io.JString) :
    ∃ hint, (strings.search.stringBasic rt).lastindex s = .ok hint ∧ 0 ≤ hint.val := by
  let n := JuliaLean.Strings.ix s.bytes.length
  have hn : n.val = s.bytes.length := JuliaLean.Strings.ncu_val s
  let getByte := fun i : JInt64 => stringUnsafeLoad s (pointerAt stringUnsafeConvert Subtype.val s i)
  have hcode : ∀ i, stringCodeunitAt false s i = .ok (getByte i) := fun _ => rfl
  have hbridge : strings.search.stringLastindex s =
      thisindStr (fun _ : Unit => n) stringBetweenIndex stringBetweenByte
        (fun _ _ i => .ok (getByte i)) () n := by
    unfold strings.search.stringLastindex lastindexString thisindString thisindStr
    simp only [hcode]
    rfl
  obtain ⟨hint, hh, hp⟩ := hintValue getByte n (hn ▸ Int.natCast_nonneg _)
  refine ⟨hint, ?_, hp⟩
  have hlast : strings.search.stringLastindex s = .ok hint := hbridge.trans hh
  exact congrArg (@strings.search.liftS JInt64) hlast

end

theorem nativeStep (rt : strings.search.StringRuntime) (s : JString) :
    stringStep (E := strings.search.NativeError) (m := BufferShowM (StrIOError strings.search.NativeError))
      (strings.search.stringBasic rt) s =
    (fun i => pure (JuliaLean.Strings.iterate s i)) := by
  funext i
  have h := iterateNative s i
  rw [← h] <;> rfl

theorem nativeState (rt : strings.search.StringRuntime) (s : JString) :
    statefulOf (E := strings.search.NativeError) (m := BufferShowM (StrIOError strings.search.NativeError))
      (strings.search.stringBasic rt) s =
    pure ⟨s.bytes.length + 1, JuliaLean.Strings.iterate s (JuliaLean.Strings.ix 1)⟩ := by
  have h := iterateNative s (JuliaLean.Strings.ix 1)
  rw [← h] <;> rfl

theorem traceLength (step : JInt64 → Option (JChar × JInt64)) (a : Stateful) (cs : List JChar)
    (h : Trace step a cs) : cs.length ≤ a.fuel := by
  induction cs generalizing a with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    obtain ⟨i, fuel, rfl, ht⟩ := h
    have hn : cs.length ≤ fuel := ih _ ht
    simp only [List.length_cons]
    omega

theorem tracePeek {step : JInt64 → Option (JChar × JInt64)} {a : Stateful} {cs : List JChar}
    (h : Trace step a cs) : a.peek = cs.head? := by
  cases cs with
  | nil => change a.next = none at h; simp only [Stateful.peek, h, Option.map_none, List.head?_nil]
  | cons c cs => obtain ⟨i, fuel, rfl, _⟩ := h; rfl

theorem tracePop {m : Type → Type} [Monad m] [LawfulMonad m]
    {step : JInt64 → Option (JChar × JInt64)} {a : Stateful} {c : JChar} {cs : List JChar}
    (h : Trace step a (c :: cs)) : ∃ b, Trace step b cs ∧
      popfirst (m := m) (fun i => pure (step i)) a = pure (some (c, b)) := by
  obtain ⟨i, fuel, rfl, ht⟩ := h
  exact ⟨_, ht, by simp only [popfirst, pure_bind]⟩

theorem bytesNative (c : JChar) : charUtf8Bytes c = JuliaLean.Show.writeChar c := by
  have loop (fuel : Nat) (u : UInt32) : charUtf8BytesLoop fuel u = JuliaLean.Show.writeCharAux fuel u := by
    induction fuel generalizing u with
    | zero => rfl
    | succ f ih =>
      rw [charUtf8BytesLoop, JuliaLean.Show.writeCharAux]
      have hbyte : (u &&& 0xff).toUInt8 = u.toUInt8 := by
        apply UInt8.toNat_inj.mp
        simp only [UInt32.toNat_toUInt8, UInt32.toNat_and]
        change (u.toNat &&& (2 ^ 8 - 1)) % 256 = u.toNat % 256
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
      simp only [hbyte, beq_iff_eq, ih]
      split <;> rfl
  exact loop _ _

open strings.unicode JuliaLean.Proofs.base.strings.unicode.UnicodeConstructedValidityProofs in
theorem malformedNative (c : JChar) :
    char.ismalformedChar c = JuliaLean.Strings.ismalformed c :=
  ismalformed_bridge c

open strings.unicode JuliaLean.Proofs.base.strings.unicode.UnicodeConstructedValidityProofs in
theorem overlongNative (c : JChar) :
    char.isoverlong_Char c = JuliaLean.Strings.isoverlong c :=
  isoverlong_bridge c

open JuliaLean.Proofs.base.strings.unicode.UnicodeConstructedValidityProofs in
theorem codepointNative {c u : UInt32} (h : JuliaLean.Strings.codepoint c = .ok u) :
    char.codepointChar c = .ok u ∧ char.unsafe_codepoint_Char char.charBitOps c = u := by
  unfold JuliaLean.Strings.codepoint at h
  by_cases hb : c < 0x80000000
  · simp only [hb, if_true] at h
    have hu := Except.ok.inj h
    rw [← hu]
    simp only [char.codepointChar, char.codepoint_Char, char.uint32_Char,
      char.unsafe_codepoint_Char, hb, if_true]
    exact ⟨rfl, rfl⟩
  · simp only [hb, if_false] at h
    split at h
    · cases h
    rename_i hg
    have hv := leadingOnes_val c
    have hct := ctz32_le c
    have hband := band56 ⟨JuliaLean.Strings.ctz32 c, by omega⟩
    have hz := litVal (JuliaLean.Strings.land56 (JuliaLean.Strings.ctz32 c))
      (by have := land56_le (JuliaLean.Strings.ctz32 c); omega)
    have castNat (n : Nat) : (Int.ofNat n).toNat = n := rfl
    have sh : ∀ x k, char.ushr32 x k = JuliaLean.Strings.ushr32 x k := fun _ _ => rfl
    have unsafeResult : char.unsafe_codepoint_Char char.charBitOps c = u := by
      unfold char.unsafe_codepoint_Char
      simp only [hb, if_false, char.charBitOps, hv, trailing_lit, hband, hz,
        castNat, sh]
      exact Except.ok.inj h
    refine ⟨?_, unsafeResult⟩
    unfold char.codepointChar char.codepoint_Char char.uint32_Char
    simp only [hb, if_false, char.charBitOps, hv, trailing_lit, hband, hz,
      castNat, sh, Pure.pure, Except.pure]
    have hfirst : (Int.ofNat (JuliaLean.Strings.clo32 c) == 1) =
        decide (JuliaLean.Strings.clo32 c = 1) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      change ((JuliaLean.Strings.clo32 c : Int) = (1 : Int)) ↔ JuliaLean.Strings.clo32 c = 1
      omega
    have hg' : ¬ (decide (JuliaLean.Strings.clo32 c = 1) ||
        decide ((JInt.lit .i64 (8 * Int.ofNat (JuliaLean.Strings.clo32 c)) +
          JInt.lit .i64 (Int.ofNat (JuliaLean.Strings.land56 (JuliaLean.Strings.ctz32 c)))).val > 32) ||
        JuliaLean.Strings.ushr32 ((c &&& 0x00c0c0c0) ^^^ 0x00808080)
          (JuliaLean.Strings.land56 (JuliaLean.Strings.ctz32 c)) != 0) = true := hg
    rw [hfirst, if_neg hg']
    rw [Except.ok.inj h]

theorem charOfCpNative (n : Nat) (hn : n ≤ 0x10ffff) :
    char.char_UInt32 n.toUInt32 = .ok (charOfCp n) := by
  generalize hr : char.char_UInt32 n.toUInt32 = r
  cases r with
  | ok c =>
    have hold := JuliaLean.Proofs.base.strings.unicode.UnicodeConstructedValidityProofs.charUInt32_old _ _ hr
    simp only [charOfCp, hold]
  | error err =>
    exfalso
    unfold char.char_UInt32 at hr
    have hu : n.toUInt32 < (0x00200000 : UInt32) := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      change n < 2097152
      omega
    by_cases ha : n.toUInt32 < (0x80 : UInt32) <;> simp only [ha, hu, ite_true, ite_false] at hr
    all_goals cases hr

open JuliaLean.Show in
def nativeUData (P : strings.unicode.Utf8proc) : UData :=
  ⟨fun u => (P.category u).toNat, fun _ => false, fun _ => false⟩

open strings.unicode in
def printable (P : Utf8proc) (c : JChar) : Bool :=
  let u := char.unsafe_codepoint_Char char.charBitOps c
  !char.ismalformedChar c && decide (u.toNat ≤ 0x10ffff) &&
    (decide (1 ≤ P.category u) && decide (P.category u ≤ 23))

open strings.unicode in
theorem printableNative (P : Utf8proc) (c : JChar) :
    isprint charOps P c = .ok (printable P c) := by
  unfold isprint printable
  have hcat : category_code_AbstractChar charOps P c =
      .ok (if char.ismalformedChar c then 31 else
        if (char.unsafe_codepoint_Char char.charBitOps c).toNat ≤ 0x10ffff then
          P.category (char.unsafe_codepoint_Char char.charBitOps c) else 30) := by
    unfold category_code_AbstractChar category_code_Integer
    simp only [charOps, char.ismalformedChar, Bind.bind, Except.bind, Pure.pure, Except.pure]
    let u := char.unsafe_codepoint_Char char.charBitOps c
    have hu : (Int.ofNat u.toNat ≤ 1114111) ↔ u.toNat ≤ 1114111 :=
      Int.ofNat_le
    by_cases hm : char.ismalformed_Char char.charBitOps c = true
    · simp only [hm, if_true]
    · by_cases h : u.toNat ≤ 1114111
      · simp only [hm, h, hu.mpr h, Bool.false_eq_true, if_false, if_true, u]
      · simp only [hm, h, mt hu.mp h, Bool.false_eq_true, if_false, u]
  rw [hcat]
  by_cases hm : char.ismalformedChar c = true
  · simp only [hm, if_true, Bool.not_true, Bool.false_and, Bind.bind, Except.bind, Pure.pure]
    rfl
  · by_cases hr : (char.unsafe_codepoint_Char char.charBitOps c).toNat ≤ 0x10ffff
    · simp only [Bool.eq_false_iff.mpr hm, hr, if_false, if_true, Bool.not_false, decide_true,
        Bool.true_and, Bind.bind, Except.bind, Pure.pure]
      rfl
    · simp only [Bool.eq_false_iff.mpr hm, hr, if_false, Bool.not_false, decide_false,
        Bool.true_and, Bool.false_and, Bind.bind, Except.bind, Pure.pure]
      rfl

theorem printableNonAscii (P : strings.unicode.Utf8proc) {c u : UInt32}
    (hu : JuliaLean.Strings.codepoint c = .ok u) (hm : JuliaLean.Strings.ismalformed c = false)
    (hl : 128 ≤ u.toNat) (hh : u.toNat ≤ 0x10ffff) :
    printable P c = JuliaLean.Show.isprint (nativeUData P) c := by
  have lhs := (codepointNative hu).2
  have hhi : u ≤ (0x10ffff : UInt32) := UInt32.le_iff_toNat_le.mpr hh
  have hlo : ¬ u < (0x80 : UInt32) := fun h => by
    have := UInt32.lt_iff_toNat_lt.mp h
    change _ < 128 at this
    omega
  simp only [printable, malformedNative, hm, lhs, hh, decide_true, Bool.not_false, Bool.true_and,
    JuliaLean.Show.isprint, JuliaLean.Show.categoryCode, hu, Bool.false_eq_true, if_false, hhi, if_true,
    JuliaLean.Show.utf8procCategory, hlo, nativeUData]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem fullHexNative (n : Option JChar) : needFullHex n = JuliaLean.Show.needFullHex n := by
  cases n <;> rfl

open JuliaLean.Strings JuliaLean.Show in
def escapePiece (P : strings.unicode.Utf8proc) (c : JChar) (next : Option JChar) : List JChar :=
  if JuliaLean.Strings.isasciiChar c then
    (escCharP (printable P c) (octB next) (JuliaLean.Show.needFullHex next) c).map acB
  else escCharC (nativeUData P) c next

open JuliaLean.Strings JuliaLean.Show in
private theorem asciiPiece (P : strings.unicode.Utf8proc) (b : UInt8) (hb : b.toNat < 128)
    (next : Option JChar) : PieceOK (acB b) next (escapePiece P (acB b) next) := by
  have hasc : JuliaLean.Strings.isasciiChar (acB b) = true := by
    have ht := ascii_tab ⟨b.toNat, hb⟩
    rwa [show (⟨b.toNat, hb⟩ : Fin 128).val.toUInt8 = b from u8_of b] at ht
  have hk := kA_all ⟨b.toNat, hb⟩ (printable P (acB b)) (octB next)
    (JuliaLean.Show.needFullHex next)
  rw [show (⟨b.toNat, hb⟩ : Fin 128).val.toUInt8 = b from u8_of b] at hk
  simp only [escapePiece, hasc, if_true]
  obtain ⟨hA, hL, hK⟩ := kA_spec hk
  generalize escCharP (printable P (acB b)) (octB next)
    (JuliaLean.Show.needFullHex next) (acB b) = bs at hA hL hK ⊢
  have hwc : JuliaLean.Show.writeChar (acB b) = [b] := wc1 b
  refine ⟨?_, complete_ascii bs hA, by rw [flat_acB, hwc]; simpa using hL, fun T hT => ?_⟩
  · rcases hK with ⟨rfl, _⟩ | ⟨h2, _⟩ | rfl | ⟨rfl, _, _⟩
    · exact .inr rfl
    · rw [h2]; exact .inl (by rw [← acB5c]; rfl)
    · rw [hx_map]; exact .inl rfl
    · exact .inl (by rw [← acB5c]; rfl)
  · rcases hK with ⟨rfl, hne⟩ | ⟨h2, hs⟩ | rfl | ⟨rfl, rfl, hz⟩
    · refine ⟨1, by simp, fun f => ?_⟩
      exact uloop_raw (acB b) T f (fun e => hne (acB_inj (e.trans acB5c.symm)))
    · generalize bs.getD 1 0 = e at h2 hs
      subst h2
      simp only [simpleB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hs
      obtain ⟨⟨h1, h2⟩, h3⟩ := hs
      refine ⟨1, by simp, fun f => ?_⟩
      show unescLoop [] (f + 1) (acB 0x5c :: acB e :: T) = _
      rw [acB5c]
      exact U_simple (acB e) (acB b) T f h1 h2 h3
    · refine ⟨1, by rw [hx_map]; simp, fun f => ?_⟩
      rw [U_hx, hwc]
    · refine ⟨1, by simp, fun f => ?_⟩
      show unescLoop [] (f + 1) (acB 0x5c :: acB 0x30 :: T) = _
      rw [acB5c, show acB 0x30 = ac 0x30 by decide, hwc]
      exact U_oct0 T f (fun x hx => by
        rcases hT x hx with rfl | rfl
        · decide
        · exact hz)

open JuliaLean.Strings JuliaLean.Show in
theorem escapePieceOk (P : strings.unicode.Utf8proc) (c : JChar) (next : Option JChar)
    (hc : IsA c ∨ IsX c ∨ IsM c) : PieceOK c next (escapePiece P c next) := by
  rcases hc with ⟨b, hb, rfl⟩ | ⟨hbig, hwf⟩ | ⟨hcomp, n, hn1, hn2, hcn⟩
  · exact asciiPiece P b hb next
  · simpa only [escapePiece, nonascii c hbig, Bool.false_eq_true, if_false] using
      pieceX (nativeUData P) c hbig hwf next
  · have hb := (enc_bounds n hn1 (by omega)).1
    have hc : 2147483648 ≤ c.toNat := by omega
    simpa only [escapePiece, nonascii c hc, Bool.false_eq_true, if_false] using
      pieceM (nativeUData P) c hcomp n hn1 hn2 hcn next

def escapeChars (P : strings.unicode.Utf8proc) : List JChar → List JChar
  | [] => []
  | c :: cs => escapePiece P c cs.head? ++ escapeChars P cs

open JuliaLean.Show in
theorem escapeCharsOk (P : strings.unicode.Utf8proc) :
    ∀ cs : List JChar, (∀ c ∈ cs, IsA c ∨ IsX c ∨ IsM c) →
      (∀ x ∈ escapeChars P cs, Complete x) ∧
      ((escapeChars P cs).flatMap JuliaLean.Show.writeChar).length ≤
        4 * (cs.flatMap JuliaLean.Show.writeChar).length ∧
      LA cs.head? (escapeChars P cs) ∧
      ∀ f, (escapeChars P cs).length < f →
        unescLoop [] f (escapeChars P cs) = .ok (cs.flatMap JuliaLean.Show.writeChar)
  | [], _ => ⟨fun x hx => by simp [escapeChars] at hx, by simp [escapeChars],
      fun x hx => by simp [escapeChars] at hx, fun f _ => uloop_nil f⟩
  | c :: rest, hcs => by
    obtain ⟨ih1, ih2, ih3, ih4⟩ := escapeCharsOk P rest (fun x hx => hcs x (by simp [hx]))
    obtain ⟨hh, hc, hb, hu⟩ := escapePieceOk P c rest.head? (hcs c (by simp))
    obtain ⟨k, hk, hk'⟩ := hu (escapeChars P rest) ih3
    simp only [escapeChars]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      exact (List.mem_append.mp hx).elim (hc x) (ih1 x)
    · rw [List.flatMap_append, List.length_append, List.flatMap_cons, List.length_append]
      omega
    · intro x hx
      rcases hh with h | h
      · rw [head_app h] at hx; exact .inl (Option.some.inj hx).symm
      · rw [head_app h] at hx; exact .inr (by rw [List.head?_cons, Option.some.inj hx])
    · intro f hf
      rw [List.length_append] at hf
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + k := ⟨f - k, by omega⟩
      rw [hk' f', ih4 f' (by omega)]
      rfl

theorem hexValueNative (c : JChar) : hexValue c = JuliaLean.Show.hexVal c := by
  unfold hexValue JuliaLean.Show.hexVal
  have small : ∀ (u : UInt32), c ≤ u → u.toNat < 2147483648 →
      cpOf c = c >>> 24 := by
    intro u hcu hu
    have hc : c < (0x80000000 : UInt32) :=
      UInt32.lt_iff_toNat_lt.mpr (by
        have := UInt32.le_iff_toNat_le.mp hcu
        change c.toNat < 2147483648
        omega)
    simp only [cpOf, JuliaLean.Strings.codepoint, hc, if_true]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  change (if asciiLit 0x30 ≤ c ∧ c ≤ asciiLit 0x39 then _ else
      if asciiLit 0x61 ≤ c ∧ c ≤ asciiLit 0x66 then _ else
      if asciiLit 0x41 ≤ c ∧ c ≤ asciiLit 0x46 then _ else _) =
    (if asciiLit 0x30 ≤ c ∧ c ≤ asciiLit 0x39 then _ else
      if asciiLit 0x61 ≤ c ∧ c ≤ asciiLit 0x66 then _ else
      if asciiLit 0x41 ≤ c ∧ c ≤ asciiLit 0x46 then _ else _)
  split
  · rename_i h; rw [small _ h.2 (by decide)]
  · split
    · rename_i h; rw [small _ h.2 (by decide)]
    · split
      · rename_i h; rw [small _ h.2 (by decide)]
      · rfl

/-- The pure lookahead retains the unconsumed suffix. -/
def scan (value : JChar → Option Nat) (radix : Nat) :
    Nat → Nat → List JChar → Nat × Nat × List JChar
  | 0, n, cs => (0, n, cs)
  | _ + 1, n, [] => (0, n, [])
  | room + 1, n, c :: cs =>
    match value c with
    | none => (0, n, c :: cs)
    | some d => let (k, n, cs) := scan value radix room (n * radix + d) cs; (k + 1, n, cs)

theorem scanNative {m : Type → Type} [Monad m] [LawfulMonad m]
    (step : JInt64 → Option (JChar × JInt64)) (value : JChar → Option Nat) (radix : Nat)
    (room n : Nat) (a : Stateful) (cs : List JChar) (h : Trace step a cs) :
    ∃ b, Trace step b (scan value radix room n cs).2.2 ∧
      takeDigits (m := m) (fun i => pure (step i)) value radix room n a =
        pure ((scan value radix room n cs).1, (scan value radix room n cs).2.1, b) := by
  induction room generalizing n a cs with
  | zero => exact ⟨a, h, rfl⟩
  | succ room ih =>
    cases cs with
    | nil =>
      have hp := tracePeek h
      exact ⟨a, h, by simp only [takeDigits, scan, hp, List.head?_nil, Option.bind_none]⟩
    | cons c cs =>
      have hp := tracePeek h
      simp only [List.head?_cons] at hp
      cases hv : value c with
      | none =>
        refine ⟨a, ?_, ?_⟩
        · simpa only [scan, hv] using h
        · simp only [takeDigits, hp, Option.bind_some, hv, scan]
      | some d =>
        obtain ⟨after, ha, hpop⟩ := tracePop (m := m) h
        obtain ⟨b, ht, hr⟩ := ih (n * radix + d) after cs ha
        refine ⟨b, ?_, ?_⟩
        · simpa only [scan, hv] using ht
        · simp only [takeDigits, hp, Option.bind_some, hv, hpop, pure_bind, hr, scan]

private theorem scanHex (m room k n : Nat) (cs : List JChar) (h : k + room = m) :
    let (r, v, rest) := scan hexValue 16 room n cs
    JuliaLean.Show.unescHex m (room + 1) k n cs = (k + r + 1, v, rest) := by
  induction room generalizing k n cs with
  | zero =>
    simp only [scan, JuliaLean.Show.unescHex, if_neg (by omega : ¬k + 1 ≤ m), Nat.add_zero]
  | succ room ih =>
    cases cs with
    | nil =>
      simp only [scan, JuliaLean.Show.unescHex, if_pos (by omega : k + 1 ≤ m), Nat.add_zero]
    | cons c cs =>
      rw [scan, JuliaLean.Show.unescHex, if_pos (by omega : k + 1 ≤ m), ← hexValueNative]
      cases hv : hexValue c with
      | none => simp only [Nat.add_zero]
      | some d =>
        have hr := ih (k + 1) (n * 16 + d) cs (by omega)
        rcases hs : scan hexValue 16 room (n * 16 + d) cs with ⟨r, v, rest⟩
        rw [hs] at hr
        simp only [hr, hs]
        have he : k + 1 + r + 1 = k + (r + 1) + 1 := by omega
        rw [he]

theorem scanHexStart (room n : Nat) (cs : List JChar) :
    let (r, v, rest) := scan hexValue 16 room n cs
    JuliaLean.Show.unescHex room (room + 1) 0 n cs = (r + 1, v, rest) := by
  simpa only [Nat.zero_add] using scanHex room room 0 n cs (by omega)

theorem octalValueNative (c : JChar) : octalValue c =
    if decide (ac 0x30 ≤ c) && decide (c ≤ ac 0x37) then
      some ((cpOf c).toNat - 0x30) else none := by
  simp only [octalValue, Bool.and_eq_true, decide_eq_true_eq]
  change (if asciiLit 0x30 ≤ c ∧ c ≤ asciiLit 0x37 then _ else _) =
    (if asciiLit 0x30 ≤ c ∧ c ≤ asciiLit 0x37 then _ else _)
  split
  · rename_i h
    have hh : c < (0x80000000 : UInt32) := UInt32.lt_iff_toNat_lt.mpr (by
      have := UInt32.le_iff_toNat_le.mp h.2
      change c.toNat ≤ 0x37000000 at this
      change c.toNat < 2147483648
      omega)
    simp only [cpOf, JuliaLean.Strings.codepoint, hh, if_true]
  · rfl

private theorem scanOct (room k n : Nat) (cs : List JChar) (h : k + room = 3) :
    let (_, v, rest) := scan octalValue 8 room n cs
    JuliaLean.Show.unescOct (room + 1) k n cs = (v, rest) := by
  induction room generalizing k n cs with
  | zero => simp only [scan, JuliaLean.Show.unescOct, if_neg (by omega : ¬k + 1 ≤ 3)]
  | succ room ih =>
    cases cs with
    | nil => simp only [scan, JuliaLean.Show.unescOct, if_pos (by omega : k + 1 ≤ 3)]
    | cons c cs =>
      rw [scan, JuliaLean.Show.unescOct, if_pos (by omega : k + 1 ≤ 3), octalValueNative c]
      by_cases ho : (decide (ac 0x30 ≤ c) && decide (c ≤ ac 0x37)) = true
      · simp only [ho, if_true]
        have ha : n * 8 + (cpOf c).toNat - 0x30 =
            n * 8 + ((cpOf c).toNat - 0x30) := by
          have hob := (Bool.and_eq_true_iff.mp ho).1
          have hout : asciiLit 0x30 ≤ c := of_decide_eq_true hob
          have hup : c ≤ asciiLit 0x37 := of_decide_eq_true (Bool.and_eq_true_iff.mp ho).2
          have hh : c < (0x80000000 : UInt32) := UInt32.lt_iff_toNat_lt.mpr (by
            have := UInt32.le_iff_toNat_le.mp hup
            change c.toNat ≤ 0x37000000 at this
            change c.toNat < 2147483648
            omega)
          simp only [cpOf, JuliaLean.Strings.codepoint, hh, if_true]
          have hl := UInt32.le_iff_toNat_le.mp hout
          change 805306368 ≤ c.toNat at hl
          rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
          change n * 8 + c.toNat / 16777216 - 48 = n * 8 + (c.toNat / 16777216 - 48)
          omega
        have hres := ih (k + 1) (n * 8 + ((cpOf c).toNat - 0x30)) cs (by omega)
        rcases hs : scan octalValue 8 room (n * 8 + ((cpOf c).toNat - 0x30)) cs with ⟨r, v, rest⟩
        rw [hs] at hres
        simp only [ha, hs, hres]
      · simp only [ho, Bool.false_eq_true, if_false]

theorem scanOctStart (n : Nat) (cs : List JChar) :
    let (_, v, rest) := scan octalValue 8 2 n cs
    JuliaLean.Show.unescOct 3 1 n cs = (v, rest) :=
  scanOct 2 1 n cs (by decide)

end JuliaLean.Proofs.base.strings.io.EscapeRoundtrip
