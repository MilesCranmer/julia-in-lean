import JuliaLean.Proofs.base.strings.io.EscapeRoundtripHelpers

namespace JuliaLean.Proofs.base.strings.io.EscapeRoundtrip

open JuliaLean JuliaLean.base JuliaLean.base.show JuliaLean.base.strings.io
open JuliaLean.Show (unescLoop unescSimple)
open JuliaLean.Show (ac cpOf charOfCp)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Output semantics for the stream primitives used by the decoder. -/
structure Output {E V : Type} (cio : CharIO (BufferShowM (StrIOError E)) Unit V)
    (io : JIO Unit V) where
  emits : BufferShowM (StrIOError E) Unit → List UInt8 → Prop
  empty : emits (pure ()) []
  seq : ∀ {f g xs ys}, emits f xs → emits g ys → emits (f >>= fun _ => g) (xs ++ ys)
  char : ∀ c, emits (printChar cio io c) (JuliaLean.Show.writeChar c)
  byte : ∀ b, emits (writeByteIO cio io b >>= fun _ => pure ()) [b]

private theorem standardNative {E : Type} (c x : JChar)
    (h : unescSimple c = some x) :
    (standardEscape c : BufferShowM (StrIOError E) JChar) = pure x := by
  unfold unescSimple at h
  split at h <;> try (subst c; cases h; rfl)
  split at h <;> try (subst c; cases h; rfl)
  split at h <;> try (subst c; cases h; rfl)
  split at h <;> try (subst c; cases h; rfl)
  split at h <;> try (subst c; cases h; rfl)
  split at h <;> try (subst c; cases h; rfl)
  split at h <;> try (subst c; cases h; rfl)
  split at h <;> try (subst c; cases h; rfl)
  split at h
  · rename_i he
    simp only [Bool.or_eq_true, decide_eq_true_eq] at he
    rcases he with rfl | rfl <;> cases h <;> rfl
  · cases h

private theorem seqByte {E V : Type}
    {cio : CharIO (BufferShowM (StrIOError E)) Unit V} {io : JIO Unit V}
    (out : Output cio io) {b : UInt8} {g : BufferShowM (StrIOError E) Unit} {bs : List UInt8}
    (hg : out.emits g bs) : out.emits (writeByteIO cio io b >>= fun _ => g) (b :: bs) := by
  have h := out.seq (out.byte b) hg
  simpa only [bind_assoc, pure_bind, List.singleton_append] using h

private theorem decodeAppend {E V : Type}
    {cio : CharIO (BufferShowM (StrIOError E)) Unit V} {io : JIO Unit V}
    (out : Output cio io) (pre : List UInt8) (rest : JuliaLean.Strings.SJl (List UInt8))
    (bs : List UInt8) (h : (fun r => pre ++ r) <$> rest = .ok bs) :
    ∃ tail, rest = .ok tail ∧ bs = pre ++ tail := by
  cases rest with
  | error e => cases h
  | ok tail =>
    change Except.ok (pre ++ tail) = Except.ok bs at h
    exact ⟨tail, rfl, (Except.ok.inj h).symm⟩

theorem decodeLoopNative {E V : Type} {cio : CharIO (BufferShowM (StrIOError E)) Unit V}
    {io : JIO Unit V} (out : Output cio io) (step : JInt64 → Option (JChar × JInt64))
    (passes : Nat) (a : Stateful) (cs : List JChar) (bs : List UInt8)
    (ht : Trace step a cs) (hr : unescLoop [] passes cs = .ok bs) :
    out.emits (unescapeLoop (E := E) (fun i => pure (step i)) cio io [] passes a) bs := by
  induction passes generalizing a cs bs with
  | zero => cases hr; exact out.empty
  | succ passes ih =>
    cases cs with
    | nil =>
      cases hr
      cases a with
      | mk fuel next =>
        change next = none at ht
        subst next
        simpa only [unescapeLoop, popfirst, pure_bind] using out.empty
    | cons c cs =>
      obtain ⟨mid, hmid, hpop⟩ := tracePop (m := BufferShowM (StrIOError E)) ht
      have hpeek := tracePeek hmid
      have first : (cs.head?.isSome && c == asciiLit 0x5c) =
          (!cs.isEmpty && decide (c = ac 0x5c)) := by
        cases cs with
        | nil => rfl
        | cons x xs =>
          simp only [List.head?_cons, Option.isSome, List.isEmpty_cons, Bool.not_false, Bool.true_and]
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq, decide_eq_true_eq] <;> rfl
      simp only [unescapeLoop, hpop, pure_bind, hpeek, first]
      rw [unescLoop.eq_def] at hr
      by_cases hslash : (!cs.isEmpty && decide (c = ac 0x5c)) = true
      · simp only [hslash, if_true] at hr ⊢
        cases cs with
        | nil => cases hslash
        | cons kind rest =>
          obtain ⟨next, hnext, hpop'⟩ := tracePop (m := BufferShowM (StrIOError E)) hmid
          simp only [hpop', pure_bind, List.contains_nil, Bool.false_eq_true, if_false]
          simp only [List.mem_nil_iff, if_false] at hr
          have charEq (x : UInt32) : (kind == x) = decide (kind = x) := by
            apply Bool.eq_iff_iff.mpr
            simp only [beq_iff_eq, decide_eq_true_eq]
          have hexKind : (kind == asciiLit 0x78 || kind == asciiLit 0x75 || kind == asciiLit 0x55) =
              (kind = ac 0x78 || kind = ac 0x75 || kind = ac 0x55) := by
            rw [charEq, charEq, charEq] <;> rfl
          have xkind : (kind == asciiLit 0x78) = decide (kind = ac 0x78) := charEq _
          have ukind : (kind == asciiLit 0x75) = decide (kind = ac 0x75) := charEq _
          rw [hexKind, xkind, ukind]
          by_cases hhex : (kind = ac 0x78 || kind = ac 0x75 || kind = ac 0x55) = true
          · simp only [hhex, if_true] at hr ⊢
            let width := if kind = ac 0x78 then 2 else if kind = ac 0x75 then 4 else 8
            have hwidth : (if decide (kind = ac 0x78) then 2 else
                if decide (kind = ac 0x75) then 4 else 8) = width := by
              simp only [width, decide_eq_true_eq]
            rw [hwidth]
            obtain ⟨after, hafter, hdigits⟩ := scanNative (m := BufferShowM (StrIOError E))
              step hexValue 16 width 0 next rest hnext
            have hpure := scanHexStart width 0 rest
            rcases hscan : scan hexValue 16 width 0 rest with ⟨k, v, tail⟩
            rw [hscan] at hpure hdigits hafter
            change JuliaLean.Show.unescHex width (width + 1) 0 0 rest = (k + 1, v, tail) at hpure
            rw [hpure] at hr
            have hk : (k + 1 = 1 || decide (v > 0x10ffff)) =
                (k == 0 || decide (v > 0x10ffff)) := by
              apply Bool.eq_iff_iff.mpr
              simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
              omega
            simp only [hk] at hr
            change (if (k == 0 || decide (v > 0x10ffff)) then _ else _) = _ at hr
            by_cases hbad : (k == 0 || decide (v > 0x10ffff)) = true
            · rw [if_pos hbad] at hr; cases hr
            have hlimit : v ≤ 0x10ffff := by
              have hf := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hbad)
              exact Nat.le_of_not_gt (of_decide_eq_false hf.2)
            rw [if_neg hbad] at hr
            rw [hdigits]
            simp only [pure_bind, hbad, Bool.false_eq_true, if_false]
            change (if width = 2 then _ else _) = _ at hr
            by_cases hw : width = 2
            · simp only [hw, beq_self_eq_true, if_true] at hr ⊢
              obtain ⟨bytes, hbytes, rfl⟩ := decodeAppend out [v.toUInt8] _ bs hr
              simpa only [List.singleton_append] using seqByte out (ih after tail bytes hafter hbytes)
            · simp only [hw, beq_iff_eq, if_false, charOfCpNative v hlimit, ofChar, ofUnicode,
                strings.unicode.liftChar, pure_bind] at hr ⊢
              obtain ⟨bytes, hbytes, rfl⟩ := decodeAppend out (JuliaLean.Show.writeChar (charOfCp v)) _ bs hr
              exact out.seq (out.char (charOfCp v)) (ih after tail bytes hafter hbytes)
          · simp only [hhex, Bool.false_eq_true, if_false] at hr ⊢
            have ho := octalValueNative kind
            by_cases hoct : (decide (ac 0x30 ≤ kind) && decide (kind ≤ ac 0x37)) = true
            · simp only [hoct, if_true] at ho hr
              let digit := (cpOf kind).toNat - 0x30
              obtain ⟨after, hafter, hdigits⟩ := scanNative (m := BufferShowM (StrIOError E))
                step octalValue 8 2 digit next rest hnext
              have hpure := scanOctStart digit rest
              rcases hscan : scan octalValue 8 2 digit rest with ⟨k, v, tail⟩
              rw [hscan] at hpure hdigits hafter
              change JuliaLean.Show.unescOct 3 1 digit rest = (v, tail) at hpure
              rw [hpure] at hr
              by_cases hbad : v > 255
              · rw [if_pos hbad] at hr; cases hr
              rw [if_neg hbad] at hr
              obtain ⟨bytes, hbytes, rfl⟩ := decodeAppend out [v.toUInt8] _ bs hr
              change takeDigits (m := BufferShowM (StrIOError E)) (fun i => pure (step i))
                octalValue 8 2 ((cpOf kind).toNat - 48) next = pure (k, v, after) at hdigits
              rw [ho]
              dsimp only
              rw [hdigits]
              simp only [pure_bind, hbad, if_false, bind_assoc]
              exact seqByte out (ih after tail bytes hafter hbytes)
            · simp only [hoct, Bool.false_eq_true, if_false] at ho hr
              rw [ho]
              cases hs : unescSimple kind with
              | none => rw [hs] at hr; cases hr
              | some value =>
                rw [hs] at hr
                obtain ⟨bytes, hbytes, rfl⟩ := decodeAppend out (JuliaLean.Show.writeChar value) _ bs hr
                simp only [standardNative kind value hs, pure_bind]
                exact out.seq (out.char value) (ih next rest bytes hnext hbytes)
      · simp only [hslash, Bool.false_eq_true, if_false] at hr ⊢
        obtain ⟨bytes, hbytes, rfl⟩ := decodeAppend out (JuliaLean.Show.writeChar c) _ bs hr
        exact out.seq (out.char c) (ih mid cs bytes hmid hbytes)

end JuliaLean.Proofs.base.strings.io.EscapeRoundtrip
