import JuliaLean.Proofs.base.rational.MixedArithmetic

namespace JuliaLean.Proofs.base.rational.Layer6
open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
open JuliaLean.Proofs.base.int

set_option maxRecDepth 4096

private theorem rdEstateBindOk {ε σ α β : Type} {m : EStateM ε σ α} (f : α → EStateM ε σ β)
    {s s' : σ} {a : α} (h : m.run s = .ok a s') :
    (Bind.bind m f).run s = (f a).run s' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind] at h ⊢
  rw [h]

private theorem rdPureBind {ε σ α β : Type} (a : α) (f : α → EStateM ε σ β) (s : σ) :
    (Bind.bind (Pure.pure a) f).run s = (f a).run s := rfl

private theorem rdLiftOkBind {α β : Type} (a : α) (f : α → JuliaLean.base.iobuffer.M β)
    (s : JuliaLean.base.iobuffer.BufferState) :
    (Bind.bind (JuliaLean.base.iobuffer.lift (.ok a)) f).run s = (f a).run s := rfl

private theorem rdLiftNativeOkBind {α β : Type} (a : α) (f : α → JuliaLean.base.iobuffer.M β)
    (s : JuliaLean.base.iobuffer.BufferState) :
    (Bind.bind (JuliaLean.base.iobuffer.liftNative (.ok a)) f).run s = (f a).run s := rfl

private theorem rdBindAssoc {ε σ α β γ : Type} (m : EStateM ε σ α)
    (f : α → EStateM ε σ β) (g : β → EStateM ε σ γ) (s : σ) :
    (Bind.bind (Bind.bind m f) g).run s = (Bind.bind m (fun a => Bind.bind (f a) g)).run s := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases m s <;> rfl

private theorem rdBind2NotDone {ε σ α₁ α₂ β : Type}
    (m1 : EStateM ε σ α₁) (m2 : α₁ → EStateM ε σ α₂) (g : α₁ → α₂ → β)
    (st : σ) (w1 : β) (st1 : σ) :
    (Bind.bind m1 (fun a1 => Bind.bind (m2 a1) (fun a2 => Pure.pure (ForInStep.yield (g a1 a2))))).run st ≠
      .ok (ForInStep.done w1) st1 := by
  simp only [EStateM.run, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]
  cases m1 st with
  | error e s1 => intro h; cases h
  | ok a1 s1 =>
    dsimp only
    cases m2 a1 s1 with
    | error e s2 => intro h; cases h
    | ok a2 s2 => intro h; cases h

private theorem rdForInAppend {ε σ α β : Type}
    (xs ys : List α) (w : β) (f : α → β → EStateM ε σ (ForInStep β))
    (hyield : ∀ k w st w1 st1, (f k w).run st ≠ .ok (ForInStep.done w1) st1) :
    forIn (m := EStateM ε σ) (xs ++ ys) w f =
      Bind.bind (forIn (m := EStateM ε σ) xs w f)
        (fun w' => forIn (m := EStateM ε σ) ys w' f) := by
  induction xs generalizing w with
  | nil => rfl
  | cons k xs ih =>
    funext st
    simp only [List.cons_append, List.forIn_cons, Bind.bind, EStateM.bind]
    cases h : f k w st with
    | error e st1 => rfl
    | ok step st1 =>
      cases step with
      | done w1 => exact False.elim (hyield k w st w1 st1 h)
      | yield w1 => exact congrFun (ih w1) st1

private theorem rdGetRun (s : JuliaLean.base.iobuffer.BufferState) :
    (JuliaLean.base.iobuffer.bufferAccess.get ()).run s =
      .ok (JuliaLean.base.iobuffer.bufferFields s) s := rfl

private theorem rdSetRun (s : JuliaLean.base.iobuffer.BufferState)
    (f : JuliaLean.base.iobuffer.Fields (List UInt8)) :
    (JuliaLean.base.iobuffer.bufferAccess.set () f).run s =
      .ok () (JuliaLean.base.iobuffer.updateBufferFields s f) := rfl

private theorem rdLorDisjoint (x y k : Nat)
    (hx : x % 2 ^ k = 0) (hy : y < 2 ^ k) : Nat.lor x y = x + y := by
  have ex : x = 2 ^ k * (x / 2 ^ k) := by
    have h := Nat.div_add_mod x (2 ^ k)
    rw [hx, Nat.add_zero] at h
    exact h.symm
  apply Nat.eq_of_testBit_eq
  intro idx
  change (Nat.bitwise (· || ·) x y).testBit idx = (x + y).testBit idx
  rw [Nat.testBit_bitwise (by rfl)]
  have hb : 0 < 2 ^ k := Nat.two_pow_pos k
  have hxb := Nat.testBit_two_pow_mul_add (x / 2 ^ k) (b := 0) hb idx
  simp only [Nat.add_zero, Nat.zero_testBit] at hxb
  have hyb := Nat.testBit_two_pow_mul_add 0 hy idx
  simp only [Nat.mul_zero, Nat.zero_add, Nat.zero_testBit] at hyb
  have hsum := Nat.testBit_two_pow_mul_add (x / 2 ^ k) hy idx
  rw [← ex] at hsum hxb
  rw [hxb, hsum]
  by_cases hlt : idx < k
  · simp [hlt]
  · have hey : y.testBit idx = false := by simpa [hlt] using hyb
    simp [hlt, hey]

private theorem rdLorComm (a b : Nat) : Nat.lor a b = Nat.lor b a := by
  apply Nat.eq_of_testBit_eq
  intro idx
  change (Nat.bitwise (· || ·) a b).testBit idx = (Nat.bitwise (· || ·) b a).testBit idx
  rw [Nat.testBit_bitwise (by rfl), Nat.testBit_bitwise (by rfl)]
  cases a.testBit idx <;> cases b.testBit idx <;> rfl

private theorem rdAddVal {t : IntTy} (a b : JInt t) :
    (JuliaLean.base.int.add a b).val = wrapInt t (a.val + b.val) :=
  JuliaLean.Proofs.base.int.add_int_val a b
private theorem rdSubVal {t : IntTy} (a b : JInt t) :
    (JuliaLean.base.int.sub a b).val = wrapInt t (a.val - b.val) :=
  JuliaLean.Proofs.base.int.sub_int_val a b
private theorem rdMulVal {t : IntTy} (a b : JInt t) :
    (JuliaLean.base.int.mul a b).val = wrapInt t (a.val * b.val) :=
  JuliaLean.Proofs.base.int.mul_int_val a b

/-- Unsigned word facts, for `t` with `t.bits = 8 * c`. -/
private theorem rdWrapVal {t : IntTy} (hu : t.signed = false) {n : Nat} (hn : n < 2 ^ t.bits) :
    (JInt.wrap t (n : Int)).val = (n : Int) := by
  change wrapInt t (n : Int) = (n : Int)
  have h1 : ((2 ^ t.bits : Nat) : Int) = (2 : Int) ^ t.bits := by simp
  exact wrapInt_of_inRange t (n : Int)
    ⟨by simp [IntTy.min, hu], by simp only [IntTy.max, hu, Bool.false_eq_true, if_false]; omega⟩

private theorem rdLitI64 {k : Nat} (hk : k ≤ 256) :
    (JuliaLean.base.int.lit .i64 k).val = (k : Int) := by
  change wrapInt .i64 (k : Int) = (k : Int)
  exact wrapInt_of_inRange .i64 _ ⟨by simp [IntTy.min, IntTy.signed, IntTy.bits],
    by simp [IntTy.max, IntTy.signed, IntTy.bits]; omega⟩

private theorem rdLitU8 {b : Nat} (hb : b < 256) :
    (JuliaLean.base.int.lit .u8 b).val = (b : Int) := by
  change wrapInt .u8 (b : Int) = (b : Int)
  exact wrapInt_of_inRange .u8 _ ⟨by simp [IntTy.min, IntTy.signed],
    by simp [IntTy.max, IntTy.signed, IntTy.bits]; omega⟩

private theorem rdConvertByte {t : IntTy} (hu : t.signed = false) (h8 : 8 ≤ t.bits)
    {b : Nat} (hb : b < 256) :
    JuliaLean.base.int.convert t (JuliaLean.base.int.lit .u8 b) = .ok (JInt.wrap t (b : Int)) := by
  unfold JuliaLean.base.int.convert
  have h256 : 256 ≤ 2 ^ t.bits := by
    calc 256 = 2 ^ 8 := by decide
      _ ≤ 2 ^ t.bits := Nat.pow_le_pow_right (by decide) h8
  have hcast : ((2 ^ t.bits : Nat) : Int) = (2 : Int) ^ t.bits := by simp
  have hfit : t.min ≤ (b : Int) ∧ (b : Int) ≤ t.max :=
    ⟨by simp [IntTy.min, hu], by simp only [IntTy.max, hu, Bool.false_eq_true, if_false]; omega⟩
  rw [rdLitU8 hb, JuliaLean.Proofs.base.rational.CoreLemmas.convert_of_fits hfit]
  congr 1
  apply Subtype.ext
  exact (rdWrapVal hu (by omega)).symm

private theorem rdAddPtr (ptr : JuliaLean.base.iobuffer.I) {k : Nat}
    (hk : k < 16) (hwrap : ptr.val + k ≤ IntTy.i64.max) :
    (JuliaLean.base.int.add ptr (JuliaLean.base.int.lit .i64 k)).val = ptr.val + (k : Int) := by
  have hptr_prop := ptr.property
  have hk_val := rdLitI64 (by omega : k ≤ 256)
  rw [rdAddVal, hk_val]
  exact wrapInt_of_inRange .i64 _ ⟨by simp [IntTy.min, IntTy.signed, IntTy.bits] at hptr_prop ⊢; omega,
    by simp [IntTy.max, IntTy.signed, IntTy.bits] at hwrap ⊢; omega⟩

private theorem rdMul8 {k : Nat} (hk : k < 16) :
    (JuliaLean.base.int.mul (JuliaLean.base.int.lit .i64 8) (JuliaLean.base.int.lit .i64 k)).val =
      (8 * k : Nat) := by
  have hk_val := rdLitI64 (by omega : k ≤ 256)
  rw [rdMulVal, hk_val, show (JuliaLean.base.int.lit .i64 8).val = 8 from rfl]
  exact wrapInt_of_inRange .i64 _ ⟨by simp [IntTy.min, IntTy.signed, IntTy.bits]; omega,
    by simp [IntTy.max, IntTy.signed, IntTy.bits]; omega⟩

private theorem rdPatternBor {t : IntTy} (x y : JInt t) :
    pattern (JuliaLean.base.int.bor x y) = Nat.lor (pattern x) (pattern y) := by
  simp only [JuliaLean.base.int.bor, JuliaLean.base.int.or_int, JuliaLean.C.jlOrInt,
    pattern_toJInt, BitVec.toNat_or, ← pattern_fromJInt]
  rfl

private theorem rdBorEq {t : IntTy} (hu : t.signed = false) (x y : JInt t) :
    JuliaLean.base.int.bor x y = JInt.wrap t (Nat.lor (pattern x) (pattern y) : Int) := by
  apply Subtype.ext
  have hlt : Nat.lor (pattern x) (pattern y) < 2 ^ t.bits := by
    rw [← rdPatternBor]
    exact pattern_lt (JuliaLean.base.int.bor x y)
  rw [← val_of_unsigned_pattern hu (JuliaLean.base.int.bor x y), rdPatternBor, rdWrapVal hu hlt]

private abbrev loadBodyT (t : IntTy) (s : JuliaLean.base.iobuffer.BufferState)
    (k : Nat) (word : JInt t) :
    JuliaLean.base.iobuffer.M (ForInStep (JInt t)) := do
  let index := JuliaLean.base.int.lit .i64 k
  let b ← (do
    let b ← JuliaLean.base.iobuffer.lift
      (JuliaLean.base.iobuffer.getChecked s.data (JuliaLean.base.int.add s.ptr index))
    pure (JuliaLean.base.int.lit .u8 b.toNat))
  let converted ← JuliaLean.base.iobuffer.liftNative (JuliaLean.base.int.convert t b)
  pure (ForInStep.yield (JuliaLean.base.int.bor word
    (JuliaLean.base.int.shl_Int converted (JuliaLean.base.int.mul (JuliaLean.base.int.lit .i64 8) index))))

private theorem loadBodyT_ok (t : IntTy) (s : JuliaLean.base.iobuffer.BufferState)
    (k : Nat) (w : JInt t) (b8 : UInt8) (u_b : JInt t)
    (hget : JuliaLean.base.iobuffer.getChecked s.data
      (JuliaLean.base.int.add s.ptr (JuliaLean.base.int.lit .i64 k)) = .ok b8)
    (hconv : JuliaLean.base.int.convert t (JuliaLean.base.int.lit .u8 b8.toNat) = .ok u_b) :
    (loadBodyT t s k w).run s = EStateM.Result.ok
      (ForInStep.yield (JuliaLean.base.int.bor w
        (JuliaLean.base.int.shl_Int u_b
          (JuliaLean.base.int.mul (JuliaLean.base.int.lit .i64 8) (JuliaLean.base.int.lit .i64 k))))) s := by
  unfold loadBodyT
  simp only [hget, rdBindAssoc, rdLiftOkBind, rdPureBind, hconv, rdLiftNativeOkBind]
  rfl

private theorem loadT_forIn_eq (t : IntTy) (hu : t.signed = false) (c : Nat)
    (hc : t.bits = 8 * c) (hc16 : c ≤ 16) (h8 : 8 ≤ t.bits)
    (s : JuliaLean.base.iobuffer.BufferState)
    (hptr : 1 ≤ s.ptr.val) (hlen : s.ptr.val + c - 1 ≤ s.data.length)
    (hwrap : s.ptr.val + c ≤ IntTy.i64.max) :
    ∀ (k : Nat), k ≤ c →
      let sumNat := (List.range k).foldl
        (fun n j => n + (s.data.getD ((s.ptr.val - 1).toNat + j) 0).toNat * 256 ^ j) 0
      sumNat < 256 ^ k ∧
      (forIn (m := JuliaLean.base.iobuffer.M) (List.range k)
        (JInt.wrap t 0) (loadBodyT t s)).run s =
      EStateM.Result.ok (JInt.wrap t (sumNat : Int)) s := by
  intro k hk
  induction k with
  | zero => exact ⟨by dsimp; decide, rfl⟩
  | succ k ih =>
    have hptr_k_val := rdAddPtr s.ptr (k := k) (by omega) (by omega)
    have hidx : ((JuliaLean.base.int.add s.ptr (JuliaLean.base.int.lit .i64 k)).val - 1).toNat =
        (s.ptr.val - 1).toNat + k := by
      rw [hptr_k_val]; omega
    let b8 := s.data.getD ((s.ptr.val - 1).toNat + k) 0
    have hget : JuliaLean.base.iobuffer.getChecked s.data
        (JuliaLean.base.int.add s.ptr (JuliaLean.base.int.lit .i64 k)) = .ok b8 := by
      unfold JuliaLean.base.iobuffer.getChecked
      rw [if_pos ⟨by rw [hptr_k_val]; omega, by rw [hptr_k_val]; omega⟩, hidx]
    obtain ⟨ih_lt, ih_eq⟩ := ih (by omega)
    generalize hprev : (List.range k).foldl
      (fun n j => n + (s.data.getD ((s.ptr.val - 1).toNat + j) 0).toNat * 256 ^ j) 0 = prevNat at ih_lt ih_eq
    generalize hb : b8.toNat = bNat
    have hb_lt : bNat < 256 := by rw [← hb]; exact b8.toFin.isLt
    have hpow_eq : 2 ^ (8 * k) = 256 ^ k := by
      rw [Nat.pow_mul, show 2 ^ 8 = 256 by decide]
    have hpow_le : 256 ^ (k + 1) ≤ 2 ^ t.bits := by
      rw [hc, Nat.pow_mul, show 2 ^ 8 = 256 by decide]
      exact Nat.pow_le_pow_right (by decide) hk
    have hprev_lt : prevNat < 2 ^ t.bits := by
      have : 256 ^ k < 256 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    have hsum_lt : prevNat + bNat * 256 ^ k < 256 ^ (k + 1) := by
      rw [Nat.pow_succ]
      have hb_le : bNat ≤ 255 := by omega
      have : bNat * 256 ^ k ≤ 255 * 256 ^ k := Nat.mul_le_mul_right _ hb_le
      omega
    have hconv : JuliaLean.base.int.convert t (JuliaLean.base.int.lit .u8 b8.toNat) =
        .ok (JInt.wrap t (bNat : Int)) := by
      rw [hb]
      exact rdConvertByte hu h8 hb_lt
    let shiftCnt := JuliaLean.base.int.mul (JuliaLean.base.int.lit .i64 8) (JuliaLean.base.int.lit .i64 k)
    have hshift_cnt_val : shiftCnt.val = (8 * k : Nat) := rdMul8 (by omega)
    have hshift_cnt_nn : 0 ≤ shiftCnt.val := by rw [hshift_cnt_val]; exact Int.natCast_nonneg _
    have hpat_prev : pattern (JInt.wrap t (prevNat : Int)) = prevNat := by
      rw [pattern_of_nonneg _ (by rw [rdWrapVal hu hprev_lt]; exact Int.natCast_nonneg _),
        rdWrapVal hu hprev_lt, Int.toNat_natCast]
    have hb_lt2 : bNat < 2 ^ t.bits := by
      have : 256 ≤ 2 ^ t.bits := by
        calc 256 = 2 ^ 8 := by decide
          _ ≤ 2 ^ t.bits := Nat.pow_le_pow_right (by decide) h8
      omega
    have hpat_b : pattern (JInt.wrap t (bNat : Int)) = bNat := by
      rw [pattern_of_nonneg _ (by rw [rdWrapVal hu hb_lt2]; exact Int.natCast_nonneg _),
        rdWrapVal hu hb_lt2, Int.toNat_natCast]
    have hpat_shl : pattern (JuliaLean.base.int.shl_Int (JInt.wrap t (bNat : Int)) shiftCnt) =
        bNat * 2 ^ (8 * k) := by
      rw [pattern_shl_Int _ shiftCnt hshift_cnt_nn, hpat_b, hshift_cnt_val, Int.toNat_natCast]
      exact Nat.mod_eq_of_lt (by rw [hpow_eq]; omega)
    have hlor : Nat.lor prevNat (bNat * 2 ^ (8 * k)) = prevNat + bNat * 256 ^ k := by
      rw [rdLorComm, rdLorDisjoint (bNat * 2 ^ (8 * k)) prevNat (8 * k)
        (by simp) (by rw [hpow_eq]; exact ih_lt), hpow_eq, Nat.add_comm]
    have hbor_step : JuliaLean.base.int.bor (JInt.wrap t (prevNat : Int))
        (JuliaLean.base.int.shl_Int (JInt.wrap t (bNat : Int)) shiftCnt) =
        JInt.wrap t ((prevNat + bNat * 256 ^ k : Nat) : Int) := by
      rw [rdBorEq hu, hpat_prev, hpat_shl, hlor]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hprev, hb]
    refine ⟨hsum_lt, ?_⟩
    rw [rdForInAppend _ _ _ _ (fun k w st w1 st1 => rdBind2NotDone _ _ _ st w1 st1)]
    rw [rdEstateBindOk _ ih_eq]
    rw [List.forIn_cons]
    rw [rdEstateBindOk _ (loadBodyT_ok t s k (JInt.wrap t (prevNat : Int)) b8
        (JInt.wrap t (bNat : Int)) hget hconv)]
    dsimp only [List.forIn_nil]
    rw [hbor_step]
    rfl

private theorem rdBitcastId {t : IntTy} (word : JInt t) (h : t.bits = t.bits) :
    JuliaLean.base.int.bitcast t word h = word := by
  apply Subtype.ext
  rw [JuliaLean.Proofs.base.int.bitcast_val, wrapInt_of_inRange _ word.val word.property]

private theorem readWord_u16_ok (ltoh : JInt .u16 → JInt .u16) (hlittle : ∀ x, ltoh x = x)
    (s : JuliaLean.base.iobuffer.BufferState)
    (hr : s.readable = true) (hp : 1 ≤ s.ptr.val)
    (hs : s.ptr.val + 2 ≤ s.size.val + 1)
    (hdata : s.size.val ≤ s.data.length)
    (hwrap : s.ptr.val + 2 ≤ IntTy.i64.max) :
    ∃ (w : JInt .u16) (s' : JuliaLean.base.iobuffer.BufferState),
      (readUnsignedWord .u16 ltoh).run s = .ok w s' ∧
      w.val = wordAt s.data (s.ptr.val - 1).toNat 2 ∧
      s'.ptr.val = s.ptr.val + 2 ∧ s'.readable = true ∧ s'.size = s.size ∧ s'.data = s.data := by
  have hsize_prop := s.size.property
  have hptr_prop := s.ptr.property
  have hi1_val : (JuliaLean.base.iobuffer.one).val = 1 := rfl
  have hsub_val : (JuliaLean.base.int.sub s.size s.ptr).val = s.size.val - s.ptr.val := by
    rw [rdSubVal]
    exact wrapInt_of_inRange .i64 _ ⟨by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hsize_prop hptr_prop ⊢; omega,
      by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hsize_prop hptr_prop ⊢; omega⟩
  have havail_val : (JuliaLean.base.iobuffer.fieldsBytesavailable (JuliaLean.base.iobuffer.bufferFields s)).val =
      s.size.val - s.ptr.val + 1 := by
    unfold JuliaLean.base.iobuffer.fieldsBytesavailable JuliaLean.base.iobuffer.bufferFields
    dsimp only
    rw [rdAddVal, hsub_val, hi1_val]
    exact wrapInt_of_inRange .i64 _ ⟨by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hsize_prop hptr_prop ⊢; omega,
      by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hsize_prop hptr_prop ⊢; omega⟩
  have hlt_eof : JuliaLean.base.int.lt
      (JuliaLean.base.iobuffer.fieldsBytesavailable (JuliaLean.base.iobuffer.bufferFields s))
      (JuliaLean.base.int.sizeof (JuliaLean.base.iobuffer.initialWord .u16)) = false := by
    have hsz : (JuliaLean.base.int.sizeof (JuliaLean.base.iobuffer.initialWord .u16)).val = 2 := rfl
    simp only [JuliaLean.base.int.lt, if_pos (rfl : IntTy.i64.signed = IntTy.i64.signed),
      JuliaLean.Proofs.base.int.ltPromote_eq rfl, havail_val, hsz]
    exact decide_eq_false (by omega)
  obtain ⟨hw_lt, hfor⟩ := loadT_forIn_eq .u16 rfl 2 rfl (by decide) (by decide) s hp (by omega) hwrap 2
    (Nat.le_refl _)
  generalize hwNat : (List.range 2).foldl
    (fun n j => n + (s.data.getD ((s.ptr.val - 1).toNat + j) 0).toNat * 256 ^ j) 0 = wNat at hw_lt hfor
  let w : JInt .u16 := JInt.wrap .u16 (wNat : Int)
  let s' : JuliaLean.base.iobuffer.BufferState := { s with ptr := s.ptr + JuliaLean.base.iobuffer.i 2 }
  have hptr_next : s'.ptr.val = s.ptr.val + 2 := by
    change wrapInt .i64 (s.ptr.val + (JuliaLean.base.iobuffer.i 2).val) = _
    rw [show (JuliaLean.base.iobuffer.i 2).val = 2 from rfl]
    exact wrapInt_of_inRange .i64 _ ⟨by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hptr_prop ⊢; omega,
      by simp [IntTy.max, IntTy.signed, IntTy.bits] at hwrap ⊢; omega⟩
  have hptr_add_eq : JuliaLean.base.int.add s.ptr
      (JuliaLean.base.int.sizeof (JuliaLean.base.iobuffer.initialWord .u16)) =
      s.ptr + JuliaLean.base.iobuffer.i 2 := by
    apply Subtype.ext
    rw [rdAddVal]
    rfl
  have hw_val : w.val = wordAt s.data (s.ptr.val - 1).toNat 2 := by
    unfold wordAt
    rw [hwNat]
    exact rdWrapVal rfl (by
      have h : (256 : Nat) ^ 2 = 2 ^ IntTy.u16.bits := by decide
      omega)
  have hread_field : (JuliaLean.base.iobuffer.bufferFields s).readable = true := hr
  have hdata_field : (JuliaLean.base.iobuffer.bufferFields s).data = s.data := rfl
  have hptr_field : (JuliaLean.base.iobuffer.bufferFields s).ptr = s.ptr := rfl
  have hload : (JuliaLean.base.iobuffer.source_load_from_array rationalGetByte
      (fun | .u16, w => pure (ltoh w) | _, w => pure w)
      (fun k w => pure (JuliaLean.base.iobuffer.bitcastWord k w))
      .u16 s.data s.ptr).run s = .ok w s := by
    change (do
      let __s ← forIn (m := JuliaLean.base.iobuffer.M) (List.range 2)
        (JInt.wrap .u16 0) (loadBodyT .u16 s)
      let __do_lift ← (pure (ltoh __s) : JuliaLean.base.iobuffer.M (JInt .u16))
      JuliaLean.base.iobuffer.reinterpretWord
        (fun k w => pure (JuliaLean.base.iobuffer.bitcastWord k w)) .u16 __do_lift).run s = .ok w s
    rw [rdEstateBindOk _ hfor, rdPureBind, hlittle]
    change (if (true && true) = true then
        (Pure.pure (JuliaLean.base.int.bitcast .u16 w rfl) : JuliaLean.base.iobuffer.M (JInt .u16))
      else (Pure.pure (JuliaLean.base.int.bitcast .u16 w rfl) : JuliaLean.base.iobuffer.M (JInt .u16))).run s = .ok w s
    simp only [Bool.and_self, ↓reduceIte, rdBitcastId]
    rfl
  have hpeek : (JuliaLean.base.iobuffer.source_peek_multibyte
      JuliaLean.base.iobuffer.bufferAccess rationalGetByte
      (fun | .u16, w => pure (ltoh w) | _, w => pure w)
      (fun k w => pure (JuliaLean.base.iobuffer.bitcastWord k w)) () .u16).run s = .ok w s := by
    unfold JuliaLean.base.iobuffer.source_peek_multibyte
    rw [rdEstateBindOk _ (rdGetRun s)]
    simp only [hread_field, hdata_field, hptr_field, hlt_eof,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hload
  have hrun : (readUnsignedWord .u16 ltoh).run s = .ok w s' := by
    change (JuliaLean.base.iobuffer.source_read_multibyte
      JuliaLean.base.iobuffer.bufferAccess rationalGetByte
      (fun | .u16, w => pure (ltoh w) | _, w => pure w)
      (fun k w => pure (JuliaLean.base.iobuffer.bitcastWord k w)) () .u16).run s = .ok w s'
    unfold JuliaLean.base.iobuffer.source_read_multibyte
    rw [rdEstateBindOk _ hpeek]
    rw [rdEstateBindOk _ (rdGetRun s)]
    rw [rdEstateBindOk _ (rdSetRun s _)]
    simp only [EStateM.run, Pure.pure, EStateM.pure,
      JuliaLean.base.iobuffer.bufferFields, JuliaLean.base.iobuffer.updateBufferFields, hptr_add_eq]
    rfl
  exact ⟨w, s', hrun, hw_val, hptr_next, hr, rfl, rfl⟩

private theorem readWord_u32_ok (ltoh : JInt .u32 → JInt .u32) (hlittle : ∀ x, ltoh x = x)
    (s : JuliaLean.base.iobuffer.BufferState)
    (hr : s.readable = true) (hp : 1 ≤ s.ptr.val)
    (hs : s.ptr.val + 4 ≤ s.size.val + 1)
    (hdata : s.size.val ≤ s.data.length)
    (hwrap : s.ptr.val + 4 ≤ IntTy.i64.max) :
    ∃ (w : JInt .u32) (s' : JuliaLean.base.iobuffer.BufferState),
      (readUnsignedWord .u32 ltoh).run s = .ok w s' ∧
      w.val = wordAt s.data (s.ptr.val - 1).toNat 4 ∧
      s'.ptr.val = s.ptr.val + 4 ∧ s'.readable = true ∧ s'.size = s.size ∧ s'.data = s.data := by
  have hsize_prop := s.size.property
  have hptr_prop := s.ptr.property
  have hi1_val : (JuliaLean.base.iobuffer.one).val = 1 := rfl
  have hsub_val : (JuliaLean.base.int.sub s.size s.ptr).val = s.size.val - s.ptr.val := by
    rw [rdSubVal]
    exact wrapInt_of_inRange .i64 _ ⟨by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hsize_prop hptr_prop ⊢; omega,
      by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hsize_prop hptr_prop ⊢; omega⟩
  have havail_val : (JuliaLean.base.iobuffer.fieldsBytesavailable (JuliaLean.base.iobuffer.bufferFields s)).val =
      s.size.val - s.ptr.val + 1 := by
    unfold JuliaLean.base.iobuffer.fieldsBytesavailable JuliaLean.base.iobuffer.bufferFields
    dsimp only
    rw [rdAddVal, hsub_val, hi1_val]
    exact wrapInt_of_inRange .i64 _ ⟨by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hsize_prop hptr_prop ⊢; omega,
      by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hsize_prop hptr_prop ⊢; omega⟩
  have hlt_eof : JuliaLean.base.int.lt
      (JuliaLean.base.iobuffer.fieldsBytesavailable (JuliaLean.base.iobuffer.bufferFields s))
      (JuliaLean.base.int.sizeof (JuliaLean.base.iobuffer.initialWord .u32)) = false := by
    have hsz : (JuliaLean.base.int.sizeof (JuliaLean.base.iobuffer.initialWord .u32)).val = 4 := rfl
    simp only [JuliaLean.base.int.lt, if_pos (rfl : IntTy.i64.signed = IntTy.i64.signed),
      JuliaLean.Proofs.base.int.ltPromote_eq rfl, havail_val, hsz]
    exact decide_eq_false (by omega)
  obtain ⟨hw_lt, hfor⟩ := loadT_forIn_eq .u32 rfl 4 rfl (by decide) (by decide) s hp (by omega) hwrap 4
    (Nat.le_refl _)
  generalize hwNat : (List.range 4).foldl
    (fun n j => n + (s.data.getD ((s.ptr.val - 1).toNat + j) 0).toNat * 256 ^ j) 0 = wNat at hw_lt hfor
  let w : JInt .u32 := JInt.wrap .u32 (wNat : Int)
  let s' : JuliaLean.base.iobuffer.BufferState := { s with ptr := s.ptr + JuliaLean.base.iobuffer.i 4 }
  have hptr_next : s'.ptr.val = s.ptr.val + 4 := by
    change wrapInt .i64 (s.ptr.val + (JuliaLean.base.iobuffer.i 4).val) = _
    rw [show (JuliaLean.base.iobuffer.i 4).val = 4 from rfl]
    exact wrapInt_of_inRange .i64 _ ⟨by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hptr_prop ⊢; omega,
      by simp [IntTy.max, IntTy.signed, IntTy.bits] at hwrap ⊢; omega⟩
  have hptr_add_eq : JuliaLean.base.int.add s.ptr
      (JuliaLean.base.int.sizeof (JuliaLean.base.iobuffer.initialWord .u32)) =
      s.ptr + JuliaLean.base.iobuffer.i 4 := by
    apply Subtype.ext
    rw [rdAddVal]
    rfl
  have hw_val : w.val = wordAt s.data (s.ptr.val - 1).toNat 4 := by
    unfold wordAt
    rw [hwNat]
    exact rdWrapVal rfl (by
      have h : (256 : Nat) ^ 4 = 2 ^ IntTy.u32.bits := by decide
      omega)
  have hread_field : (JuliaLean.base.iobuffer.bufferFields s).readable = true := hr
  have hdata_field : (JuliaLean.base.iobuffer.bufferFields s).data = s.data := rfl
  have hptr_field : (JuliaLean.base.iobuffer.bufferFields s).ptr = s.ptr := rfl
  have hload : (JuliaLean.base.iobuffer.source_load_from_array rationalGetByte
      (fun | .u32, w => pure (ltoh w) | _, w => pure w)
      (fun k w => pure (JuliaLean.base.iobuffer.bitcastWord k w))
      .u32 s.data s.ptr).run s = .ok w s := by
    change (do
      let __s ← forIn (m := JuliaLean.base.iobuffer.M) (List.range 4)
        (JInt.wrap .u32 0) (loadBodyT .u32 s)
      let __do_lift ← (pure (ltoh __s) : JuliaLean.base.iobuffer.M (JInt .u32))
      JuliaLean.base.iobuffer.reinterpretWord
        (fun k w => pure (JuliaLean.base.iobuffer.bitcastWord k w)) .u32 __do_lift).run s = .ok w s
    rw [rdEstateBindOk _ hfor, rdPureBind, hlittle]
    change (if (true && true) = true then
        (Pure.pure (JuliaLean.base.int.bitcast .u32 w rfl) : JuliaLean.base.iobuffer.M (JInt .u32))
      else (Pure.pure (JuliaLean.base.int.bitcast .u32 w rfl) : JuliaLean.base.iobuffer.M (JInt .u32))).run s = .ok w s
    simp only [Bool.and_self, ↓reduceIte, rdBitcastId]
    rfl
  have hpeek : (JuliaLean.base.iobuffer.source_peek_multibyte
      JuliaLean.base.iobuffer.bufferAccess rationalGetByte
      (fun | .u32, w => pure (ltoh w) | _, w => pure w)
      (fun k w => pure (JuliaLean.base.iobuffer.bitcastWord k w)) () .u32).run s = .ok w s := by
    unfold JuliaLean.base.iobuffer.source_peek_multibyte
    rw [rdEstateBindOk _ (rdGetRun s)]
    simp only [hread_field, hdata_field, hptr_field, hlt_eof,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hload
  have hrun : (readUnsignedWord .u32 ltoh).run s = .ok w s' := by
    change (JuliaLean.base.iobuffer.source_read_multibyte
      JuliaLean.base.iobuffer.bufferAccess rationalGetByte
      (fun | .u32, w => pure (ltoh w) | _, w => pure w)
      (fun k w => pure (JuliaLean.base.iobuffer.bitcastWord k w)) () .u32).run s = .ok w s'
    unfold JuliaLean.base.iobuffer.source_read_multibyte
    rw [rdEstateBindOk _ hpeek]
    rw [rdEstateBindOk _ (rdGetRun s)]
    rw [rdEstateBindOk _ (rdSetRun s _)]
    simp only [EStateM.run, Pure.pure, EStateM.pure,
      JuliaLean.base.iobuffer.bufferFields, JuliaLean.base.iobuffer.updateBufferFields, hptr_add_eq]
    rfl
  exact ⟨w, s', hrun, hw_val, hptr_next, hr, rfl, rfl⟩

private theorem readWord_u64_ok (ltoh : JInt .u64 → JInt .u64) (hlittle : ∀ x, ltoh x = x)
    (s : JuliaLean.base.iobuffer.BufferState)
    (hr : s.readable = true) (hp : 1 ≤ s.ptr.val)
    (hs : s.ptr.val + 8 ≤ s.size.val + 1)
    (hdata : s.size.val ≤ s.data.length)
    (hwrap : s.ptr.val + 8 ≤ IntTy.i64.max) :
    ∃ (w : JInt .u64) (s' : JuliaLean.base.iobuffer.BufferState),
      (readUnsignedWord .u64 ltoh).run s = .ok w s' ∧
      w.val = wordAt s.data (s.ptr.val - 1).toNat 8 ∧
      s'.ptr.val = s.ptr.val + 8 ∧ s'.readable = true ∧ s'.size = s.size ∧ s'.data = s.data := by
  have hsize_prop := s.size.property
  have hptr_prop := s.ptr.property
  have hi1_val : (JuliaLean.base.iobuffer.one).val = 1 := rfl
  have hsub_val : (JuliaLean.base.int.sub s.size s.ptr).val = s.size.val - s.ptr.val := by
    rw [rdSubVal]
    exact wrapInt_of_inRange .i64 _ ⟨by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hsize_prop hptr_prop ⊢; omega,
      by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hsize_prop hptr_prop ⊢; omega⟩
  have havail_val : (JuliaLean.base.iobuffer.fieldsBytesavailable (JuliaLean.base.iobuffer.bufferFields s)).val =
      s.size.val - s.ptr.val + 1 := by
    unfold JuliaLean.base.iobuffer.fieldsBytesavailable JuliaLean.base.iobuffer.bufferFields
    dsimp only
    rw [rdAddVal, hsub_val, hi1_val]
    exact wrapInt_of_inRange .i64 _ ⟨by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hsize_prop hptr_prop ⊢; omega,
      by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hsize_prop hptr_prop ⊢; omega⟩
  have hlt_eof : JuliaLean.base.int.lt
      (JuliaLean.base.iobuffer.fieldsBytesavailable (JuliaLean.base.iobuffer.bufferFields s))
      (JuliaLean.base.int.sizeof (JuliaLean.base.iobuffer.initialWord .u64)) = false := by
    have hsz : (JuliaLean.base.int.sizeof (JuliaLean.base.iobuffer.initialWord .u64)).val = 8 := rfl
    simp only [JuliaLean.base.int.lt, if_pos (rfl : IntTy.i64.signed = IntTy.i64.signed),
      JuliaLean.Proofs.base.int.ltPromote_eq rfl, havail_val, hsz]
    exact decide_eq_false (by omega)
  obtain ⟨hw_lt, hfor⟩ := loadT_forIn_eq .u64 rfl 8 rfl (by decide) (by decide) s hp (by omega) hwrap 8
    (Nat.le_refl _)
  generalize hwNat : (List.range 8).foldl
    (fun n j => n + (s.data.getD ((s.ptr.val - 1).toNat + j) 0).toNat * 256 ^ j) 0 = wNat at hw_lt hfor
  let w : JInt .u64 := JInt.wrap .u64 (wNat : Int)
  let s' : JuliaLean.base.iobuffer.BufferState := { s with ptr := s.ptr + JuliaLean.base.iobuffer.i 8 }
  have hptr_next : s'.ptr.val = s.ptr.val + 8 := by
    change wrapInt .i64 (s.ptr.val + (JuliaLean.base.iobuffer.i 8).val) = _
    rw [show (JuliaLean.base.iobuffer.i 8).val = 8 from rfl]
    exact wrapInt_of_inRange .i64 _ ⟨by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hptr_prop ⊢; omega,
      by simp [IntTy.max, IntTy.signed, IntTy.bits] at hwrap ⊢; omega⟩
  have hptr_add_eq : JuliaLean.base.int.add s.ptr
      (JuliaLean.base.int.sizeof (JuliaLean.base.iobuffer.initialWord .u64)) =
      s.ptr + JuliaLean.base.iobuffer.i 8 := by
    apply Subtype.ext
    rw [rdAddVal]
    rfl
  have hw_val : w.val = wordAt s.data (s.ptr.val - 1).toNat 8 := by
    unfold wordAt
    rw [hwNat]
    exact rdWrapVal rfl (by
      have h : (256 : Nat) ^ 8 = 2 ^ IntTy.u64.bits := by decide
      omega)
  have hread_field : (JuliaLean.base.iobuffer.bufferFields s).readable = true := hr
  have hdata_field : (JuliaLean.base.iobuffer.bufferFields s).data = s.data := rfl
  have hptr_field : (JuliaLean.base.iobuffer.bufferFields s).ptr = s.ptr := rfl
  have hload : (JuliaLean.base.iobuffer.source_load_from_array rationalGetByte
      (fun | .u64, w => pure (ltoh w) | _, w => pure w)
      (fun k w => pure (JuliaLean.base.iobuffer.bitcastWord k w))
      .u64 s.data s.ptr).run s = .ok w s := by
    change (do
      let __s ← forIn (m := JuliaLean.base.iobuffer.M) (List.range 8)
        (JInt.wrap .u64 0) (loadBodyT .u64 s)
      let __do_lift ← (pure (ltoh __s) : JuliaLean.base.iobuffer.M (JInt .u64))
      JuliaLean.base.iobuffer.reinterpretWord
        (fun k w => pure (JuliaLean.base.iobuffer.bitcastWord k w)) .u64 __do_lift).run s = .ok w s
    rw [rdEstateBindOk _ hfor, rdPureBind, hlittle]
    change (if (true && true) = true then
        (Pure.pure (JuliaLean.base.int.bitcast .u64 w rfl) : JuliaLean.base.iobuffer.M (JInt .u64))
      else (Pure.pure (JuliaLean.base.int.bitcast .u64 w rfl) : JuliaLean.base.iobuffer.M (JInt .u64))).run s = .ok w s
    simp only [Bool.and_self, ↓reduceIte, rdBitcastId]
    rfl
  have hpeek : (JuliaLean.base.iobuffer.source_peek_multibyte
      JuliaLean.base.iobuffer.bufferAccess rationalGetByte
      (fun | .u64, w => pure (ltoh w) | _, w => pure w)
      (fun k w => pure (JuliaLean.base.iobuffer.bitcastWord k w)) () .u64).run s = .ok w s := by
    unfold JuliaLean.base.iobuffer.source_peek_multibyte
    rw [rdEstateBindOk _ (rdGetRun s)]
    simp only [hread_field, hdata_field, hptr_field, hlt_eof,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hload
  have hrun : (readUnsignedWord .u64 ltoh).run s = .ok w s' := by
    change (JuliaLean.base.iobuffer.source_read_multibyte
      JuliaLean.base.iobuffer.bufferAccess rationalGetByte
      (fun | .u64, w => pure (ltoh w) | _, w => pure w)
      (fun k w => pure (JuliaLean.base.iobuffer.bitcastWord k w)) () .u64).run s = .ok w s'
    unfold JuliaLean.base.iobuffer.source_read_multibyte
    rw [rdEstateBindOk _ hpeek]
    rw [rdEstateBindOk _ (rdGetRun s)]
    rw [rdEstateBindOk _ (rdSetRun s _)]
    simp only [EStateM.run, Pure.pure, EStateM.pure,
      JuliaLean.base.iobuffer.bufferFields, JuliaLean.base.iobuffer.updateBufferFields, hptr_add_eq]
    rfl
  exact ⟨w, s', hrun, hw_val, hptr_next, hr, rfl, rfl⟩

private theorem readWord_u128_ok (ltoh : JInt .u128 → JInt .u128) (hlittle : ∀ x, ltoh x = x)
    (s : JuliaLean.base.iobuffer.BufferState)
    (hr : s.readable = true) (hp : 1 ≤ s.ptr.val)
    (hs : s.ptr.val + 16 ≤ s.size.val + 1)
    (hdata : s.size.val ≤ s.data.length)
    (hwrap : s.ptr.val + 16 ≤ IntTy.i64.max) :
    ∃ (w : JInt .u128) (s' : JuliaLean.base.iobuffer.BufferState),
      (readUnsignedWord .u128 ltoh).run s = .ok w s' ∧
      w.val = wordAt s.data (s.ptr.val - 1).toNat 16 ∧
      s'.ptr.val = s.ptr.val + 16 ∧ s'.readable = true ∧ s'.size = s.size ∧ s'.data = s.data := by
  have hsize_prop := s.size.property
  have hptr_prop := s.ptr.property
  have hi1_val : (JuliaLean.base.iobuffer.one).val = 1 := rfl
  have hsub_val : (JuliaLean.base.int.sub s.size s.ptr).val = s.size.val - s.ptr.val := by
    rw [rdSubVal]
    exact wrapInt_of_inRange .i64 _ ⟨by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hsize_prop hptr_prop ⊢; omega,
      by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hsize_prop hptr_prop ⊢; omega⟩
  have havail_val : (JuliaLean.base.iobuffer.fieldsBytesavailable (JuliaLean.base.iobuffer.bufferFields s)).val =
      s.size.val - s.ptr.val + 1 := by
    unfold JuliaLean.base.iobuffer.fieldsBytesavailable JuliaLean.base.iobuffer.bufferFields
    dsimp only
    rw [rdAddVal, hsub_val, hi1_val]
    exact wrapInt_of_inRange .i64 _ ⟨by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hsize_prop hptr_prop ⊢; omega,
      by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hsize_prop hptr_prop ⊢; omega⟩
  have hlt_eof : JuliaLean.base.int.lt
      (JuliaLean.base.iobuffer.fieldsBytesavailable (JuliaLean.base.iobuffer.bufferFields s))
      (JuliaLean.base.int.sizeof (JuliaLean.base.iobuffer.initialWord .u128)) = false := by
    have hsz : (JuliaLean.base.int.sizeof (JuliaLean.base.iobuffer.initialWord .u128)).val = 16 := rfl
    simp only [JuliaLean.base.int.lt, if_pos (rfl : IntTy.i64.signed = IntTy.i64.signed),
      JuliaLean.Proofs.base.int.ltPromote_eq rfl, havail_val, hsz]
    exact decide_eq_false (by omega)
  obtain ⟨hw_lt, hfor⟩ := loadT_forIn_eq .u128 rfl 16 rfl (by decide) (by decide) s hp (by omega) hwrap 16
    (Nat.le_refl _)
  generalize hwNat : (List.range 16).foldl
    (fun n j => n + (s.data.getD ((s.ptr.val - 1).toNat + j) 0).toNat * 256 ^ j) 0 = wNat at hw_lt hfor
  let w : JInt .u128 := JInt.wrap .u128 (wNat : Int)
  let s' : JuliaLean.base.iobuffer.BufferState := { s with ptr := s.ptr + JuliaLean.base.iobuffer.i 16 }
  have hptr_next : s'.ptr.val = s.ptr.val + 16 := by
    change wrapInt .i64 (s.ptr.val + (JuliaLean.base.iobuffer.i 16).val) = _
    rw [show (JuliaLean.base.iobuffer.i 16).val = 16 from rfl]
    exact wrapInt_of_inRange .i64 _ ⟨by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hptr_prop ⊢; omega,
      by simp [IntTy.max, IntTy.signed, IntTy.bits] at hwrap ⊢; omega⟩
  have hptr_add_eq : JuliaLean.base.int.add s.ptr
      (JuliaLean.base.int.sizeof (JuliaLean.base.iobuffer.initialWord .u128)) =
      s.ptr + JuliaLean.base.iobuffer.i 16 := by
    apply Subtype.ext
    rw [rdAddVal]
    rfl
  have hw_val : w.val = wordAt s.data (s.ptr.val - 1).toNat 16 := by
    unfold wordAt
    rw [hwNat]
    exact rdWrapVal rfl (by
      have h : (256 : Nat) ^ 16 = 2 ^ IntTy.u128.bits := by decide
      omega)
  have hread_field : (JuliaLean.base.iobuffer.bufferFields s).readable = true := hr
  have hdata_field : (JuliaLean.base.iobuffer.bufferFields s).data = s.data := rfl
  have hptr_field : (JuliaLean.base.iobuffer.bufferFields s).ptr = s.ptr := rfl
  have hload : (JuliaLean.base.iobuffer.source_load_from_array rationalGetByte
      (fun | .u128, w => pure (ltoh w) | _, w => pure w)
      (fun k w => pure (JuliaLean.base.iobuffer.bitcastWord k w))
      .u128 s.data s.ptr).run s = .ok w s := by
    change (do
      let __s ← forIn (m := JuliaLean.base.iobuffer.M) (List.range 16)
        (JInt.wrap .u128 0) (loadBodyT .u128 s)
      let __do_lift ← (pure (ltoh __s) : JuliaLean.base.iobuffer.M (JInt .u128))
      JuliaLean.base.iobuffer.reinterpretWord
        (fun k w => pure (JuliaLean.base.iobuffer.bitcastWord k w)) .u128 __do_lift).run s = .ok w s
    rw [rdEstateBindOk _ hfor, rdPureBind, hlittle]
    change (if (true && true) = true then
        (Pure.pure (JuliaLean.base.int.bitcast .u128 w rfl) : JuliaLean.base.iobuffer.M (JInt .u128))
      else (Pure.pure (JuliaLean.base.int.bitcast .u128 w rfl) : JuliaLean.base.iobuffer.M (JInt .u128))).run s = .ok w s
    simp only [Bool.and_self, ↓reduceIte, rdBitcastId]
    rfl
  have hpeek : (JuliaLean.base.iobuffer.source_peek_multibyte
      JuliaLean.base.iobuffer.bufferAccess rationalGetByte
      (fun | .u128, w => pure (ltoh w) | _, w => pure w)
      (fun k w => pure (JuliaLean.base.iobuffer.bitcastWord k w)) () .u128).run s = .ok w s := by
    unfold JuliaLean.base.iobuffer.source_peek_multibyte
    rw [rdEstateBindOk _ (rdGetRun s)]
    simp only [hread_field, hdata_field, hptr_field, hlt_eof,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hload
  have hrun : (readUnsignedWord .u128 ltoh).run s = .ok w s' := by
    change (JuliaLean.base.iobuffer.source_read_multibyte
      JuliaLean.base.iobuffer.bufferAccess rationalGetByte
      (fun | .u128, w => pure (ltoh w) | _, w => pure w)
      (fun k w => pure (JuliaLean.base.iobuffer.bitcastWord k w)) () .u128).run s = .ok w s'
    unfold JuliaLean.base.iobuffer.source_read_multibyte
    rw [rdEstateBindOk _ hpeek]
    rw [rdEstateBindOk _ (rdGetRun s)]
    rw [rdEstateBindOk _ (rdSetRun s _)]
    simp only [EStateM.run, Pure.pure, EStateM.pure,
      JuliaLean.base.iobuffer.bufferFields, JuliaLean.base.iobuffer.updateBufferFields, hptr_add_eq]
    rfl
  exact ⟨w, s', hrun, hw_val, hptr_next, hr, rfl, rfl⟩


private theorem readWord_u8_ok (ltoh : JInt .u8 → JInt .u8)
    (s : JuliaLean.base.iobuffer.BufferState)
    (hr : s.readable = true) (hp : 1 ≤ s.ptr.val)
    (hs : s.ptr.val + 1 ≤ s.size.val + 1)
    (hdata : s.size.val ≤ s.data.length)
    (hwrap : s.ptr.val + 1 ≤ IntTy.i64.max) :
    ∃ (w : JInt .u8) (s' : JuliaLean.base.iobuffer.BufferState),
      (readUnsignedWord .u8 ltoh).run s = .ok w s' ∧
      w.val = wordAt s.data (s.ptr.val - 1).toNat 1 ∧
      s'.ptr.val = s.ptr.val + 1 ∧ s'.readable = true ∧ s'.size = s.size ∧ s'.data = s.data := by
  have hptr_prop := s.ptr.property
  have hsize_prop := s.size.property
  let b8 := s.data.getD (s.ptr.val - 1).toNat 0
  have hb_lt : b8.toNat < 256 := b8.toFin.isLt
  let w : JInt .u8 := JuliaLean.base.int.lit .u8 b8.toNat
  let s' : JuliaLean.base.iobuffer.BufferState :=
    { s with ptr := JuliaLean.base.int.add s.ptr JuliaLean.base.iobuffer.one, readable := true }
  have hptr_next : s'.ptr.val = s.ptr.val + 1 := by
    change (JuliaLean.base.int.add s.ptr JuliaLean.base.iobuffer.one).val = _
    rw [rdAddVal, show (JuliaLean.base.iobuffer.one).val = 1 from rfl]
    exact wrapInt_of_inRange .i64 _ ⟨by simp [IntTy.min, IntTy.signed, IntTy.bits] at hptr_prop ⊢; omega,
      by simp [IntTy.max, IntTy.signed, IntTy.bits] at hwrap ⊢; omega⟩
  have hget : JuliaLean.base.iobuffer.getChecked s.data s.ptr = .ok b8 := by
    unfold JuliaLean.base.iobuffer.getChecked
    rw [if_pos ⟨hp, by omega⟩]
  have hlt : JuliaLean.base.int.lt s.size s.ptr = false := by
    simp only [JuliaLean.base.int.lt, if_pos (rfl : IntTy.i64.signed = IntTy.i64.signed),
      JuliaLean.Proofs.base.int.ltPromote_eq rfl]
    exact decide_eq_false (by omega)
  have hw_val : w.val = wordAt s.data (s.ptr.val - 1).toNat 1 := by
    unfold wordAt
    rw [rdLitU8 hb_lt]
    simp [b8]
  have hrun : (readUnsignedWord .u8 ltoh).run s = .ok w s' := by
    simp only [readUnsignedWord, JuliaLean.base.iobuffer.source_read_uint8,
      JuliaLean.base.iobuffer.bufferAccess, rationalGetByte, JuliaLean.base.iobuffer.bufferFields,
      JuliaLean.base.iobuffer.updateBufferFields, hr, hlt, hget, JuliaLean.base.iobuffer.lift,
      EStateM.run, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  exact ⟨w, s', hrun, hw_val, hptr_next, rfl, rfl, rfl⟩

private theorem readWord_ok (t : IntTy) (hu : t.signed = false) (ltoh : JInt t → JInt t)
    (hlittle : ∀ x, ltoh x = x)
    (s : JuliaLean.base.iobuffer.BufferState)
    (hr : s.readable = true) (hp : 1 ≤ s.ptr.val)
    (hs : s.ptr.val + JuliaLean.base.int.sizeofT t ≤ s.size.val + 1)
    (hdata : s.size.val ≤ s.data.length)
    (hwrap : s.ptr.val + JuliaLean.base.int.sizeofT t ≤ IntTy.i64.max) :
    ∃ (w : JInt t) (s' : JuliaLean.base.iobuffer.BufferState),
      (readUnsignedWord t ltoh).run s = .ok w s' ∧
      w.val = wordAt s.data (s.ptr.val - 1).toNat (JuliaLean.base.int.sizeofT t) ∧
      s'.ptr.val = s.ptr.val + JuliaLean.base.int.sizeofT t ∧ s'.readable = true ∧
      s'.size = s.size ∧ s'.data = s.data := by
  cases t with
  | u8 => exact readWord_u8_ok ltoh s hr hp hs hdata hwrap
  | u16 => exact readWord_u16_ok ltoh hlittle s hr hp hs hdata hwrap
  | u32 => exact readWord_u32_ok ltoh hlittle s hr hp hs hdata hwrap
  | u64 => exact readWord_u64_ok ltoh hlittle s hr hp hs hdata hwrap
  | u128 => exact readWord_u128_ok ltoh hlittle s hr hp hs hdata hwrap
  | _ => exact absurd hu (by decide)

theorem binary_unsigned_read_proven : binary_unsigned_read := by
  intro t hu ltoh hlittle io hr hp hdata hs hwrap
  dsimp only
  obtain ⟨nJ, io1, hread1, hnJ_v, hptr1, hr1, hsize1, hdata1⟩ :=
    readWord_ok t hu ltoh hlittle io hr hp (by omega) hdata (by omega)
  obtain ⟨dJ, io2, hread2, hdJ_v, hptr2, _, _, hdata2⟩ :=
    readWord_ok t hu ltoh hlittle io1 hr1 (by rw [hptr1]; omega) (by rw [hptr1, hsize1]; omega)
      (by rw [hsize1, hdata1]; exact hdata) (by rw [hptr1]; omega)
  have hptr2_eq : io2.ptr.val = io.ptr.val + 2 * (JuliaLean.base.int.sizeofT t : Int) := by
    rw [hptr2, hptr1]; omega
  have hdata2_eq : io2.data = io.data := hdata2.trans hdata1
  have hstart2 : (io1.ptr.val - 1).toNat =
      (io.ptr.val - 1 + (JuliaLean.base.int.sizeofT t : Int)).toNat := by rw [hptr1]; omega
  rw [hdata1, hstart2] at hdJ_v
  generalize hn : wordAt io.data (io.ptr.val - 1).toNat (JuliaLean.base.int.sizeofT t) = n at hnJ_v ⊢
  generalize hd : wordAt io.data (io.ptr.val - 1 + (JuliaLean.base.int.sizeofT t : Int)).toNat
    (JuliaLean.base.int.sizeofT t) = d at hdJ_v ⊢
  simp only [EStateM.run] at hread1 hread2
  have hstep : readUnsignedRational t ltoh io =
      match (exactDivideIntsSource (rational (.bits t)) nJ dJ).mapError JuliaLean.base.iobuffer.IOErr.jl with
      | .ok val => EStateM.Result.ok val io2
      | .error err => EStateM.Result.error err io2 := by
    unfold readUnsignedRational readRationalSource JuliaLean.base.iobuffer.lift
    simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, throw, throwThe,
      MonadExceptOf.throw, EStateM.throw, hread1, hread2]
    cases (exactDivideIntsSource (rational (.bits t)) nJ dJ).mapError JuliaLean.base.iobuffer.IOErr.jl <;> rfl
  rw [hstep]
  have hrat : rational (.bits t) nJ dJ =
      JuliaLean.Proofs.base.rational.Layer4.rational (.bits t) nJ dJ := rfl
  have hc := JuliaLean.Proofs.base.rational.Layer4.native_constructor_aux t nJ dJ
  unfold JuliaLean.Proofs.base.rational.Layer4.ConstructorContract
    JuliaLean.Proofs.base.rational.Layer4.FitsPair JuliaLean.Proofs.base.rational.Layer4.ExactResult
    JuliaLean.Proofs.base.rational.Layer4.Represents JuliaLean.Proofs.base.rational.Layer4.Canonical
    JuliaLean.Proofs.base.rational.Layer4.IntegerParameters.fits
    JuliaLean.Proofs.base.rational.Layer4.IntegerParameters.ops
    JuliaLean.base.rational.jintOps JuliaLean.Proofs.base.rational.Layer4.reduced at hc
  dsimp only [JuliaLean.Proofs.base.rational.Layer4.val, JuliaLean.Proofs.base.rational.Layer4.rn,
    JuliaLean.Proofs.base.rational.Layer4.rd] at hc
  rw [hnJ_v, hdJ_v] at hc
  refine ⟨fun hnz => ?_, fun hn0 hd0 => ?_⟩
  · have hg_nz : Nat.gcd n.natAbs d.natAbs ≠ 0 := by
      intro hg0
      have ⟨h1, h2⟩ := Nat.gcd_eq_zero_iff.mp hg0
      rcases hnz with hn | hd
      · exact hn (by omega)
      · exact hd (by omega)
    let g : Int := Nat.gcd n.natAbs d.natAbs
    have hg_pos : 0 < g := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hg_nz)
    have hn_nn : 0 ≤ n := by rw [← hnJ_v]; exact nonneg_of_unsigned hu nJ
    have hd_nn : 0 ≤ d := by rw [← hdJ_v]; exact nonneg_of_unsigned hu dJ
    have hnot_negU : ¬ ((!t.signed) = true ∧ n ≠ 0 ∧ ((n < 0) ≠ (d < 0))) := by
      rintro ⟨_, _, hne⟩
      exact hne (propext ⟨fun h => absurd h (Int.not_lt.mpr hn_nn), fun h => absurd h (Int.not_lt.mpr hd_nn)⟩)
    have hr1_fit : t.min ≤ ((n.tdiv g).natAbs : Int) ∧ ((n.tdiv g).natAbs : Int) ≤ t.max := by
      have h1 := fits_between nJ (tdiv_between nJ.val g hg_pos)
      have h2 : 0 ≤ n.tdiv g := (tdiv_between n g hg_pos).1 hn_nn |>.1
      rw [hnJ_v] at h1
      rw [Int.natAbs_of_nonneg h2]
      exact h1
    have hr2_fit : t.min ≤ ((d.tdiv g).natAbs : Int) ∧ ((d.tdiv g).natAbs : Int) ≤ t.max := by
      have h1 := fits_between dJ (tdiv_between dJ.val g hg_pos)
      have h2 : 0 ≤ d.tdiv g := (tdiv_between d g hg_pos).1 hd_nn |>.1
      rw [hdJ_v] at h1
      rw [Int.natAbs_of_nonneg h2]
      exact h1
    have hconv : (t.min ≤ (if !t.signed then ((n.tdiv g).natAbs : Int) else n.tdiv g) ∧
        (if !t.signed then ((n.tdiv g).natAbs : Int) else n.tdiv g) ≤ t.max) ∧
        (t.min ≤ (if !t.signed then ((d.tdiv g).natAbs : Int) else d.tdiv g) ∧
        (if !t.signed then ((d.tdiv g).natAbs : Int) else d.tdiv g) ≤ t.max) := by
      simp only [hu, Bool.not_false, ↓reduceIte]
      exact ⟨hr1_fit, hr2_fit⟩
    obtain ⟨q, hq_ok, hq_norm, hq_cross, hq_den_pos, _⟩ :=
      (hc.2.2.2 hg_nz hnot_negU hconv).1 (fun hlt => absurd hlt (Int.not_lt.mpr (by
        rw [if_pos (by simp [hu])]; exact Int.natCast_nonneg _)))
    unfold exactDivideIntsSource
    rw [hrat, hq_ok]
    exact ⟨q, io2, rfl, hq_norm, hq_cross, hq_den_pos, hptr2_eq, hdata2_eq⟩
  · have hg0 : Nat.gcd n.natAbs d.natAbs = 0 := by
      rw [hn0, hd0, Int.natAbs_zero, Nat.gcd_zero_left]
    obtain ⟨msg, herr⟩ := hc.1 hg0
    unfold exactDivideIntsSource
    rw [hrat, herr]
    exact ⟨io2, msg, rfl, hptr2_eq⟩

end JuliaLean.Proofs.base.rational.Layer6
