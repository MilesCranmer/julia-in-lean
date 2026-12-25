import JuliaLean.Proofs.base.rational.NativeRoundingAndRemainders

namespace JuliaLean.Proofs.base.rational

open JuliaLean JuliaLean.Promotion
open JuliaLean.base.rational
attribute [local instance] instDecidableEqExceptTJlErrorOption

namespace Layer6

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
set_option maxRecDepth 4096
open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
set_option maxRecDepth 4096

private theorem nonnegativePowerRun_eq_powerBySquaring
    (t s : IntTy) (negDead : Rat t → Jl (Rat t))
    (convertOther : Rat t → Jl (Rat t)) (throwDead : Rat t → JInt s → Jl (Rat t))
    (x : Rat t) (n : JInt s) (hn : 0 ≤ n.val) :
    nonnegativePowerRun t s negDead convertOther throwDead x n =
      (let mul := mulRatRatSource (samePromoteOps (nativeOps t)) (dg (.bits t) (.bits t))
       JuliaLean.base.intfuncs.powerBySquaring (JuliaLean.base.intfuncs.bitsOps s)
        mul true (fun q => .ok (JuliaLean.base.number.convertSame q)) convertOther
        (fun q => .ok (JuliaLean.base.number.convertSame q)) JuliaLean.base.number.copy
        (oneRat t) negDead (isOneRationalSource (nativeOps t).isone) mul true x n throwDead) := by
  unfold nonnegativePowerRun powRationalIntegerGeneric
  have hge : JuliaLean.base.int.le (JInt.lit .i64 0) n = true := by
    rw [JuliaLean.Proofs.base.int.le_eq]
    have hzero : (JInt.lit .i64 0).val = 0 := by decide
    rw [hzero]
    simp [hn]
  simp [hge, Bind.bind, Except.bind, Pure.pure, Except.pure]

private def r81MonoidPow {T : Type} (mulOp : T → T → T) (one x : T) : Nat → T
  | 0 => one
  | k + 1 => mulOp (r81MonoidPow mulOp one x k) x

private theorem r81MonoidPow_add {T : Type} (mulOp : T → T → T) (one : T)
    (hassoc : ∀ a b c, mulOp (mulOp a b) c = mulOp a (mulOp b c))
    (honeR : ∀ a, mulOp a one = a) (x : T) (m : Nat) :
    ∀ n : Nat, r81MonoidPow mulOp one x (m + n) =
      mulOp (r81MonoidPow mulOp one x m) (r81MonoidPow mulOp one x n)
  | 0 => by simp [r81MonoidPow, honeR]
  | n + 1 => by
    rw [Nat.add_succ, r81MonoidPow, r81MonoidPow,
      r81MonoidPow_add mulOp one hassoc honeR x m n, hassoc]

private theorem r81FoldlM_const_step {S A B : Type} (step : S → Jl S) :
    ∀ (xs : List A) (ys : List B) (s : S), xs.length = ys.length →
      xs.foldlM (fun s _ => step s) s = ys.foldlM (fun s _ => step s) s
  | [], [], _, _ => rfl
  | _ :: xs, _ :: ys, s, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [List.foldlM_cons]
    cases step s with
    | error _ => rfl
    | ok s' => exact r81FoldlM_const_step step xs ys s' h

private theorem r81RepeatM_succ {S : Type} (n : Nat) (step : S → Jl S) (s : S) :
    JuliaLean.base.intfuncs.repeatM (n + 1) step s =
      (step s).bind (JuliaLean.base.intfuncs.repeatM n step) := by
  unfold JuliaLean.base.intfuncs.repeatM
  rw [r81FoldlM_const_step step (List.range (n + 1)) (0 :: List.range n) s (by simp)]
  rfl

private theorem r81FindMapSucc (l : List Nat) (p : Nat) :
    (l.map Nat.succ).find? (fun i => p.testBit i) =
      (l.find? (fun i => (p / 2).testBit i)).map Nat.succ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.find?_cons, Nat.testBit_succ]
    cases (p / 2).testBit a <;> simp [ih]

private theorem r81FindRangeTestBit : ∀ (w p : Nat), 0 < p → p < 2 ^ w →
    ∃ tz < w, (List.range w).find? (fun i => p.testBit i) = some tz ∧
      p = 2 ^ tz * (1 + 2 * (p / 2 ^ (tz + 1)))
  | 0, p, hp0, hpw => by simp at hpw; omega
  | w + 1, p, hp0, hpw => by
    rw [List.range_succ_eq_map, List.find?_cons, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · simp only [h, Nat.zero_ne_one, decide_false, r81FindMapSucc]
      have hp2_pos : 0 < p / 2 := by omega
      have hp2_lt : p / 2 < 2 ^ w := by rw [Nat.pow_succ] at hpw; omega
      obtain ⟨tz, htz_lt, hfind, heq⟩ := r81FindRangeTestBit w (p / 2) hp2_pos hp2_lt
      rw [hfind]
      refine ⟨tz + 1, by omega, rfl, ?_⟩
      have hdiv : (p / 2) / 2 ^ (tz + 1) = p / 2 ^ (tz + 2) := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2, ← Nat.pow_succ]
      rw [hdiv] at heq
      have hp_eq : p = 2 * (p / 2) := by omega
      have hpow_mul : 2 * (2 ^ tz * (1 + 2 * (p / 2 ^ (tz + 2)))) =
          2 ^ (tz + 1) * (1 + 2 * (p / 2 ^ (tz + 2))) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ tz), ← Nat.pow_succ]
      conv => lhs; rw [hp_eq, heq, hpow_mul]
    · simp only [h, decide_true]
      refine ⟨0, by omega, rfl, ?_⟩
      simp only [Nat.pow_zero, Nat.zero_add, Nat.pow_one, Nat.one_mul]
      omega

private theorem r81SmallToJIntVal {t : IntTy} (n : Nat) (h : n ≤ t.bits) :
    (JuliaLean.C.toJInt t (BitVec.ofNat t.bits n)).val = (n : Int) := by
  rw [JuliaLean.Proofs.base.int.toJInt_ofNat_val]
  cases t <;> simp only [IntTy.bits] at h <;>
    simp [wrapInt, IntTy.signed, IntTy.bits] <;> omega

private theorem r81LitI64ValOfBounds (z : Int)
    (h1 : -9223372036854775808 ≤ z) (h2 : z ≤ 9223372036854775807) :
    (JuliaLean.base.int.lit .i64 z).val = z :=
  wrapInt_of_inRange .i64 z ⟨h1, h2⟩

private theorem r81CttzIntVal {t : IntTy} (x : JInt t) :
    (JuliaLean.base.int.cttz_int x).val =
      (JuliaLean.base.int.trailing_zeros x).val := by
  unfold JuliaLean.base.int.trailing_zeros
  rw [JuliaLean.Proofs.base.int.remT_val]
  unfold JuliaLean.base.int.cttz_int JuliaLean.C.jlCttzInt
  have hle :
      ((List.range t.bits).find?
        (fun i => (JuliaLean.C.fromJInt x).toNat / 2 ^ i % 2 == 1)).getD t.bits ≤ t.bits := by
    cases hc : (List.range t.bits).find?
        (fun i => (JuliaLean.C.fromJInt x).toNat / 2 ^ i % 2 == 1) with
    | none => simp
    | some i =>
      simp only [Option.getD_some]
      exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some hc))
  rw [r81SmallToJIntVal _ hle]
  have hbits : t.bits ≤ 128 := by cases t <;> decide
  exact (r81LitI64ValOfBounds _ (by omega) (by omega)).symm

private theorem r81BitsOpsTrailingZerosEq (t : IntTy) (p : JInt t) :
    (JuliaLean.base.intfuncs.bitsOps t).trailingZeros p =
      (JuliaLean.base.int.cttz_int p).val.toNat := rfl

private theorem r81BitsOpsValueEq (t : IntTy) (p : JInt t) :
    (JuliaLean.base.intfuncs.bitsOps t).value p = p.val := rfl

private theorem r81BitsOpsShiftRightEq (t : IntTy) (p : JInt t) (n : Nat) :
    (JuliaLean.base.intfuncs.bitsOps t).shiftRight p n =
      JuliaLean.base.int.shr_Int p (JuliaLean.base.int.lit .i64 (n : Int)) := by
  rw [JuliaLean.base.intfuncs.bitsOps, JuliaLean.base.intfuncs.bitOps]

private theorem r81BitsOpsShiftRightVal (t : IntTy) (p : JInt t) (n : Nat)
    (h : n ≤ 128) :
    ((JuliaLean.base.intfuncs.bitsOps t).shiftRight p n).val =
      p.val / (2 : Int) ^ n := by
  have hsh := (JuliaLean.Proofs.base.int.shiftIntCount_proven t p
    (JuliaLean.base.int.lit .i64 (n : Int))).1
  have hlit := r81LitI64ValOfBounds (n : Int) (by omega) (by omega)
  have hpos : (0 : Int) ≤ (JuliaLean.base.int.lit .i64 (n : Int)).val := by
    rw [hlit]
    exact Int.natCast_nonneg n
  rw [if_pos hpos, hlit, Int.toNat_natCast] at hsh
  exact (congrArg Subtype.val (r81BitsOpsShiftRightEq t p n)).trans hsh

private theorem r81BitsLe128 (t : IntTy) : t.bits ≤ 128 := by
  cases t <;> decide

private theorem r81ToNatPosOfPos {z : Int} (h : 0 < z) : 0 < z.toNat := by
  omega

private theorem r81BitsOpsTrailingShift (t : IntTy) (p : JInt t)
    (hp : 0 < (JuliaLean.base.intfuncs.bitsOps t).value p) :
    let tz := (JuliaLean.base.intfuncs.bitsOps t).trailingZeros p
    let q := (JuliaLean.base.intfuncs.bitsOps t).shiftRight p (tz + 1)
    0 ≤ (JuliaLean.base.intfuncs.bitsOps t).value q ∧
      ((JuliaLean.base.intfuncs.bitsOps t).value p).toNat =
        2 ^ tz * (1 + 2 * ((JuliaLean.base.intfuncs.bitsOps t).value q).toNat) := by
  dsimp only
  rw [r81BitsOpsValueEq] at hp ⊢
  have hnonneg : 0 ≤ p.val := Int.le_of_lt hp
  have hpat := JuliaLean.Proofs.base.int.pattern_of_nonneg p hnonneg
  have hlt := JuliaLean.Proofs.base.int.pattern_lt p
  have hpat_pos : 0 < JuliaLean.Proofs.base.int.pattern p := by
    rw [hpat]
    exact r81ToNatPosOfPos hp
  obtain ⟨tz, htz_lt, hfind, heq⟩ :=
    r81FindRangeTestBit t.bits (JuliaLean.Proofs.base.int.pattern p) hpat_pos hlt
  have htz_eq : (JuliaLean.base.intfuncs.bitsOps t).trailingZeros p = tz := by
    rw [r81BitsOpsTrailingZerosEq, r81CttzIntVal p,
      JuliaLean.Proofs.base.int.trailing_zeros_val p, hfind,
      Option.getD_some, Int.toNat_natCast]
  rw [htz_eq, r81BitsOpsShiftRightVal t p (tz + 1)
    (Nat.le_trans htz_lt (r81BitsLe128 t))]
  have hpow_pos : (0 : Int) < (2 : Int) ^ (tz + 1) := Int.pow_pos (by decide)
  have hq0 : 0 ≤ p.val / (2 : Int) ^ (tz + 1) :=
    Int.ediv_nonneg hnonneg (Int.le_of_lt hpow_pos)
  refine ⟨hq0, ?_⟩
  have hdiv_nat :
      (p.val / (2 : Int) ^ (tz + 1)).toNat =
        (JuliaLean.Proofs.base.int.pattern p) / 2 ^ (tz + 1) := by
    have h1 :
        (((JuliaLean.Proofs.base.int.pattern p) / 2 ^ (tz + 1) : Nat) : Int) =
          p.val / (2 : Int) ^ (tz + 1) := by
      rw [Int.natCast_ediv, hpat, Int.toNat_of_nonneg hnonneg, Int.natCast_pow]
      rfl
    rw [← h1, Int.toNat_natCast]
  rw [r81BitsOpsValueEq, ← hpat, hdiv_nat]
  exact heq

private def r81One (t : IntTy) : Rat t :=
  ⟨JInt.lit t 1, JInt.lit t 1⟩

private def r81MulOp {t : IntTy} (a b : Rat t) : Rat t :=
  ⟨JuliaLean.base.int.mul a.num b.num, JuliaLean.base.int.mul a.den b.den⟩

private def r81PowerRat (t : IntTy) (x : Rat t) (k : Nat) : Rat t :=
  ⟨JInt.wrap t (x.num.val ^ k), JInt.wrap t (x.den.val ^ k)⟩

private theorem r81JIntMulAssoc (t : IntTy) (a b c : JInt t) :
    JuliaLean.base.int.mul (JuliaLean.base.int.mul a b) c =
      JuliaLean.base.int.mul a (JuliaLean.base.int.mul b c) := by
  apply Subtype.ext
  simp only [JuliaLean.base.int.mul, JuliaLean.Proofs.base.int.mul_int_val]
  rw [JuliaLean.Proofs.base.int.wrapInt_mul_left,
    JuliaLean.Proofs.base.int.wrapInt_mul_right, Int.mul_assoc]

private theorem r81JIntMulOneLeft (t : IntTy) (a : JInt t) :
    JuliaLean.base.int.mul (JInt.lit t 1) a = a := by
  apply Subtype.ext
  have h1 : (JInt.lit t 1).val = 1 := by cases t <;> decide
  rw [JuliaLean.base.int.mul, JuliaLean.Proofs.base.int.mul_int_val,
    h1, Int.one_mul, wrapInt_of_inRange t a.val a.property]

private theorem r81JIntMulOneRight (t : IntTy) (a : JInt t) :
    JuliaLean.base.int.mul a (JInt.lit t 1) = a := by
  apply Subtype.ext
  have h1 : (JInt.lit t 1).val = 1 := by cases t <;> decide
  rw [JuliaLean.base.int.mul, JuliaLean.Proofs.base.int.mul_int_val,
    h1, Int.mul_one, wrapInt_of_inRange t a.val a.property]

private theorem r81MulOpAssoc (t : IntTy) (a b c : Rat t) :
    r81MulOp (r81MulOp a b) c = r81MulOp a (r81MulOp b c) := by
  ext
  · simpa [r81MulOp] using congrArg Subtype.val (r81JIntMulAssoc t a.num b.num c.num)
  · simpa [r81MulOp] using congrArg Subtype.val (r81JIntMulAssoc t a.den b.den c.den)

private theorem r81MulOpOneLeft (t : IntTy) (a : Rat t) :
    r81MulOp (r81One t) a = a := by
  ext
  · simpa [r81MulOp, r81One] using congrArg Subtype.val (r81JIntMulOneLeft t a.num)
  · simpa [r81MulOp, r81One] using congrArg Subtype.val (r81JIntMulOneLeft t a.den)

private theorem r81MulOpOneRight (t : IntTy) (a : Rat t) :
    r81MulOp a (r81One t) = a := by
  ext
  · simpa [r81MulOp, r81One] using congrArg Subtype.val (r81JIntMulOneRight t a.num)
  · simpa [r81MulOp, r81One] using congrArg Subtype.val (r81JIntMulOneRight t a.den)

private theorem r81MonoidPowPowerRat (t : IntTy) (x : Rat t) :
    ∀ k : Nat, r81MonoidPow (r81MulOp (t := t)) (r81One t) x k =
      r81PowerRat t x k
  | 0 => by
      change r81One t = r81PowerRat t x 0
      apply Rational.ext
      · apply Subtype.ext
        simp [r81One, r81PowerRat, JInt.lit, JInt.wrap]
      · apply Subtype.ext
        simp [r81One, r81PowerRat, JInt.lit, JInt.wrap]
  | k + 1 => by
      rw [r81MonoidPow, r81MonoidPowPowerRat t x k]
      apply Rational.ext
      · apply Subtype.ext
        simp only [r81MulOp, r81PowerRat, JInt.wrap,
          JuliaLean.base.int.mul, JuliaLean.Proofs.base.int.mul_int_val]
        rw [JuliaLean.Proofs.base.int.wrapInt_mul_left, Int.pow_succ]
      · apply Subtype.ext
        simp only [r81MulOp, r81PowerRat, JInt.wrap,
          JuliaLean.base.int.mul, JuliaLean.Proofs.base.int.mul_int_val]
        rw [JuliaLean.Proofs.base.int.wrapInt_mul_left, Int.pow_succ]

private theorem r81IntNatAbsPow (x : Int) :
    ∀ k : Nat, (x ^ k).natAbs = x.natAbs ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ, Int.natAbs_mul, r81IntNatAbsPow x k, Nat.pow_succ]

private theorem r81PowerRatValues (t : IntTy) (x : Rat t) (k : Nat)
    (hnum : IntegerParameters.fits (.bits t) (x.num.val ^ k))
    (hden : IntegerParameters.fits (.bits t) (x.den.val ^ k)) :
    (r81PowerRat t x k).num.val = x.num.val ^ k ∧
      (r81PowerRat t x k).den.val = x.den.val ^ k := by
  have hnum' : t.min ≤ x.num.val ^ k ∧ x.num.val ^ k ≤ t.max := by
    simpa [IntegerParameters.fits] using hnum
  have hden' : t.min ≤ x.den.val ^ k ∧ x.den.val ^ k ≤ t.max := by
    simpa [IntegerParameters.fits] using hden
  constructor
  · change wrapInt t (x.num.val ^ k) = x.num.val ^ k
    exact wrapInt_of_inRange t _ hnum'
  · change wrapInt t (x.den.val ^ k) = x.den.val ^ k
    exact wrapInt_of_inRange t _ hden'

private theorem r81DgBitsCoprime {t s : IntTy} (u : JInt t) (v : JInt s)
    (hcop : Nat.Coprime u.val.natAbs v.val.natAbs) :
    JuliaLean.Proofs.base.rational.DivGcdCtorLemmas.dgBits u v = .ok (u, v) := by
  change JuliaLean.Proofs.base.rational.DivGcdCtorLemmas.dgBits u v = .ok (u, v)
  have hcop' : Nat.gcd u.val.natAbs v.val.natAbs = 1 := hcop
  have hG : (Nat.gcd u.val.natAbs v.val.natAbs : Int) = 1 := by
    exact_mod_cast hcop'
  have hg : (Nat.gcd u.val.natAbs v.val.natAbs : Int) ≠ 0 := by
    rw [hG]
    decide
  obtain ⟨a, b, hrun, hau, hbv, _, _, _, _, _, _⟩ :=
    JuliaLean.Proofs.base.rational.DivGcdCtorLemmas.dgBits_spec u v |>.2 hg
  have ha : a.val = u.val := by
    simpa [hG] using hau
  have hb : b.val = v.val := by
    simpa [hG] using hbv
  have ha' : a = u := Subtype.ext ha
  have hb' : b = v := Subtype.ext hb
  rw [ha', hb'] at hrun
  exact hrun

private theorem r81CheckedMulFits (t : IntTy) (a b : JInt t)
    (hfit : t.min ≤ a.val * b.val ∧ a.val * b.val ≤ t.max) :
    JuliaLean.base.checked.checkedMulBits a b =
      .ok (JInt.wrap t (a.val * b.val)) := by
  have h := JuliaLean.Proofs.base.checked.mulExact t a b
  unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at h
  rw [if_pos hfit] at h
  obtain ⟨z, hcall, hval⟩ := h
  have hz : z = JInt.wrap t (a.val * b.val) := by
    apply Subtype.ext
    change z.val = wrapInt t (a.val * b.val)
    rw [hval, wrapInt_of_inRange t _ hfit]
  rw [hcall, hz]

private theorem r81MulPowerExact (t : IntTy) (x : Rat t) (cap : Nat)
    (hfit : ∀ k : Nat, k ≤ cap →
      IntegerParameters.fits (.bits t) (x.num.val ^ k) ∧
      IntegerParameters.fits (.bits t) (x.den.val ^ k))
    (hnorm : Normalized x) (m n : Nat) (hmn : m + n ≤ cap) :
    mulRatRatSource (samePromoteOps (nativeOps t)) (dg (.bits t) (.bits t))
      (r81PowerRat t x m) (r81PowerRat t x n) =
        .ok (r81PowerRat t x (m + n)) := by
  let a := r81PowerRat t x m
  let b := r81PowerRat t x n
  have hm : m ≤ cap := by omega
  have hn : n ≤ cap := by omega
  have hma := r81PowerRatValues t x m (hfit m hm).1 (hfit m hm).2
  have hnb := r81PowerRatValues t x n (hfit n hn).1 (hfit n hn).2
  have hsum := r81PowerRatValues t x (m + n) (hfit (m + n) hmn).1
    (hfit (m + n) hmn).2
  have hcopBase : Nat.Coprime x.num.val.natAbs x.den.val.natAbs := hnorm.2
  have hcop1 : Nat.Coprime (x.num.val.natAbs ^ m) (x.den.val.natAbs ^ n) := by
    exact Nat.Coprime.pow_right n (Nat.Coprime.pow_left m hcopBase)
  have hcop2 : Nat.Coprime (x.den.val.natAbs ^ m) (x.num.val.natAbs ^ n) := by
    exact Nat.Coprime.pow_right n
      (Nat.Coprime.pow_left m hcopBase.symm)
  have hnumAbsA : (x.num.val ^ m).natAbs = x.num.val.natAbs ^ m :=
    r81IntNatAbsPow x.num.val m
  have hdenAbsB : (x.den.val ^ n).natAbs = x.den.val.natAbs ^ n :=
    r81IntNatAbsPow x.den.val n
  have hdenAbsA : (x.den.val ^ m).natAbs = x.den.val.natAbs ^ m :=
    r81IntNatAbsPow x.den.val m
  have hnumAbsB : (x.num.val ^ n).natAbs = x.num.val.natAbs ^ n :=
    r81IntNatAbsPow x.num.val n
  have hcross1 : Nat.Coprime a.num.val.natAbs b.den.val.natAbs := by
    rw [hma.1, hnb.2, hnumAbsA, hdenAbsB]
    exact hcop1
  have hcross2 : Nat.Coprime a.den.val.natAbs b.num.val.natAbs := by
    rw [hma.2, hnb.1, hdenAbsA, hnumAbsB]
    exact hcop2
  have hdg1 : dg (.bits t) (.bits t) a.num b.den = .ok (a.num, b.den) := by
    change JuliaLean.Proofs.base.rational.DivGcdCtorLemmas.dgBits a.num b.den =
      .ok (a.num, b.den)
    exact r81DgBitsCoprime a.num b.den hcross1
  have hdg2 : dg (.bits t) (.bits t) a.den b.num = .ok (a.den, b.num) := by
    change JuliaLean.Proofs.base.rational.DivGcdCtorLemmas.dgBits a.den b.num =
      .ok (a.den, b.num)
    exact r81DgBitsCoprime a.den b.num hcross2
  have hnumProduct : a.num.val * b.num.val = x.num.val ^ (m + n) := by
    rw [hma.1, hnb.1, ← Int.pow_add]
  have hdenProduct : a.den.val * b.den.val = x.den.val ^ (m + n) := by
    rw [hma.2, hnb.2, ← Int.pow_add]
  have hnumFit : t.min ≤ a.num.val * b.num.val ∧
      a.num.val * b.num.val ≤ t.max := by
    rw [hnumProduct]
    simpa [IntegerParameters.fits] using (hfit (m + n) hmn).1
  have hdenFit : t.min ≤ a.den.val * b.den.val ∧
      a.den.val * b.den.val ≤ t.max := by
    rw [hdenProduct]
    simpa [IntegerParameters.fits] using (hfit (m + n) hmn).2
  have hcheckedNum :
      (nativeOps t).checkedMul a.num b.num =
        .ok (r81PowerRat t x (m + n)).num := by
    change JuliaLean.base.checked.checkedMulBits a.num b.num =
      .ok (r81PowerRat t x (m + n)).num
    rw [r81CheckedMulFits t a.num b.num hnumFit]
    congr 1
    apply Subtype.ext
    change wrapInt t (a.num.val * b.num.val) =
      wrapInt t (x.num.val ^ (m + n))
    rw [hnumProduct]
  have hcheckedDen :
      (nativeOps t).checkedMul a.den b.den =
        .ok (r81PowerRat t x (m + n)).den := by
    change JuliaLean.base.checked.checkedMulBits a.den b.den =
      .ok (r81PowerRat t x (m + n)).den
    rw [r81CheckedMulFits t a.den b.den hdenFit]
    congr 1
    apply Subtype.ext
    change wrapInt t (a.den.val * b.den.val) =
      wrapInt t (x.den.val ^ (m + n))
    rw [hdenProduct]
  change mulRatRatSource (samePromoteOps (nativeOps t)) (dg (.bits t) (.bits t))
    a b = .ok (r81PowerRat t x (m + n))
  simp [mulRatRatSource, samePromoteOps, hdg1, hdg2, hcheckedNum, hcheckedDen,
    Bind.bind, Except.bind, Functor.map, Pure.pure, Except.pure]

private theorem r81PowerSquares_checked {T : Type} (mulOp : T → T → T) (one x : T)
    (mul : T → T → Jl T) (cap : Nat)
    (hmul : ∀ a b : Nat, a + b ≤ cap →
      mul (r81MonoidPow mulOp one x a) (r81MonoidPow mulOp one x b) =
        .ok (r81MonoidPow mulOp one x (a + b))) :
    ∀ (k m : Nat), m * 2 ^ k ≤ cap →
      JuliaLean.base.intfuncs.powerSquares mul k
        (r81MonoidPow mulOp one x m) =
          .ok (r81MonoidPow mulOp one x (m * 2 ^ k)) := by
  intro k
  induction k with
  | zero =>
    intro m hm
    simp [JuliaLean.base.intfuncs.powerSquares,
      JuliaLean.base.intfuncs.repeatM, r81MonoidPow, Pure.pure, Except.pure]
  | succ k ih =>
    intro m hm
    have hpowSucc : 2 ≤ 2 ^ (k + 1) := by
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      rw [Nat.pow_succ]
      omega
    have hmulBound : m + m ≤ cap := by
      calc
        m + m = m * 2 := by omega
        _ ≤ m * 2 ^ (k + 1) := Nat.mul_le_mul_left m hpowSucc
        _ ≤ cap := hm
    have hsq : mul (r81MonoidPow mulOp one x m) (r81MonoidPow mulOp one x m) =
        .ok (r81MonoidPow mulOp one x (m * 2)) := by
      have hs := hmul m m hmulBound
      rw [show m + m = m * 2 by omega] at hs
      exact hs
    have hpow : m * 2 ^ (k + 1) = (m * 2) * 2 ^ k := by
      rw [Nat.pow_succ]
      calc
        m * (2 ^ k * 2) = m * (2 * 2 ^ k) := by rw [Nat.mul_comm (2 ^ k) 2]
        _ = (m * 2) * 2 ^ k := by rw [← Nat.mul_assoc]
    have hrestBound : (m * 2) * 2 ^ k ≤ cap := by
      rw [← hpow]
      exact hm
    rw [JuliaLean.base.intfuncs.powerSquares, r81RepeatM_succ]
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hsq]
    change JuliaLean.base.intfuncs.powerSquares mul k
      (r81MonoidPow mulOp one x (m * 2)) =
        .ok (r81MonoidPow mulOp one x (m * 2 ^ (k + 1)))
    rw [ih (m * 2) hrestBound]
    rw [← hpow]

private theorem r81PowerLoop_checked {T E : Type} (eo : JuliaLean.base.intfuncs.IntegerOps E)
    (mulOp : T → T → T) (one x : T) (mul : T → T → Jl T) (cap : Nat)
    (hmul : ∀ a b : Nat, a + b ≤ cap →
      mul (r81MonoidPow mulOp one x a) (r81MonoidPow mulOp one x b) =
        .ok (r81MonoidPow mulOp one x (a + b)))
    (hdecomp : ∀ p : E, 0 < eo.value p →
      let tz := eo.trailingZeros p
      let q := eo.shiftRight p (tz + 1)
      0 ≤ eo.value q ∧ (eo.value p).toNat = 2 ^ tz * (1 + 2 * (eo.value q).toNat)) :
    ∀ (fuel m y : Nat) (p : E), 0 ≤ eo.value p →
      (eo.value p).toNat ≤ fuel →
      y + m * 2 * (eo.value p).toNat ≤ cap →
      JuliaLean.base.intfuncs.powerLoop eo mul fuel
        (r81MonoidPow mulOp one x m) (r81MonoidPow mulOp one x y) p =
          .ok (r81MonoidPow mulOp one x
            (y + m * 2 * (eo.value p).toNat)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m y p hp hfuel hbound
    have hp0 : (eo.value p).toNat = 0 := by omega
    simp [JuliaLean.base.intfuncs.powerLoop, hp0, Pure.pure, Except.pure]
  | succ fuel ih =>
    intro m y p hp hfuel hbound
    unfold JuliaLean.base.intfuncs.powerLoop
    by_cases hle0 : eo.value p ≤ 0
    · simp only [if_pos hle0]
      have hp0 : (eo.value p).toNat = 0 := by omega
      simp [hp0, Pure.pure, Except.pure]
    · simp only [if_neg hle0]
      have hpos : 0 < eo.value p := by omega
      obtain ⟨hq0, hpexp⟩ := hdecomp p hpos
      let tz := eo.trailingZeros p
      let q := eo.shiftRight p (tz + 1)
      have hq_lt : (eo.value q).toNat < (eo.value p).toNat := by
        have hpow : 0 < 2 ^ tz := Nat.two_pow_pos _
        have honele : 1 ≤ 2 ^ tz := by omega
        have hqsmall : (eo.value q).toNat < 1 + 2 * (eo.value q).toNat := by omega
        have hfactor :
            1 + 2 * (eo.value q).toNat ≤
              2 ^ tz * (1 + 2 * (eo.value q).toNat) := by
          calc
            1 + 2 * (eo.value q).toNat =
                1 * (1 + 2 * (eo.value q).toNat) := by simp
            _ ≤ 2 ^ tz * (1 + 2 * (eo.value q).toNat) :=
              Nat.mul_le_mul_right _ honele
        change (eo.value p).toNat =
          2 ^ tz * (1 + 2 * (eo.value q).toNat) at hpexp
        rw [hpexp]
        omega
      have hpow : 2 ^ (tz + 1) = 2 ^ tz * 2 := by rw [Nat.pow_succ]
      have hfactor : 2 ^ tz ≤ 2 ^ tz * (1 + 2 * (eo.value q).toNat) := by
        calc
          2 ^ tz = 2 ^ tz * 1 := by simp
          _ ≤ 2 ^ tz * (1 + 2 * (eo.value q).toNat) :=
            Nat.mul_le_mul_left _ (by omega)
      have hbase : m * 2 * 2 ^ tz ≤ m * 2 * (eo.value p).toNat := by
        rw [hpexp]
        exact Nat.mul_le_mul_left _ hfactor
      have hpowmul : m * 2 ^ (tz + 1) = m * 2 * 2 ^ tz := by
        rw [Nat.pow_succ]
        calc
          m * (2 ^ tz * 2) = m * (2 * 2 ^ tz) := by
            rw [Nat.mul_comm (2 ^ tz) 2]
          _ = m * 2 * 2 ^ tz := by rw [Nat.mul_assoc]
      have hsqBound : m * 2 ^ (tz + 1) ≤ cap := by
        rw [hpowmul]
        omega
      have hsq := r81PowerSquares_checked mulOp one x mul cap hmul
        (tz + 1) m hsqBound
      have hmulYBound : y + m * 2 ^ (tz + 1) ≤ cap := by
        have hsquare : m * 2 ^ (tz + 1) ≤ m * 2 * (eo.value p).toNat := by
          rw [hpowmul, hpexp]
          exact Nat.mul_le_mul_left _ hfactor
        omega
      have hmulY := hmul y (m * 2 ^ (tz + 1)) hmulYBound
      have hnewY :
          y + m * 2 ^ (tz + 1) +
              (m * 2 ^ (tz + 1)) * 2 * (eo.value q).toNat =
            y + m * 2 * (eo.value p).toNat := by
        have hdist :
            m * 2 * (2 ^ tz * (1 + 2 * (eo.value q).toNat)) =
              m * 2 * 2 ^ tz + m * 2 * (2 ^ tz * (2 * (eo.value q).toNat)) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
        rw [hpowmul, hpexp, hdist]
        simp only [Nat.mul_assoc]
        omega
      have hqbound : y + m * 2 ^ (tz + 1) +
          (m * 2 ^ (tz + 1)) * 2 * (eo.value q).toNat ≤ cap := by
        rw [hnewY]
        exact hbound
      have hqfuel : (eo.value q).toNat ≤ fuel := by omega
      change (do
        let xx ← JuliaLean.base.intfuncs.powerSquares mul (tz + 1)
          (r81MonoidPow mulOp one x m)
        let yy ← mul (r81MonoidPow mulOp one x y) xx
        JuliaLean.base.intfuncs.powerLoop eo mul fuel xx yy q) =
          .ok (r81MonoidPow mulOp one x (y + m * 2 * (eo.value p).toNat))
      simp only [Bind.bind, Except.bind.eq_def, hsq, hmulY]
      rw [ih (m * 2 ^ (tz + 1))
        (y + m * 2 ^ (tz + 1)) q hq0 hqfuel hqbound]
      rw [hnewY]

private theorem r81PowerBySquaring_checked {T E : Type}
    (eo : JuliaLean.base.intfuncs.IntegerOps E) (mulOp : T → T → T)
    (one x : T) (mul : T → T → Jl T) (cap : Nat) (hcap2 : 2 ≤ cap)
    (hmul : ∀ a b : Nat, a + b ≤ cap →
      mul (r81MonoidPow mulOp one x a) (r81MonoidPow mulOp one x b) =
        .ok (r81MonoidPow mulOp one x (a + b)))
    (honeL : ∀ a : T, mulOp one a = a)
    (honeR : ∀ a : T, mulOp a one = a)
    (oneFn : T → T) (hone : oneFn x = one)
    (convertOther : T → Jl T) (neg : T → Jl T) (isone : T → Bool)
    (throwDomerr : T → E → Jl T)
    (hdecomp : ∀ p : E, 0 < eo.value p →
      let tz := eo.trailingZeros p
      let q := eo.shiftRight p (tz + 1)
      0 ≤ eo.value q ∧ (eo.value p).toNat = 2 ^ tz * (1 + 2 * (eo.value q).toNat))
    (p : E) (hp : 0 ≤ eo.value p) (hpNat : (eo.value p).toNat ≤ cap) :
    JuliaLean.base.intfuncs.powerBySquaring eo mul true (fun z => .ok z)
      convertOther (fun z => .ok z) id oneFn neg isone mul true x p throwDomerr =
      .ok (r81MonoidPow mulOp one x (eo.value p).toNat) := by
  have hsq : mul x x = .ok (r81MonoidPow mulOp one x 2) := by
    have h := hmul 1 1 (by omega)
    simpa [r81MonoidPow, honeL] using h
  unfold JuliaLean.base.intfuncs.powerBySquaring
  rw [hsq]
  simp only [Bind.bind, Except.bind.eq_def, if_true]
  by_cases hp1 : eo.value p = 1
  · simp [hp1, r81MonoidPow, honeL, Pure.pure, Except.pure]
  · rw [if_neg hp1]
    by_cases hp0 : eo.value p = 0
    · simp [hp0, r81MonoidPow, hone, Pure.pure, Except.pure]
    · rw [if_neg hp0]
      by_cases hp2 : eo.value p = 2
      · simp [hp2, r81MonoidPow, honeL, Pure.pure, Except.pure]
      · rw [if_neg hp2, if_neg (by omega : ¬ eo.value p < 0)]
        have hpos : 0 < eo.value p := by omega
        obtain ⟨hq0, hpexp⟩ := hdecomp p hpos
        let tz := eo.trailingZeros p
        let q := eo.shiftRight p (tz + 1)
        change (eo.value p).toNat =
          2 ^ tz * (1 + 2 * (eo.value q).toNat) at hpexp
        change 0 ≤ eo.value q at hq0
        have hqNat : (eo.value q).natAbs = (eo.value q).toNat := by omega
        have honeFactor : 1 ≤ 1 + 2 * (eo.value q).toNat := by omega
        have hpowerBase : 2 ^ tz ≤
            2 ^ tz * (1 + 2 * (eo.value q).toNat) := by
          calc
            2 ^ tz = 2 ^ tz * 1 := by simp
            _ ≤ 2 ^ tz * (1 + 2 * (eo.value q).toNat) :=
              Nat.mul_le_mul_left _ honeFactor
        have hsum :
            2 ^ tz + 2 ^ tz * 2 * (eo.value q).toNat =
              2 ^ tz * (1 + 2 * (eo.value q).toNat) := by
          calc
            2 ^ tz + 2 ^ tz * 2 * (eo.value q).toNat =
                2 ^ tz + 2 ^ tz * (2 * (eo.value q).toNat) := by
                  rw [Nat.mul_assoc]
            _ = 2 ^ tz * (1 + 2 * (eo.value q).toNat) := by
                  rw [Nat.mul_add, Nat.mul_one]
        have hfinal := hsum.trans hpexp.symm
        have hloopBound :
            2 ^ tz + 2 ^ tz * 2 * (eo.value q).toNat ≤ (eo.value p).toNat := by
          rw [hfinal]
          exact Nat.le_refl _
        have hloopBoundCap := Nat.le_trans hloopBound hpNat
        have hloop := r81PowerLoop_checked eo mulOp one x mul cap hmul hdecomp
          (eo.value q).toNat (2 ^ tz) (2 ^ tz) q hq0
          (Nat.le_refl _) hloopBoundCap
        have hloop' :
            JuliaLean.base.intfuncs.powerLoop eo mul
              (eo.value (eo.shiftRight p (eo.trailingZeros p + 1))).natAbs
              (r81MonoidPow mulOp one x (2 ^ eo.trailingZeros p))
              (r81MonoidPow mulOp one x (2 ^ eo.trailingZeros p))
              (eo.shiftRight p (eo.trailingZeros p + 1)) =
                .ok (r81MonoidPow mulOp one x (eo.value p).toNat) := by
          simpa [q, tz, hqNat, hfinal] using hloop
        by_cases htz : tz + 1 > 1
        · rw [if_pos htz]
          simp only [Pure.pure, Except.pure]
          have htzPos : 0 < tz := by omega
          have htzPow : 2 * 2 ^ (tz - 1) = 2 ^ tz := by
            cases htzCase : tz with
            | zero =>
              have : False := by simpa [htzCase] using htzPos
              exact False.elim this
            | succ k => simp [htzCase, Nat.pow_succ, Nat.mul_comm]
          have hpowerBound : 2 * 2 ^ (tz - 1) ≤ (eo.value p).toNat := by
            rw [htzPow, hpexp]
            exact hpowerBase
          have hpowerBoundCap := Nat.le_trans hpowerBound hpNat
          have hps := r81PowerSquares_checked mulOp one x mul cap hmul
            (tz - 1) 2 hpowerBoundCap
          have htzEq : eo.trailingZeros p = tz := rfl
          have hstep :
              eo.trailingZeros p + 1 - 1 - 1 = tz - 1 := by
            rw [htzEq]
            omega
          rw [hstep]
          simp only [hps, htzPow, Bind.bind, Except.bind.eq_def]
          rw [hloop']
        · rw [if_neg htz]
          simp only [Pure.pure, Except.pure]
          have htz0 : tz = 0 := by omega
          have hstep : eo.trailingZeros p + 1 - 1 - 1 = 0 := by omega
          rw [hstep]
          have hps0 :
              JuliaLean.base.intfuncs.powerSquares mul 0 x =
                .ok (r81MonoidPow mulOp one x (2 ^ tz)) := by
            rw [htz0]
            simp [JuliaLean.base.intfuncs.powerSquares,
              JuliaLean.base.intfuncs.repeatM, r81MonoidPow, honeL,
              Pure.pure, Except.pure]
          simp only [hps0, Bind.bind, Except.bind.eq_def]
          simpa [tz, htz0, r81MonoidPow, honeL] using hloop'

private theorem r81PowerRatCanonical (t : IntTy) (x : Rat t) (k : Nat)
    (hnorm : Normalized x)
    (hnum : IntegerParameters.fits (.bits t) (x.num.val ^ k))
    (hden : IntegerParameters.fits (.bits t) (x.den.val ^ k)) :
    Canonical (.bits t) (r81PowerRat t x k) := by
  have hvalues := r81PowerRatValues t x k hnum hden
  have hcopBase : Nat.Coprime x.num.val.natAbs x.den.val.natAbs := hnorm.2
  have hcopPow : Nat.Coprime (x.num.val.natAbs ^ k) (x.den.val.natAbs ^ k) := by
    exact Nat.Coprime.pow_right k (Nat.Coprime.pow_left k hcopBase)
  change 0 ≤ (r81PowerRat t x k).den.val ∧
    Nat.gcd (r81PowerRat t x k).num.val.natAbs
      (r81PowerRat t x k).den.val.natAbs = 1
  constructor
  · rw [hvalues.2]
    exact Int.pow_nonneg hnorm.1
  · rw [hvalues.1, hvalues.2, r81IntNatAbsPow x.num.val k,
      r81IntNatAbsPow x.den.val k]
    exact hcopPow

private theorem r81PowerRatRepresents (t : IntTy) (x : Rat t) (k : Nat)
    (hnorm : Normalized x)
    (hnum : IntegerParameters.fits (.bits t) (x.num.val ^ k))
    (hden : IntegerParameters.fits (.bits t) (x.den.val ^ k)) :
    Represents (.bits t) (r81PowerRat t x k) (x.num.val ^ k) (x.den.val ^ k) := by
  have hvalues := r81PowerRatValues t x k hnum hden
  refine ⟨r81PowerRatCanonical t x k hnorm hnum hden, ?_, ?_, ?_⟩
  · change (r81PowerRat t x k).num.val * x.den.val ^ k =
      x.num.val ^ k * (r81PowerRat t x k).den.val
    rw [hvalues.1, hvalues.2]
  · intro hd
    cases k with
    | zero =>
        change 0 < (r81PowerRat t x 0).den.val
        rw [hvalues.2]
        simp
    | succ k =>
        have hbase : 0 < x.den.val := by
          by_cases hz : x.den.val = 0
          · have hzero : x.den.val ^ (k + 1) = 0 := by
              rw [hz, Int.pow_succ]
              simp
            exact False.elim (hd hzero)
          · have hnonneg : 0 ≤ x.den.val := hnorm.1
            omega
        change 0 < (r81PowerRat t x (k + 1)).den.val
        rw [hvalues.2]
        exact Int.pow_pos hbase
  · intro hd
    constructor
    · change (r81PowerRat t x k).den.val = 0
      rw [hvalues.2, hd]
    · change intSign (r81PowerRat t x k).num.val =
        intSign (x.num.val ^ k)
      rw [hvalues.1]

private theorem r81OneRat_eq (t : IntTy) (x : Rat t) :
    oneRat t x = r81One t := by
  have hconvert (t : IntTy) :
      JuliaLean.base.int.convert t (JInt.lit .i64 1) = .ok (JInt.lit t 1) := by
    cases t <;>
      simp [JuliaLean.base.int.convert, JInt.convert, JInt.lit, JInt.wrap,
        wrapInt, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] <;> omega
  have hrun : oneRatRun t x = .ok (r81One t) := by
    simp [oneRatRun, r81One, JuliaLean.base.number.oneValue,
      JuliaLean.base.number.oneType, JuliaLean.base.rational.rationalIntAsSource,
      hconvert, Bind.bind, Except.bind, Functor.map, Except.map,
      Pure.pure, Except.pure]
  unfold oneRat
  exact JuliaLean.Proofs.base.int.okOf_eq hrun

end Layer6

end JuliaLean.Proofs.base.rational
