import JuliaLean.Proofs.base.intfuncs.NativeBitFacts

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean JuliaLean.base.intfuncs
open JuliaLean.base.intfuncs.Models2Group16

private def batchBinaryStep {W : Type} {t : IntTy} (s : JInt t × JInt t × JInt64) :
    JuliaLean.base.io.M W (Sum (JInt t) (JInt t × JInt t × JInt64)) := do
  let (a, b, za) := s
  if a.val = 0 then pure (.inl b) else
    let a := JuliaLean.base.int.shr_Int a za
    let (absd, diff) := if t.signed then
        absdiff_Signed JuliaLean.base.int.sub JuliaLean.base.int.abs a b
      else absdiff_Unsigned maxBits minBits JuliaLean.base.int.sub a b
    pure (.inr (absd, minBits a b, JuliaLean.base.int.trailing_zeros diff))

private theorem batch_binary_step_eq {W : Type} (t : IntTy) :
    (fun (s : JInt t × JInt t × JInt64) => do
      let (a, b, za) := s
      if JuliaLean.base.operators.notEqual JuliaLean.base.int.eq Bool.not a
          (JuliaLean.base.int.lit .i64 0) then
        let a := JuliaLean.base.int.shr_Int a za
        let (absd, diff) := if t.signed then
            absdiff_Signed JuliaLean.base.int.sub JuliaLean.base.int.abs a b
          else absdiff_Unsigned maxBits minBits JuliaLean.base.int.sub a b
        let za := JuliaLean.base.int.trailing_zeros diff
        let b := minBits a b
        pure (.inr (absd, b, za))
      else pure (.inl b)) = (batchBinaryStep (W := W) (t := t)) := by
  funext s world
  rcases s with ⟨a, b, za⟩
  by_cases ha : a.val = 0 <;>
    simp [batchBinaryStep, JuliaLean.base.operators.notEqual,
      JuliaLean.Proofs.base.int.eq_eq,
      show (JuliaLean.base.int.lit .i64 0).val = 0 from rfl, ha]

private theorem batch_binary_loop_bridge {W : Type} (t : IntTy) (w : W) :
    ∀ (n : Nat) (a b : JInt t) (za : Nat), 0 ≤ a.val → 0 < b.val →
      b.val % 2 = 1 →
      (a.val ≠ 0 → za ≤ 128 ∧ (2 : Int) ^ za ∣ a.val ∧
        ¬ (2 : Int) ^ (za + 1) ∣ a.val) → a.val + b.val < n →
      JuliaLean.base.io.whileLoop batchBinaryStep
        (a, b, JuliaLean.base.int.lit .i64 (za : Int)) w =
        some (.ok (binaryGcdLoop n a b za, w)) := by
  intro n
  induction n with
  | zero => intro a b za ha hb _ _ hn; omega
  | succ n ih =>
    intro a b za ha hb hbo hz hn
    by_cases ha0 : a.val = 0
    · rw [JuliaLean.base.io.whileLoop.eq_def]
      simp [batchBinaryStep, binaryGcdLoop, ha0]
    obtain ⟨hz128, hdvd, hndvd⟩ := hz ha0
    have hpz : (0 : Int) < 2 ^ za := Int.pow_pos (by decide)
    have ha1v := opusBinGcd.shr_val a za hz128
    generalize ha1 : JuliaLean.base.int.shr_Int a
      (JuliaLean.base.int.lit .i64 (za : Int)) = a1 at ha1v
    have hdec : a.val = 2 ^ za * a1.val := by
      rw [ha1v]
      exact (Int.mul_ediv_cancel' hdvd).symm
    have ha1pos : 0 < a1.val := by
      rcases Int.lt_trichotomy a1.val 0 with h | h | h
      · have := Int.mul_lt_mul_of_pos_left h hpz
        simp at this
        omega
      · rw [h] at hdec
        simp at hdec
        omega
      · exact h
    have ha1odd : a1.val % 2 = 1 := by
      have hh : ¬ (2 : Int) ∣ a1.val := by
        intro ⟨c, hc⟩
        apply hndvd
        exact ⟨c, by rw [hdec, hc, Int.pow_succ, Int.mul_assoc]⟩
      omega
    have ha1le : a1.val ≤ a.val := by
      rw [hdec]
      have hpow : 1 ≤ (2 : Int) ^ za := hpz
      have hh := Int.mul_le_mul_of_nonneg_right hpow (Int.le_of_lt ha1pos)
      simpa using hh
    obtain ⟨absd, d, hpair, habs, hdabs⟩ : ∃ absd d : JInt t,
        (if t.signed then absdiff_Signed JuliaLean.base.int.sub JuliaLean.base.int.abs a1 b
          else absdiff_Unsigned maxBits minBits JuliaLean.base.int.sub a1 b) = (absd, d) ∧
        absd.val = ((a1.val - b.val).natAbs : Int) ∧
          (d.val.natAbs : Int) = ((a1.val - b.val).natAbs : Int) := by
      cases hs : t.signed
      · have h := absDifferenceExact_proven.1 t a1 b hs
        refine ⟨(absdiff_Unsigned maxBits minBits JuliaLean.base.int.sub a1 b).1,
          (absdiff_Unsigned maxBits minBits JuliaLean.base.int.sub a1 b).2,
          ?_, h.1, by rw [h.2]; omega⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
      · have hsm := opusBinGcd.signed_min t hs
        have hfit1 : t.min ≤ a1.val - b.val ∧ a1.val - b.val ≤ t.max := by
          have := a1.property
          have := b.property
          constructor <;> omega
        have hfit2 : t.min ≤ ((a1.val - b.val).natAbs : Int) ∧
            ((a1.val - b.val).natAbs : Int) ≤ t.max := by
          have := a1.property
          have := b.property
          constructor <;> omega
        have h := absDifferenceExact_proven.2.1 t a1 b hs hfit1 hfit2
        refine ⟨(absdiff_Signed JuliaLean.base.int.sub JuliaLean.base.int.abs a1 b).1,
          (absdiff_Signed JuliaLean.base.int.sub JuliaLean.base.int.abs a1 b).2,
          ?_, h.1, by rw [h.2]⟩
        simp only [↓reduceIte]
    have hnext : JuliaLean.base.io.whileLoop batchBinaryStep
        (a, b, JuliaLean.base.int.lit .i64 (za : Int)) w =
        JuliaLean.base.io.whileLoop batchBinaryStep
          (absd, minBits a1 b, JuliaLean.base.int.lit .i64
            ((JuliaLean.base.int.cttz_int d).val.toNat : Int)) w := by
      conv => lhs; rw [JuliaLean.base.io.whileLoop.eq_def]
      simp only [batchBinaryStep, ha0, ↓reduceIte, ha1, hpair, io_pure,
        (batch_power_trailing d).1, bitsOps_trailingZeros_eq]
    have hold : binaryGcdLoop (n + 1) a b za =
        binaryGcdLoop n absd (minBits a1 b) (JuliaLean.base.int.cttz_int d).val.toNat := by
      simp only [binaryGcdLoop, ha0, ↓reduceIte, ha1, hpair]
    rw [hnext, hold]
    have hmin := opusBinGcd.minBits_val a1 b
    apply ih absd (minBits a1 b) (JuliaLean.base.int.cttz_int d).val.toNat
      (by rw [habs]; omega) (by rw [hmin]; omega) (by rw [hmin]; omega)
    · intro habs0
      have hd0 : d.val ≠ 0 := by
        intro h
        rw [h] at hdabs
        rw [habs] at habs0
        omega
      obtain ⟨h1, h2, h3⟩ := opusBinGcd.cttz_spec d hd0
      have hbits := opusBinGcd.bits_le_128 t
      refine ⟨by omega, ?_, ?_⟩
      · rw [habs, ← hdabs]
        exact Int.dvd_natAbs.mpr h2
      · rw [habs, ← hdabs]
        intro h
        exact h3 (Int.dvd_natAbs.mp h)
    · rw [habs, hmin]
      omega

private theorem batch_binary_success {W : Type} (w : W) (t : IntTy) (ain bin : JInt t)
    (ha0 : ain.val ≠ 0) (hb0 : bin.val ≠ 0)
    (hmin : t.signed = true → ain.val ≠ t.min) :
    ∃ result, JuliaLean.base.intfuncs.Models2Group16.binaryGcd ain bin w =
        some (.ok (result, w)) ∧
      result.val = (Nat.gcd ain.val.natAbs bin.val.natAbs : Int) := by
  have h128 := opusBinGcd.bits_le_128 t
  obtain ⟨za128, zadvd, zandvd⟩ := opusBinGcd.cttz_spec ain ha0
  obtain ⟨zb128, zbdvd, zbndvd⟩ := opusBinGcd.cttz_spec bin hb0
  generalize hza : (JuliaLean.base.int.cttz_int ain).val.toNat = za at za128 zadvd zandvd
  generalize hzb : (JuliaLean.base.int.cttz_int bin).val.toNat = zb at zb128 zbdvd zbndvd
  obtain ⟨hBabs, hBodd, _⟩ := opusBinGcd.odd_part bin.val zb zbdvd zbndvd
  have haval : (JuliaLean.base.int.abs ain).val = (ain.val.natAbs : Int) := by
    rw [JuliaLean.Proofs.base.int.abs_val, if_neg (fun h => hmin h.1 h.2)]
  have hshr := opusBinGcd.shr_val bin zb (by omega)
  generalize hb0' : JuliaLean.base.int.shr_Int bin
    (JuliaLean.base.int.lit .i64 (zb : Int)) = b0 at hshr
  have hbval : (JuliaLean.base.int.abs b0).val = ((bin.val / 2 ^ zb).natAbs : Int) := by
    rw [JuliaLean.Proofs.base.int.abs_val, hshr]
    rw [if_neg]
    intro h
    have hh := opusBinGcd.min_even t h.1
    have : (bin.val / 2 ^ zb) % 2 = 0 := by rw [h.2]; exact hh
    omega
  have hloop := batch_binary_loop_bridge t w
    (ain.val.natAbs + bin.val.natAbs + 1) (JuliaLean.base.int.abs ain)
    (JuliaLean.base.int.abs b0) za (by rw [haval]; omega) (by rw [hbval]; omega)
    (by rw [hbval]; omega)
    (by
      intro _
      refine ⟨by omega, ?_, ?_⟩
      · rw [haval]
        exact Int.dvd_natAbs.mpr zadvd
      · rw [haval]
        intro h
        exact zandvd (Int.dvd_natAbs.mp h))
    (by
      rw [haval, hbval]
      have hh : (bin.val / 2 ^ zb).natAbs ≤ bin.val.natAbs := by
        rw [hBabs]
        exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      push_cast
      omega)
  have hca : JuliaLean.base.int.trailing_zeros ain = JuliaLean.base.int.lit .i64 (za : Int) := by
    simpa only [bitsOps_trailingZeros_eq, hza] using (batch_power_trailing ain).1
  have hcb : JuliaLean.base.int.trailing_zeros bin = JuliaLean.base.int.lit .i64 (zb : Int) := by
    simpa only [bitsOps_trailingZeros_eq, hzb] using (batch_power_trailing bin).1
  have hck : minBits (JuliaLean.base.int.lit .i64 (za : Int))
      (JuliaLean.base.int.lit .i64 (zb : Int)) =
      JuliaLean.base.int.lit .i64 ((min za zb : Nat) : Int) := by
    apply Subtype.ext
    rw [opusBinGcd.minBits_val, opusBinGcd.lit_i64_nat za (by omega),
      opusBinGcd.lit_i64_nat zb (by omega), opusBinGcd.lit_i64_nat _ (by omega)]
    omega
  refine ⟨JuliaLean.base.intfuncs.binaryGcd ain bin hb0 hmin, ?_,
    (opusBinGcd.binaryGcd_spec t ain bin hb0 hmin ha0).1⟩
  unfold JuliaLean.base.intfuncs.Models2Group16.binaryGcd
  rw [batch_binary_step_eq, hca, hcb]
  simp only [hck, hb0', io_bind, hloop, io_pure]
  unfold JuliaLean.base.intfuncs.binaryGcd
  simp only [hza, hzb, hb0']

private def batchBinaryRegular {t : IntTy} (s : JInt t × JInt t × JInt64) : Prop :=
  0 < s.1.val ∧ s.2.1.val = 0 ∧ 0 ≤ s.2.2.val ∧ s.2.2.val ≤ 128 ∧
    (2 : Int) ^ s.2.2.val.toNat ∣ s.1.val ∧
    ¬ (2 : Int) ^ (s.2.2.val.toNat + 1) ∣ s.1.val

private theorem batch_binary_absdiff_zero {t : IntTy} (a b : JInt t)
    (ha : 0 < a.val) (hb : b.val = 0) :
    (if t.signed then absdiff_Signed JuliaLean.base.int.sub JuliaLean.base.int.abs a b
      else absdiff_Unsigned maxBits minBits JuliaLean.base.int.sub a b) = (a, a) := by
  cases hs : t.signed
  · have h := absDifferenceExact_proven.1 t a b hs
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply Prod.ext
    · apply Subtype.ext
      rw [h.1, hb]
      change ((a.val - 0).natAbs : Int) = a.val
      omega
    · apply Subtype.ext
      rw [h.2, hb]
      change ((a.val - 0).natAbs : Int) = a.val
      omega
  · have hfit1 : t.min ≤ a.val - b.val ∧ a.val - b.val ≤ t.max := by
      have := a.property
      omega
    have hfit2 : t.min ≤ ((a.val - b.val).natAbs : Int) ∧
        ((a.val - b.val).natAbs : Int) ≤ t.max := by
      have := a.property
      omega
    have h := absDifferenceExact_proven.2.1 t a b hs hfit1 hfit2
    simp only [↓reduceIte]
    apply Prod.ext
    · apply Subtype.ext
      rw [h.1, hb]
      change ((a.val - 0).natAbs : Int) = a.val
      omega
    · apply Subtype.ext
      rw [h.2, hb]
      change a.val - 0 = a.val
      omega

private theorem batch_binary_regular_step {W : Type} {t : IntTy}
    (s : JInt t × JInt t × JInt64) (w : W) (hs : batchBinaryRegular s) :
    ∃ next, batchBinaryStep s w = some (.ok (.inr next, w)) ∧ batchBinaryRegular next := by
  rcases s with ⟨a, b, count⟩
  rcases hs with ⟨ha, hb, hc0, hc128, hdvd, hndvd⟩
  dsimp only at ha hb hc0 hc128 hdvd hndvd
  let z := count.val.toNat
  have hz : z ≤ 128 := by dsimp [z]; omega
  have hc : count = JuliaLean.base.int.lit .i64 (z : Int) := by
    apply Subtype.ext
    rw [batch_power_lit _ (by omega), Int.toNat_of_nonneg hc0]
  let a1 := JuliaLean.base.int.shr_Int a count
  have ha1v : a1.val = a.val / (2 : Int) ^ z := by
    dsimp only [a1]
    rw [hc]
    exact opusBinGcd.shr_val a z hz
  have hpz : (0 : Int) < 2 ^ z := Int.pow_pos (by decide)
  have hdec : a.val = 2 ^ z * a1.val := by
    rw [ha1v]
    exact (Int.mul_ediv_cancel' hdvd).symm
  have ha1 : 0 < a1.val := by
    rcases Int.lt_trichotomy a1.val 0 with h | h | h
    · have hh := Int.mul_lt_mul_of_pos_left h hpz
      simp at hh
      omega
    · rw [h] at hdec
      simp at hdec
      omega
    · exact h
  have hpair := batch_binary_absdiff_zero a1 b ha1 hb
  have hshift : JuliaLean.base.int.shr_Int a count = a1 := rfl
  have hmin : (minBits a1 b).val = 0 := by
    rw [opusBinGcd.minBits_val, hb]
    omega
  obtain ⟨hct, hct128⟩ := batch_power_trailing a1
  have hcv : (JuliaLean.base.int.trailing_zeros a1).val =
      ((bitsOps t).trailingZeros a1 : Int) := by
    rw [hct, batch_power_lit _ (by omega)]
  have hcs := opusBinGcd.cttz_spec a1 (by omega)
  refine ⟨(a1, minBits a1 b, JuliaLean.base.int.trailing_zeros a1), ?_, ?_⟩
  · simp only [batchBinaryStep, show ¬ a.val = 0 by omega, ↓reduceIte,
      hshift, hpair, io_pure]
  · refine ⟨ha1, hmin, ?_, ?_, ?_, ?_⟩
    · rw [hcv]
      omega
    · rw [hcv]
      omega
    · simpa only [hcv, Int.toNat_natCast, bitsOps_trailingZeros_eq] using hcs.2.1
    · simpa only [hcv, Int.toNat_natCast, bitsOps_trailingZeros_eq] using hcs.2.2

private theorem batch_binary_exception_first {W : Type} (t : IntTy)
    (ht : t.signed = true) (w : W) :
    batchBinaryStep (JuliaLean.base.int.lit t 1, JuliaLean.base.int.lit t (-1),
      JuliaLean.base.int.lit .i64 0) w =
      some (.ok (.inr (JuliaLean.base.int.lit t 2, JuliaLean.base.int.lit t (-1),
        JuliaLean.base.int.lit .i64 1), w)) := by
  cases t <;> simp only [IntTy.signed, Bool.false_eq_true] at ht
  all_goals rfl

private theorem batch_binary_exception_fixed {W : Type} (t : IntTy)
    (ht : t.signed = true) (w : W) :
    batchBinaryStep (JuliaLean.base.int.lit t 2, JuliaLean.base.int.lit t (-1),
      JuliaLean.base.int.lit .i64 1) w =
      some (.ok (.inr (JuliaLean.base.int.lit t 2, JuliaLean.base.int.lit t (-1),
        JuliaLean.base.int.lit .i64 1), w)) := by
  cases t <;> simp only [IntTy.signed, Bool.false_eq_true] at ht
  all_goals rfl

private def batchBinaryNoExit {t : IntTy} (s : JInt t × JInt t × JInt64) : Prop :=
  batchBinaryRegular s ∨ (t.signed = true ∧
    (s = (JuliaLean.base.int.lit t 1, JuliaLean.base.int.lit t (-1),
      JuliaLean.base.int.lit .i64 0) ∨
     s = (JuliaLean.base.int.lit t 2, JuliaLean.base.int.lit t (-1),
      JuliaLean.base.int.lit .i64 1)))

private theorem batch_binary_never {W : Type} {t : IntTy}
    (s : JInt t × JInt t × JInt64) (w : W) (hs : batchBinaryNoExit s) :
    JuliaLean.base.io.whileLoop batchBinaryStep s w = none := by
  have hstep : ∀ (state : JInt t × JInt t × JInt64) (world : W),
      batchBinaryNoExit state →
      match batchBinaryStep state world with
      | none => True
      | some (.error _) => False
      | some (.ok (.inl _, _)) => False
      | some (.ok (.inr next, _)) => batchBinaryNoExit next := by
    intro state world hstate
    rcases hstate with hreg | ⟨ht, hsmall⟩
    · obtain ⟨next, hrun, hnext⟩ := batch_binary_regular_step state world hreg
      rw [hrun]
      exact Or.inl hnext
    · rcases hsmall with heq | heq
      · subst state
        rw [batch_binary_exception_first t ht world]
        exact Or.inr ⟨ht, Or.inr rfl⟩
      · subst state
        rw [batch_binary_exception_fixed t ht world]
        exact Or.inr ⟨ht, Or.inr rfl⟩
  cases hrun : JuliaLean.base.io.whileLoop batchBinaryStep s w with
  | none => rfl
  | some out =>
    have hfalse := ioWhileLoop_invariant batchBinaryStep
      (fun state (_ : W) => batchBinaryNoExit state) (fun _ => False)
      (by
        intro state world present
        have next := hstep state world present
        cases ran : batchBinaryStep state world with
        | none => trivial
        | some out =>
            rw [ran] at next
            cases out with
            | error error => exact next
            | ok pair =>
                rcases pair with ⟨value, state'⟩
                cases value <;> exact next)
      s w out hrun hs
    exact False.elim hfalse

private theorem batch_binary_zero_initial (t : IntTy) :
    JuliaLean.base.int.abs (JuliaLean.base.int.shr_Int (JuliaLean.base.int.lit t 0)
      (JuliaLean.base.int.trailing_zeros (JuliaLean.base.int.lit t 0))) =
      JuliaLean.base.int.lit t 0 := by
  obtain ⟨hc, hbound⟩ := batch_power_trailing (JuliaLean.base.int.lit t 0)
  have hshift : (JuliaLean.base.int.shr_Int (JuliaLean.base.int.lit t 0)
      (JuliaLean.base.int.trailing_zeros (JuliaLean.base.int.lit t 0))).val = 0 := by
    rw [hc, opusBinGcd.shr_val _ _ hbound, (opusGcdx.lit01 t).1, Int.zero_ediv]
  apply Subtype.ext
  rw [JuliaLean.Proofs.base.int.abs_val, hshift, (opusGcdx.lit01 t).1]
  rw [if_neg]
  · rfl
  · intro h
    have hm := opusGcdx.min_neg t h.1
    omega

private theorem batch_binary_initial_regular {t : IntTy} (a : JInt t)
    (ha : a.val ≠ 0) (hmin : t.signed = true → a.val ≠ t.min) :
    batchBinaryRegular (JuliaLean.base.int.abs a, JuliaLean.base.int.lit t 0,
      JuliaLean.base.int.trailing_zeros a) := by
  obtain ⟨hc, hbound⟩ := batch_power_trailing a
  have hcv : (JuliaLean.base.int.trailing_zeros a).val =
      ((bitsOps t).trailingZeros a : Int) := by
    rw [hc, batch_power_lit _ (by omega)]
  have hav : (JuliaLean.base.int.abs a).val = (a.val.natAbs : Int) := by
    rw [JuliaLean.Proofs.base.int.abs_val, if_neg (fun h => hmin h.1 h.2)]
  obtain ⟨_, hdvd, hndvd⟩ := opusBinGcd.cttz_spec a ha
  refine ⟨by rw [hav]; omega, (opusGcdx.lit01 t).1, ?_, ?_, ?_, ?_⟩
  · rw [hcv]
    omega
  · rw [hcv]
    omega
  · rw [hav, hcv, Int.toNat_natCast, bitsOps_trailingZeros_eq]
    exact Int.dvd_natAbs.mpr hdvd
  · rw [hav, hcv, Int.toNat_natCast, bitsOps_trailingZeros_eq]
    intro h
    exact hndvd (Int.dvd_natAbs.mp h)

private theorem batch_binary_min_first {W : Type} (t : IntTy) (a : JInt t)
    (ht : t.signed = true) (ha : a.val = t.min) (w : W) :
    batchBinaryStep (JuliaLean.base.int.abs a, JuliaLean.base.int.lit t 0,
      JuliaLean.base.int.trailing_zeros a) w =
      some (.ok (.inr (JuliaLean.base.int.lit t 1, JuliaLean.base.int.lit t (-1),
        JuliaLean.base.int.lit .i64 0), w)) := by
  have hmin := opusGcdx.min_neg t ht
  have ha0 : a.val ≠ 0 := by omega
  have hm : t.min = -(2 : Int) ^ (t.bits - 1) := by
    cases t <;> simp_all [IntTy.min, IntTy.signed, IntTy.bits]
  let z := (JuliaLean.base.int.cttz_int a).val.toNat
  obtain ⟨hzlt, _, hzndvd⟩ := opusBinGcd.cttz_spec a ha0
  change z < t.bits at hzlt
  change ¬ (2 : Int) ^ (z + 1) ∣ a.val at hzndvd
  have hz : z = t.bits - 1 := by
    by_cases h : z = t.bits - 1
    · exact h
    · exfalso
      have hle : z + 1 ≤ t.bits - 1 := by omega
      apply hzndvd
      refine ⟨-(2 : Int) ^ (t.bits - 1 - (z + 1)), ?_⟩
      rw [ha, hm, Int.mul_neg, ← Int.pow_add,
        show z + 1 + (t.bits - 1 - (z + 1)) = t.bits - 1 by omega]
  have habs : JuliaLean.base.int.abs a = a := by
    apply Subtype.ext
    rw [JuliaLean.Proofs.base.int.abs_val, if_pos ⟨ht, ha⟩]
    exact ha.symm
  have hcount : JuliaLean.base.int.trailing_zeros a = JuliaLean.base.int.lit .i64 (z : Int) :=
    (batch_power_trailing a).1
  have hminus : (JuliaLean.base.int.lit t (-1)).val = -1 := by
    apply wrapInt_of_inRange
    omega
  have hshift : JuliaLean.base.int.shr_Int (JuliaLean.base.int.abs a)
      (JuliaLean.base.int.trailing_zeros a) = JuliaLean.base.int.lit t (-1) := by
    apply Subtype.ext
    rw [hminus, habs, hcount, opusBinGcd.shr_val _ _ (by have := opusBinGcd.bits_le_128 t; omega),
      ha, hm, hz]
    have hp : (0 : Int) < 2 ^ (t.bits - 1) := Int.pow_pos (by decide)
    rw [← Int.neg_one_mul ((2 : Int) ^ (t.bits - 1)), Int.mul_ediv_cancel _ (by omega)]
  unfold batchBinaryStep
  dsimp only
  rw [if_neg (by rw [habs]; exact ha0), hshift]
  cases t <;> simp only [IntTy.signed, Bool.false_eq_true] at ht
  all_goals rfl

private theorem batch_binary_zero_right {W : Type} (w : W) (t : IntTy) (a : JInt t)
    (ha : a.val ≠ 0) :
    JuliaLean.base.intfuncs.Models2Group16.binaryGcd a
      (JuliaLean.base.int.lit t 0) w = none := by
  have hloop : JuliaLean.base.io.whileLoop batchBinaryStep
      (JuliaLean.base.int.abs a, JuliaLean.base.int.lit t 0,
        JuliaLean.base.int.trailing_zeros a) w = none := by
    by_cases hbad : t.signed = true ∧ a.val = t.min
    · conv => lhs; rw [JuliaLean.base.io.whileLoop.eq_def]
      rw [batch_binary_min_first t a hbad.1 hbad.2 w]
      exact batch_binary_never _ w (Or.inr ⟨hbad.1, Or.inl rfl⟩)
    · apply batch_binary_never
      exact Or.inl (batch_binary_initial_regular a ha (fun hs he => hbad ⟨hs, he⟩))
  unfold JuliaLean.base.intfuncs.Models2Group16.binaryGcd
  rw [batch_binary_step_eq, batch_binary_zero_initial]
  rw [io_bind, hloop]

end JuliaLean.Proofs.base.intfuncs.Models2Group16

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean JuliaLean.Reasonable JuliaLean.base.intfuncs
open JuliaLean.base.intfuncs.Models2Group16

def BinaryGcdInternalInvariantReasonable : Prop :=
  (∀ (World : Type) (t : IntTy) (a b : JInt t) (world : World),
    ReasonableJInt a → ReasonableJInt b →
    a.val ≠ 0 → b.val ≠ 0 → (t.signed = true → a.val ≠ t.min) →
    ∃ result, binaryGcd a b world = some (.ok (result, world)) ∧
      result.val = (Nat.gcd a.val.natAbs b.val.natAbs : Int)) ∧
  (∀ (World : Type) (t : IntTy) (a : JInt t) (world : World),
    ReasonableJInt a →
    a.val ≠ 0 → binaryGcd a (JuliaLean.base.int.lit t 0) world = none)

theorem BinaryGcdInternalInvariantReasonable_weaken :
    BinaryGcdInternalInvariant → BinaryGcdInternalInvariantReasonable := by
  intro h
  apply And.intro
  · intro World t a b world _ _
    apply h.1
  · intro World t a world _
    apply h.2

theorem BinaryGcdInternalInvariantReasonable_proven :
    BinaryGcdInternalInvariantReasonable := by
  apply And.intro
  · intro World t a b world _ _ ha hb hmin
    exact batch_binary_success world t a b ha hb hmin
  · intro World t a world _ ha
    exact batch_binary_zero_right world t a ha

theorem BinaryGcdInternalInvariant_proven : BinaryGcdInternalInvariant := by
  apply And.intro
  · intro World t a b world ha hb hmin
    exact batch_binary_success world t a b ha hb hmin
  · intro World t a world ha
    exact batch_binary_zero_right world t a ha

end JuliaLean.Proofs.base.intfuncs.Models2Group16
