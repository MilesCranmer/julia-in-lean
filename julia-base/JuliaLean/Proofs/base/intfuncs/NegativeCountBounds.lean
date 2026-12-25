import JuliaLean.Proofs.base.intfuncs

namespace JuliaLean.Proofs.base.intfuncs.holdRestated

open JuliaLean JuliaLean.base.intfuncs
open JuliaLean.Derived.Topic4.Group12 (decimalRepeatFixed decimalRepeatSucc)

private def negativeRank (n : Int) : Nat :=
  if n = 0 then 0 else if n = 1 then 1 else if n = -1 then 2 else (n.natAbs - 1).log2 + 3

private theorem negativeRank_decreases (base n : Int) (hb : 2 ≤ base) (hn : n ≠ 0) :
    negativeRank (-(n / base)) < negativeRank n := by
  by_cases h₁ : n = 1
  · have h := Int.ediv_eq_zero_of_lt (show (0 : Int) ≤ 1 by decide) (show 1 < base by omega)
    rw [h₁, h]
    decide
  by_cases hnegone : n = -1
  · have h := Int.ediv_eq_neg_one_of_neg_of_le (show (-1 : Int) < 0 by decide)
      (show -(-1 : Int) ≤ base by omega)
    rw [hnegone, h]
    decide
  have hsize : 1 < n.natAbs := by
    by_cases h : n.natAbs = 1
    · rcases Int.natAbs_eq_iff.mp h with he | he <;> omega
    · have := Int.natAbs_pos.mpr hn
      omega
  rw [show negativeRank n = (n.natAbs - 1).log2 + 3 by simp only [negativeRank, hn, h₁, hnegone, ite_false]]
  let q := -(n / base)
  change negativeRank q < (n.natAbs - 1).log2 + 3
  by_cases hq₀ : q = 0
  · simp [negativeRank, hq₀]
  by_cases hq₁ : q = 1
  · rw [show negativeRank q = 1 by rw [hq₁]; decide]
    omega
  by_cases hqnegone : q = -1
  · rw [show negativeRank q = 2 by rw [hqnegone]; decide]
    omega
  have hqsize : 1 < q.natAbs := by
    by_cases h : q.natAbs = 1
    · rcases Int.natAbs_eq_iff.mp h with he | he <;> omega
    · have := Int.natAbs_pos.mpr hq₀
      omega
  have habs : q.natAbs ≤ n.natAbs / 2 + 1 := by
    have hbase : 2 ≤ base.natAbs := by omega
    have h := Nat.div_le_div_left (a := n.natAbs) hbase (by decide : 0 < 2)
    change (-(n / base)).natAbs ≤ _
    rw [Int.natAbs_neg, Int.natAbs_ediv]
    split <;> omega
  have hbound : q.natAbs - 1 ≤ (n.natAbs - 1) / 2 := by
    by_cases h : n.natAbs % 2 = 0
    · have hbase : 2 ≤ base.natAbs := by omega
      by_cases h₂ : base.natAbs = 2
      · have hb' : base = 2 := by omega
        have hdiv : (2 : Int) ∣ n := by
          rw [Int.dvd_iff_emod_eq_zero]
          omega
        rw [show q.natAbs = (n / base).natAbs from Int.natAbs_neg _, hb',
          Int.natAbs_ediv_of_dvd hdiv]
        change n.natAbs / 2 - 1 ≤ _
        omega
      · have h₃ : 3 ≤ base.natAbs := by omega
        have hdiv := Nat.div_le_div_left (a := n.natAbs) h₃ (by decide : 0 < 3)
        change (-(n / base)).natAbs - 1 ≤ _
        rw [Int.natAbs_neg, Int.natAbs_ediv]
        split <;> omega
    · omega
  have hp := Nat.lt_log2_self (n := n.natAbs - 1)
  rw [Nat.pow_succ] at hp
  have hx : q.natAbs - 1 < 2 ^ (n.natAbs - 1).log2 := by omega
  have hl := (Nat.log2_lt (by omega : q.natAbs - 1 ≠ 0)).mpr hx
  simp only [negativeRank, hq₀, hq₁, hqnegone, ite_false]
  omega

private def negativeCountStep (cld : Int → Jl Int) (s : Int × JInt64) : Jl (Int × JInt64) := do
  if s.1 = 0 then pure s else
    pure (← cld s.1, JuliaLean.base.int.add s.2 (JuliaLean.base.int.lit .i64 1))

set_option maxRecDepth 8192 in
private theorem negativeCountLoop_nonnegative (cld : Int → Jl Int) (good : Int → Prop)
    (hcld : ∀ n q, good n → n ≠ 0 → cld n = .ok q → good q ∧ negativeRank q < negativeRank n)
    (fuel : Nat)
    (n : Int) (d : JInt64) (hn : 0 ≤ d.val)
    (hg : good n)
    (hbudget : d.val + (negativeRank n : Int) ≤ 9223372036854775807)
    (out : Int × JInt64) (hrun : repeatM fuel (negativeCountStep cld) (n, d) = .ok out) :
    0 ≤ out.2.val := by
  induction fuel generalizing n d with
  | zero =>
    change Except.ok (n, d) = Except.ok out at hrun
    rw [← Except.ok.inj hrun]
    exact hn
  | succ fuel ih =>
    by_cases hz : n = 0
    · have hstep : negativeCountStep cld (n, d) = .ok (n, d) := if_pos hz
      rw [decimalRepeatFixed _ _ hstep] at hrun
      rw [← Except.ok.inj hrun]
      exact hn
    · rw [decimalRepeatSucc] at hrun
      simp only [negativeCountStep, hz, ite_false] at hrun
      cases hc : cld n with
      | error e => simp [hc, Bind.bind, Except.bind] at hrun
      | ok q =>
        let e := JuliaLean.base.int.add d (JuliaLean.base.int.lit .i64 1)
        obtain ⟨hq, hr⟩ := hcld n q hg hz hc
        have he : e.val = d.val + 1 := by
          change (JuliaLean.base.int.add_int d (JuliaLean.base.int.lit .i64 1)).val = _
          rw [JuliaLean.Proofs.base.int.add_int_val, show (JuliaLean.base.int.lit .i64 1).val = 1 from rfl]
          apply wrapInt_of_inRange
          change (-9223372036854775808 : Int) ≤ d.val + 1 ∧ d.val + 1 ≤ 9223372036854775807
          omega
        simp only [hc, Bind.bind, Except.bind, Pure.pure, Except.pure] at hrun
        exact ih q e (by omega) hq (by omega) hrun

private theorem negativeCount_nonnegative
    (cld : Int → Jl Int) (good : Int → Prop)
    (hcld : ∀ n q, good n → n ≠ 0 → cld n = .ok q → good q ∧ negativeRank q < negativeRank n)
    (n : Int) (bits : Nat) (hn : n.natAbs < 2 ^ bits)
    (hg : good n)
    (hbits : (bits : Int) + 4 ≤ 9223372036854775807)
    (d : JInt64) (hd : 0 ≤ d.val ∧ d.val ≤ 1)
    (out : JInt64) (hrun : ((repeatM (2 * n.natAbs + 3) (negativeCountStep cld) (n, d)).map Prod.snd) =
      .ok out) : 0 ≤ out.val := by
  have hbnd : negativeRank n ≤ bits + 3 := by
    unfold negativeRank
    split <;> try omega
    split <;> try omega
    split <;> try omega
    by_cases hz : n.natAbs - 1 = 0
    · rw [hz]; omega
    · have hs := (Nat.log2_lt hz).mpr (show n.natAbs - 1 < 2 ^ bits by omega)
      omega
  cases h : repeatM (2 * n.natAbs + 3) (negativeCountStep cld) (n, d) with
  | error e => simp [h, Except.map] at hrun
  | ok p =>
    have he : p.2 = out := by
      simpa only [h, Except.map, Except.ok.injEq] using hrun
    rw [← he]
    exact negativeCountLoop_nonnegative cld good hcld _ n d hd.1 hg (by omega) p h

open approvedLayer3.Concrete (bigNegative bigCeiling) in
private theorem bigCeiling_negative_base (n base : Int) (hb : 2 ≤ base) :
    bigCeiling n (-base) = .ok (-(n / base)) := by
  have hb₀ : 0 < base := by omega
  simp only [bigCeiling, JuliaLean.base.div.div_Integer_Up, bigOps, Int.neg_eq_zero,
    show base ≠ 0 by omega, ite_false, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Int.tdiv_neg, Int.neg_mul_neg, show ¬ 0 < -base by omega, decide_false,
    decide_eq_false_iff_not, Int.ediv_eq_tdiv, Int.sign_eq_one_of_pos hb₀]
  have hmul : n.tdiv base * base = n ↔ base ∣ n := by
    rw [Int.tdiv_mul_self, Int.dvd_iff_tmod_eq_zero]
    omega
  change Except.ok (-n.tdiv base + (if (decide (¬ 0 < n) &&
    decide ((-n.tdiv base) * (-base) ≠ n)) = true then 1 else 0)) = _
  simp only [Int.neg_mul_neg, ne_eq, hmul]
  by_cases h : 0 ≤ n
  · rcases Int.lt_or_eq_of_le h with hp | hz
    · simp [h, hp]
    · subst n
      simp
  · by_cases hd : base ∣ n <;> simp [h, hd, show ¬ 0 < n by omega] <;> omega

open approvedLayer3.Concrete (bigNegative bigCeiling bigFloor) in
theorem bigNegative_nonnegative (n base : Int) (hn : BigIntRepresentable n) (hb : base < -1)
    (count : JInt64) (hrun : bigNegative n base = .ok count) : 0 ≤ count.val := by
  obtain ⟨limbs, hlimbs, hmag⟩ := hn
  have hbase : 2 ≤ -base := by omega
  have hc (x q : Int) (hq : bigCeiling x base = .ok q) : q = -(x / (-base)) := by
    have h := bigCeiling_negative_base x (-base) hbase
    rw [Int.neg_neg, hq] at h
    exact Except.ok.inj h
  have h' : (repeatM (2 * n.natAbs + 3) (negativeCountStep (fun x => bigCeiling x base))
      (n, JuliaLean.base.int.lit .i64 0)).map Prod.snd = .ok count := hrun
  apply negativeCount_nonnegative _ (fun _ => True) _ n (64 * limbs) hmag trivial
    (by omega) _ (by decide) count h'
  intro x q _ hx hq
  exact ⟨trivial, hc x q hq ▸ negativeRank_decreases (-base) x hbase hx⟩

open approvedLayer3.Concrete (bigXor bigFloor bigFldmod bigCeiling) in
theorem bigFldmod_positive (n base : Int) (hb : 0 < base) :
    bigFldmod n base = .ok (n / base, n % base) := by
  have hsign : (bigXor n base < 0) ↔ n < 0 := by
    cases n <;> cases base <;> simp [bigXor] at hb ⊢ <;> omega
  have hfloor : bigFloor n base = .ok (n / base) := by
    simp only [bigFloor, JuliaLean.base.div.div_Integer_Down, bigOps, Int.ne_of_gt hb,
      ite_false, Bind.bind, Except.bind, Pure.pure, Except.pure, hsign, Int.ediv_eq_tdiv,
      Int.sign_eq_one_of_pos hb]
    have hmul : n.tdiv base * base = n ↔ base ∣ n := by
      rw [Int.tdiv_mul_self, Int.dvd_iff_tmod_eq_zero]
      omega
    change Except.ok (n.tdiv base - (if (decide (n < 0) &&
      decide (n.tdiv base * base ≠ n)) = true then 1 else 0)) = _
    simp only [ne_eq, hmul]
    by_cases h : n < 0 <;> by_cases hd : base ∣ n <;> simp [h, hd, show 0 ≤ n ↔ ¬ n < 0 by omega]
  simp only [bigFldmod, JuliaLean.base.div.divrem_Integer_Directed,
    show ¬ (JuliaLean.base.div.DirectedMode.Down = .ToZero) by decide,
    ite_false, ite_true, hfloor, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hm := Int.emod_add_mul_ediv n base
  rw [Int.mul_comm base] at hm
  change Except.ok (n / base, n - n / base * base) = _
  rw [show n - n / base * base = n % base by omega]

open JuliaLean.Proofs.base.int (lit_of_fits widen_promote_left widen_promote_right) in
open JuliaLean.Proofs.base.div (BitIntegerDivisionCorrect_proven roundedIntegerQuotient) in
private theorem nativeCeiling_negative_base (t : IntTy) (n : Int) (base : JInt64) (hb : base.val < -1) :
    approvedLayer2.Concrete.quotient t.toSigned .i64 true false n base.val =
      .ok (-((JuliaLean.base.int.lit t.toSigned n).val / (-base.val))) := by
  have hs : t.toSigned.signed = IntTy.i64.signed := by cases t <;> decide
  let x := JuliaLean.base.int.lit t.toSigned n
  let a := (JuliaLean.base.int.promoteSameSign x base).1
  let b := (JuliaLean.base.int.promoteSameSign x base).2
  have ha : a.val = x.val := widen_promote_left hs x
  have hb' : b.val = base.val := widen_promote_right hs base
  have hbase : JuliaLean.base.int.lit .i64 base.val = base := by
    apply Subtype.ext
    exact lit_of_fits base.property
  unfold approvedLayer2.Concrete.quotient
  rw [hbase, if_pos hs]
  change (JuliaLean.base.div.divBitIntegerMode a b .Up).map Subtype.val = _
  obtain ⟨q, hq, hv⟩ := (BitIntegerDivisionCorrect_proven _ a b .Up).2 (by
    change ¬ (b.val = 0 ∨ (_ ∧ a.val = _ ∧ b.val = -1))
    rw [hb']
    omega)
  rw [hq]
  change Except.ok q.val = _
  apply congrArg Except.ok
  rw [hv, ha, hb']
  simp only [roundedIntegerQuotient, show base.val ≠ 0 by omega, ite_false]
  have h := Int.neg_fdiv_neg x.val (-base.val)
  rw [Int.neg_neg, Int.fdiv_eq_ediv_of_nonneg _ (show 0 ≤ -base.val by omega)] at h
  rw [h]

set_option maxRecDepth 16384 in
theorem nativeNegative_nonnegative {t : IntTy} (x : JInt t) (base : JInt64) (hb : base.val < -1)
    (count : JInt64) (hrun : ndigitsNegativeBits approvedLayer2.Concrete.digitCallees x base = .ok count) :
    0 ≤ count.val := by
  let s := t.toSigned
  let cap := -s.min
  let cld := fun n => approvedLayer2.Concrete.quotient s .i64 true false n base.val
  have hmin : s.min = -cap := by simp only [cap, Int.neg_neg]
  have hmax : s.max = cap - 1 := by cases t <;> decide
  have hcap : 3 ≤ cap := by cases t <;> decide
  have hcapmax : cap < (2 : Int)^128 := by cases t <;> decide
  let good := fun n : Int => -cap ≤ n ∧ n ≤ cap
  have finish (n : Int) (d : JInt64) (hg : good n) (hd : 0 ≤ d.val ∧ d.val ≤ 1)
      (hr : (repeatM (2 * n.natAbs + 3) (negativeCountStep cld) (n, d)).map Prod.snd = .ok count) :
      0 ≤ count.val := by
    apply negativeCount_nonnegative cld good _ n 128 (by dsimp only [good] at hg; omega) hg
      (by decide) d hd count hr
    intro n q hn hnz hq
    let m := (JuliaLean.base.int.lit s n).val
    have hq' : q = -(m / (-base.val)) := by
      have e := nativeCeiling_negative_base t n base hb
      change cld n = _ at e
      rw [hq] at e
      exact Except.ok.inj e
    have ⟨hm, habs, hne⟩ : negativeRank m = negativeRank n ∧ m.natAbs = n.natAbs ∧ m ≠ 0 := by
      by_cases h : n = cap
      · have he : (JuliaLean.base.int.lit s cap).val = -cap := by cases t <;> decide
        have hval : m = -cap := by dsimp only [m]; rw [h]; exact he
        refine ⟨?_, by rw [hval, h, Int.natAbs_neg], by rw [hval]; omega⟩
        simp only [h, hval, Int.natAbs_neg, negativeRank,
          show cap ≠ 0 by omega, show cap ≠ 1 by omega, show cap ≠ -1 by omega,
          show -cap ≠ 0 by omega, show -cap ≠ 1 by omega, show -cap ≠ -1 by omega, ite_false]
      · have hv : m = n := JuliaLean.Proofs.base.int.lit_of_fits
          ⟨by rw [hmin]; exact hn.1, by rw [hmax]; have := hn.2; omega⟩
        exact ⟨congrArg negativeRank hv, congrArg Int.natAbs hv, fun he => hnz (hv ▸ he)⟩
    have hqabs : q.natAbs ≤ n.natAbs / 2 + 1 := by
      have hbase : 2 ≤ (-base.val).natAbs := by omega
      have hl := Nat.div_le_div_left (a := m.natAbs) hbase (by decide : 0 < 2)
      rw [hq', Int.natAbs_neg, Int.natAbs_ediv, ← habs]
      split <;> omega
    refine ⟨?_, ?_⟩
    · dsimp only [good] at hn ⊢
      omega
    · rw [← hm, hq']
      exact negativeRank_decreases (-base.val) m (by omega) hne
  unfold ndigitsNegativeBits ndigitsNegative at hrun
  cases hs : t.signed
  · simp only [hs, Bool.not_false, ite_true, Bind.bind, Except.bind] at hrun
    cases hf : approvedLayer2.Concrete.digitCallees.quotient t .i64 false true x.val
        (JuliaLean.base.int.neg base).val with
    | error e => simp only [hf, Except.map, reduceCtorEq] at hrun
    | ok q =>
      simp only [hf, Except.map, Pure.pure, Except.pure] at hrun
      let y := JuliaLean.base.int.signed (JuliaLean.base.int.lit t q)
      let d := JuliaLean.base.int.lit .i64 (if x.val = 0 then 0 else 1)
      have hg : good (-y.val) := by
        have hlow : -cap ≤ y.val := hmin ▸ y.property.1
        have hhigh : y.val ≤ cap - 1 := hmax ▸ y.property.2
        dsimp only [good]
        omega
      exact finish (-y.val) d hg (by dsimp only [d]; split <;> decide) hrun
  · simp only [hs, Bool.not_true, Bool.false_eq_true, ite_false, Bind.bind, Except.bind,
      Pure.pure, Except.pure] at hrun
    have ht : t.toSigned = t := by cases t <;> simp_all [IntTy.signed, IntTy.toSigned]
    have hg : good x.val := by
      have hlow : -cap ≤ x.val := ((congrArg IntTy.min ht).symm.trans hmin) ▸ x.property.1
      have hhigh : x.val ≤ cap - 1 := ((congrArg IntTy.max ht).symm.trans hmax) ▸ x.property.2
      dsimp only [good]
      omega
    exact finish x.val (JuliaLean.base.int.lit .i64 0) hg (by decide) hrun

end JuliaLean.Proofs.base.intfuncs.holdRestated
