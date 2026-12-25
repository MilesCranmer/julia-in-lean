import JuliaLean.Proofs.base.rational.ReasonableTiers

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.rational.Models1Group20
open JuliaLean.base.abstractarray (ArrayError liftJulia)
open JuliaLean.Proofs.base.int
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas

private theorem rational_native_convert_self {t : IntTy} (x : JInt t) :
    JuliaLean.base.int.convert t x = .ok x := by
  unfold JuliaLean.base.int.convert
  rw [convert_of_fits x.property]

private theorem rational_native_wrap_self {t : IntTy} (x : JInt t) :
    JInt.wrap t x.val = x := by
  apply Subtype.ext
  exact wrapInt_of_inRange t x.val x.property

private theorem rational_native_same_sign_wrap {s t : IntTy}
    (x : JInt s) (y : JInt t) :
    JuliaLean.base.int.promoteSameSign x y =
      (JInt.wrap (s.promote t) x.val, JInt.wrap (s.promote t) y.val) := by
  rfl

private theorem rational_native_converted_return {t : IntTy}
    (run : Jl (JInt t)) (name : String) :
    (do let q ← run; JInt.convert name t q.val) = run := by
  cases run with
  | error error => rfl
  | ok q => exact convert_of_fits q.property

private theorem rational_native_divByUnsigned_result {t : IntTy}
    (x : JInt t) (run : Jl (JInt t.toUnsigned)) :
    (do let g ← run; JuliaLean.base.intfuncs.divByUnsigned t x g) =
      JuliaLean.Proofs.base.rational.Layer3.divideByUnsigned x run := by
  cases run with
  | error error => rfl
  | ok g =>
    cases t <;>
      simp only [JuliaLean.Proofs.base.rational.Layer3.divideByUnsigned, IntTy.signed,
        Bool.false_eq_true, ite_false, ite_true, bind, Except.bind]
    all_goals first
      | exact (rational_native_converted_return
          (JuliaLean.base.intfuncs.divByUnsigned _ x g) _).symm
      | have hq : JuliaLean.base.intfuncs.divByUnsigned _ x g =
            JuliaLean.Proofs.base.rational.Layer3.unsignedDivide x g := by
          change base.int.divSame x g =
            base.int.divSame (JInt.wrap _ x.val) (JInt.wrap _ g.val)
          rw [rational_native_wrap_self x]
          exact congrArg (base.int.divSame x) (rational_native_wrap_self g).symm
        rw [hq]
        exact (rational_native_converted_return _ _).symm

private theorem rational_native_iszero {t : IntTy} (x : JInt t) :
    JuliaLean.base.intfuncs.bitsIszeroCall x = .ok (decide (x.val = 0)) := by
  have hzero : (JuliaLean.base.int.zero x).val = 0 := by
    cases t <;> rfl
  have heq : JuliaLean.base.int.eq x (JuliaLean.base.int.zero x) =
      decide (x.val = (JuliaLean.base.int.zero x).val) := by
    unfold JuliaLean.base.int.eq
    rw [if_pos (show t.signed = t.signed from rfl)]
    exact JuliaLean.Proofs.base.int.eqPromote_eq rfl _ _
  simp [JuliaLean.base.intfuncs.bitsIszeroCall, JuliaLean.base.number.iszero,
    heq, hzero, bind, pure, Except.bind, Except.pure]

local macro "native_same_reduction" t:ident u:ident x:ident y:ident : tactic => `(tactic|
  (let l : JInt $u := base.float.uabs $x
   let r : JInt $u := base.float.uabs $y
   let g := base.intfuncs.gcd_BitInteger l r
   let g' := base.intfuncs.gcd_BitInteger (JInt.wrap $u l.val) (JInt.wrap $u r.val)
   have same : g' = g := by
     dsimp only [g', g]
     rw [rational_native_wrap_self l, rational_native_wrap_self r]
   change (do
     let a ← (do let d ← g; base.intfuncs.divByUnsigned _ $x d)
     let b ← (do let d ← g; base.intfuncs.divByUnsigned _ $y d)
     pure (a, b)) = (do
     let a ← Layer3.divideByUnsigned $x g'
     let b ← Layer3.divideByUnsigned $y g'
     pure (a, b))
   let pair := fun (a b : Jl (JInt $t)) => do
     let av ← a
     let bv ← b
     pure (av, bv)
   exact ((congrArg (fun a => pair a (do let d ← g; base.intfuncs.divByUnsigned _ $y d))
       (rational_native_divByUnsigned_result $x g)).trans
       (congrArg (pair (Layer3.divideByUnsigned $x g))
         (rational_native_divByUnsigned_result $y g))).trans
       (congrArg (fun run => pair
         (Layer3.divideByUnsigned $x run) (Layer3.divideByUnsigned $y run)) same.symm)))

private theorem rational_native_divgcd_bits {t : IntTy} (x y : JInt t) :
    divgcdBits x y = dgBits x y := by
  cases t with
  | i8 => native_same_reduction IntTy.i8 IntTy.u8 x y
  | i16 => native_same_reduction IntTy.i16 IntTy.u16 x y
  | i32 => native_same_reduction IntTy.i32 IntTy.u32 x y
  | i64 => native_same_reduction IntTy.i64 IntTy.u64 x y
  | i128 => native_same_reduction IntTy.i128 IntTy.u128 x y
  | u8 => native_same_reduction IntTy.u8 IntTy.u8 x y
  | u16 => native_same_reduction IntTy.u16 IntTy.u16 x y
  | u32 => native_same_reduction IntTy.u32 IntTy.u32 x y
  | u64 => native_same_reduction IntTy.u64 IntTy.u64 x y
  | u128 => native_same_reduction IntTy.u128 IntTy.u128 x y

theorem rational_native_signbit {t : IntTy} (x : JInt t) :
    JuliaLean.base.int.signbit x = decide (x.val < 0) := by
  cases hs : t.signed with
  | false =>
      simp only [JuliaLean.base.int.signbit, hs, Bool.false_eq_true, ite_false]
      change false = decide (x.val < 0)
      have hx := nonneg_of_unsigned hs x
      have hn : ¬ x.val < 0 := by omega
      simp only [hn, decide_false]
  | true =>
      simp only [JuliaLean.base.int.signbit, hs, ite_true]
      change JuliaLean.base.int.lt x (JInt.lit .i64 0) = decide (x.val < 0)
      rw [JuliaLean.Proofs.base.int.lt_eq]
      rfl

private theorem rational_native_unsigned_not_negative {t : IntTy}
    (h : t.signed = false) (x : JInt t) : ¬ x.val < 0 := by
  have hx := nonneg_of_unsigned h x
  omega

private theorem rational_native_unsigned_uabs {t : IntTy}
    (x : JInt t) (h : t.signed = false) :
    JuliaLean.base.float.uabs x = JInt.wrap t.toUnsigned x.val := by
  cases t <;> simp only [IntTy.signed, Bool.true_eq_false] at h
  all_goals exact (rational_native_wrap_self x).symm

private theorem rational_native_nonzero_constructor {t : IntTy} (num den : JInt t)
    (h : ¬ (num.val = 0 ∧ den.val = 0)) :
    rationalSameBitsSource num den =
      (do
        let (a, b) ← dgBits num den
        checkedDenTypeSource (JInt t) (jintOps t) a b) := by
  have hstep : rationalSameBitsSource num den = rationalConstructNonzero num den := by
    by_cases hn : num.val = 0 <;> by_cases hd : den.val = 0 <;>
      simp [rationalSameBitsSource, rational_native_iszero, hn, hd, h,
        bind, pure, Except.bind, Except.pure] at *
  rw [hstep]
  cases t <;>
    simp only [rationalConstructNonzero, IntTy.signed, Bool.not_true, Bool.not_false,
      Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
  all_goals
    try simp only [rational_native_iszero, rational_native_signbit]
    try
      have hn := rational_native_unsigned_not_negative rfl num
      have hd := rational_native_unsigned_not_negative rfl den
      simp only [hn, hd, decide_false, Bool.xor_false, Bool.and_false,
        Bool.false_eq_true, ite_false, bind, Except.bind]
    try rw [rational_native_unsigned_uabs num rfl, rational_native_unsigned_uabs den rfl]
    simp only [IntTy.toUnsigned, rational_native_wrap_self, rational_native_divgcd_bits]
    cases hg : dgBits num den with
    | error error => simp [hg, bind, Except.bind]
    | ok pair =>
      rcases pair with ⟨a, b⟩
      simp [hg, rational_native_convert_self, JuliaLean.base.promotion.promoteSameType,
        JuliaLean.base.intfuncs.promoteSamePair, unsafeRationalTypeSource,
        checkedDenTypeSource, jintOps, rational_native_signbit, checkedNeg,
        rational_native_unsigned_not_negative, bind, pure, Except.bind, Except.pure]
      all_goals exact False.elim ∘ rational_native_unsigned_not_negative rfl b

theorem rational_native_constructor_success {t : IntTy}
    (num den : JInt t) (q : Rat t)
    (hrun : rationalSameBitsSource num den = .ok q) :
    Normalized q ∧ q.num.val * den.val = num.val * q.den.val ∧
      (0 < den.val → 0 < q.den.val) := by
  have hnz : ¬ (num.val = 0 ∧ den.val = 0) := by
    intro ⟨hn, hd⟩
    simp [rationalSameBitsSource, rational_native_iszero, hn, hd,
      throwRationalZeroSource, bind, pure, Except.bind, Except.pure] at hrun
  have hg : (Nat.gcd num.val.natAbs den.val.natAbs : Int) ≠ 0 := by
    intro hz
    have hzNat : Nat.gcd num.val.natAbs den.val.natAbs = 0 := by omega
    obtain ⟨hn, hd⟩ := Nat.gcd_eq_zero_iff.mp hzNat
    exact hnz ⟨Int.natAbs_eq_zero.mp hn, Int.natAbs_eq_zero.mp hd⟩
  obtain ⟨a, b, hab, ha, hb, haAbs, hbAbs, hcop, haMul, hbMul,
      hcross, haSign, hbSign⟩ := (dgBits_spec num den).2 hg
  rw [rational_native_nonzero_constructor num den hnz, hab] at hrun
  simp only [bind, Except.bind] at hrun
  have hcd := checkedDenBits_spec (jintOps t) rfl rfl a b
  by_cases hbNonneg : 0 ≤ b.val
  · rw [hcd.1 hbNonneg] at hrun
    cases hrun
    refine ⟨⟨hbNonneg, hcop⟩, hcross, ?_⟩
    intro hd
    have hbNe : b.val ≠ 0 := by
      intro hbZero
      rw [hbZero, Int.zero_mul] at hbMul
      omega
    change 0 < b.val
    omega
  · have hbNeg : b.val < 0 := by omega
    by_cases hbFits : t.min ≤ -b.val ∧ -b.val ≤ t.max
    · by_cases haFits : t.min ≤ -a.val ∧ -a.val ≤ t.max
      · obtain ⟨q', hq', hpositive, hnum, hden⟩ :=
          hcd.2.1 hbNeg hbFits haFits
        rw [hq'] at hrun
        cases hrun
        refine ⟨?_, ?_, fun _ => hpositive⟩
        · refine ⟨by omega, ?_⟩
          simpa only [hnum, hden, Int.natAbs_neg] using hcop
        · rw [hnum, hden, Int.neg_mul, Int.mul_neg, hcross]
      · obtain ⟨message, herror⟩ := hcd.2.2 hbNeg (Or.inr haFits)
        rw [hrun] at herror
        cases herror
    · obtain ⟨message, herror⟩ := hcd.2.2 hbNeg (Or.inl hbFits)
      rw [hrun] at herror
      cases herror

private theorem rational_native_sign_negative_iff (a b : Int)
    (h : intSign a = intSign b) : a < 0 ↔ b < 0 := by
  constructor
  · intro ha
    apply Classical.byContradiction
    intro hb
    by_cases hbPos : 0 < b <;> simp [intSign, ha, hb, hbPos] at h
  · intro hb
    apply Classical.byContradiction
    intro ha
    by_cases haPos : 0 < a <;> simp [intSign, ha, hb, haPos] at h

private theorem rational_native_constructor_canonical (target : IntTy)
    (num den : JInt target) :
    NativeRationalCanonicalOutcome target num.val den.val
      (liftJulia (rationalSameBitsSource num den)) := by
  by_cases hz : num.val = 0 ∧ den.val = 0
  · obtain ⟨hn, hd⟩ := hz
    simp [NativeRationalCanonicalOutcome, hn, hd, rationalSameBitsSource, Except.mapError,
      rational_native_iszero, throwRationalZeroSource, liftJulia,
      bind, pure, Except.bind, Except.pure]
  · have hg : (Nat.gcd num.val.natAbs den.val.natAbs : Int) ≠ 0 := by
      intro hzero
      have hzeroNat : Nat.gcd num.val.natAbs den.val.natAbs = 0 := by omega
      obtain ⟨hn, hd⟩ := Nat.gcd_eq_zero_iff.mp hzeroNat
      exact hz ⟨Int.natAbs_eq_zero.mp hn, Int.natAbs_eq_zero.mp hd⟩
    obtain ⟨a, b, hab, ha, hb, haAbs, hbAbs, hcop, haMul, hbMul,
        hcross, haSign, hbSign⟩ := (dgBits_spec num den).2 hg
    let g : Int := Nat.gcd num.val.natAbs den.val.natAbs
    have hg' : g ≠ 0 := hg
    have haDiv : num.val / (Nat.gcd num.val.natAbs den.val.natAbs : Int) = a.val := by
      calc
        num.val / g = (a.val * g) / g :=
          congrArg (fun value : Int => value / g) haMul.symm
        _ = a.val := by simp [hg']
    have hbDiv : den.val / (Nat.gcd num.val.natAbs den.val.natAbs : Int) = b.val := by
      calc
        den.val / g = (b.val * g) / g :=
          congrArg (fun value : Int => value / g) hbMul.symm
        _ = b.val := by simp [hg']
    have hnegative := rational_native_sign_negative_iff b.val den.val hbSign
    rw [rational_native_nonzero_constructor num den hz, hab]
    simp only [bind, Except.bind]
    simp only [NativeRationalCanonicalOutcome, hz, ite_false, haDiv, hbDiv]
    have hcd := checkedDenBits_spec (jintOps target) rfl rfl a b
    by_cases hdNeg : den.val < 0
    · simp only [hdNeg, ite_true]
      have hbNeg : b.val < 0 := hnegative.mpr hdNeg
      by_cases hbFits : target.min ≤ -b.val ∧ -b.val ≤ target.max
      · by_cases haFits : target.min ≤ -a.val ∧ -a.val ≤ target.max
        · obtain ⟨q, hq, hpositive, hnum, hden⟩ :=
            hcd.2.1 hbNeg hbFits haFits
          rw [hq]
          exact ⟨⟨haFits, hbFits⟩, hnum, hden⟩
        · obtain ⟨message, herror⟩ := hcd.2.2 hbNeg (Or.inr haFits)
          rw [herror]
          exact ⟨fun h => haFits h.1, message, rfl⟩
      · obtain ⟨message, herror⟩ := hcd.2.2 hbNeg (Or.inl hbFits)
        rw [herror]
        exact ⟨fun h => hbFits h.2, message, rfl⟩
    · simp only [hdNeg, ite_false]
      have hbNonneg : 0 ≤ b.val := by
        by_cases h : 0 ≤ b.val
        · exact h
        exfalso
        exact hdNeg (hnegative.mp (by omega))
      rw [hcd.1 hbNonneg]
      exact ⟨⟨a.property, b.property⟩, rfl, rfl⟩

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.Models1Group20
open JuliaLean.base.abstractarray (liftJulia)
open JuliaLean.Proofs.base.int
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas

private theorem rational_native_exact_quotient {a g n : Int}
    (hg : g ≠ 0) (h : a * g = n) : n / g = a := by
  calc
    n / g = (a * g) / g := congrArg (fun v : Int => v / g) h.symm
    _ = a := by simp [hg]

private theorem rational_native_fraction_unique (n d m e : Int)
    (hd : 0 < d) (he : 0 < e)
    (hc : Nat.gcd n.natAbs d.natAbs = 1)
    (hk : Nat.gcd m.natAbs e.natAbs = 1)
    (hcross : n * e = m * d) : n = m ∧ d = e := by
  have habs := congrArg Int.natAbs hcross
  simp only [Int.natAbs_mul] at habs
  have hde : d.natAbs ∣ e.natAbs := by
    apply (Nat.Coprime.symm hc).dvd_of_dvd_mul_left
    refine ⟨m.natAbs, ?_⟩
    simpa only [Nat.mul_comm] using habs
  have hed : e.natAbs ∣ d.natAbs := by
    apply (Nat.Coprime.symm hk).dvd_of_dvd_mul_left
    refine ⟨n.natAbs, ?_⟩
    simpa only [Nat.mul_comm] using habs.symm
  have hden := congrArg (fun k : Nat => (k : Int)) (Nat.dvd_antisymm hde hed)
  rw [Int.natAbs_of_nonneg (by omega : 0 ≤ d),
    Int.natAbs_of_nonneg (by omega : 0 ≤ e)] at hden
  have hnum := congrArg (fun v : Int => v / d) hcross
  rw [← hden] at hnum
  have hdne : d ≠ 0 := by omega
  simp only [Int.mul_ediv_cancel _ hdne] at hnum
  exact ⟨hnum, hden⟩

private theorem rational_native_unit_sign (a n : Int)
    (habs : a.natAbs = 1) (hsign : intSign a = intSign n) :
    a = (if n < 0 then -1 else 1) := by
  have hneg := rational_native_sign_negative_iff a n hsign
  cases a with
  | ofNat k =>
      have hk : k = 1 := habs
      subst k
      have hn : ¬ n < 0 := by
        intro h
        have := hneg.mpr h
        exact (by decide : ¬ (Int.ofNat 1 < 0)) this
      rw [if_neg hn]
      rfl
  | negSucc k =>
      have hk : k = 0 := by
        change k + 1 = 1 at habs
        omega
      subst k
      have hn : n < 0 := hneg.mp (by decide)
      rw [if_pos hn]
      rfl

private theorem rational_native_constructor_fraction {t : IntTy}
    (num den : JInt t) (q : Rat t)
    (hrun : rationalSameBitsSource num den = .ok q) :
    ComplexScalarFractionValue q num.val den.val := by
  have hnz : ¬ (num.val = 0 ∧ den.val = 0) := by
    intro ⟨hn, hd⟩
    simp [rationalSameBitsSource, rational_native_iszero, hn, hd,
      throwRationalZeroSource, bind, pure, Except.bind, Except.pure] at hrun
  have hg : (Nat.gcd num.val.natAbs den.val.natAbs : Int) ≠ 0 := by
    intro hz
    have hzNat : Nat.gcd num.val.natAbs den.val.natAbs = 0 := by omega
    obtain ⟨hn, hd⟩ := Nat.gcd_eq_zero_iff.mp hzNat
    exact hnz ⟨Int.natAbs_eq_zero.mp hn, Int.natAbs_eq_zero.mp hd⟩
  obtain ⟨a, b, hab, ha, hb, haAbs, hbAbs, hcop, haMul, hbMul,
      hcross, haSign, hbSign⟩ := (dgBits_spec num den).2 hg
  have haDiv := rational_native_exact_quotient hg haMul
  have hbDiv := rational_native_exact_quotient hg hbMul
  have hcanonical := rational_native_constructor_canonical t num den
  rw [hrun] at hcanonical
  simp only [NativeRationalCanonicalOutcome, hnz, ite_false,
    haDiv, hbDiv, liftJulia] at hcanonical
  obtain ⟨hfit, hnum, hden⟩ := hcanonical
  obtain ⟨hnorm, hratio, _⟩ := rational_native_constructor_success num den q hrun
  have hnotzero : num.val ≠ 0 ∨ den.val ≠ 0 := by
    by_cases hn : num.val = 0
    · exact Or.inr (fun hd => hnz ⟨hn, hd⟩)
    · exact Or.inl hn
  refine ⟨hnotzero, hnorm, ?_, ?_⟩
  · intro hd
    refine ⟨?_, hratio⟩
    by_cases hnegative : den.val < 0
    · have hbnegative :=
        (rational_native_sign_negative_iff b.val den.val hbSign).mpr hnegative
      simp only [hnegative, ite_true] at hden
      omega
    · have hbNonnegative : 0 ≤ b.val := by
        by_cases hb : 0 ≤ b.val
        · exact hb
        exfalso
        exact hnegative
          ((rational_native_sign_negative_iff b.val den.val hbSign).mp (by omega))
      have hbNe : b.val ≠ 0 := by
        intro hz
        rw [hz, Int.zero_mul] at hbMul
        exact hd hbMul.symm
      simp only [hnegative, ite_false] at hden
      omega
  · intro hd
    have hbZero : b.val = 0 := by
      have hbMul : b.val * (Nat.gcd num.val.natAbs den.val.natAbs : Int) = 0 := hbMul.trans hd
      have hq := rational_native_exact_quotient hg hbMul
      simpa only [Int.zero_ediv] using hq.symm
    have haUnit : a.val.natAbs = 1 := by
      simpa only [hbZero, Int.natAbs_zero, Nat.gcd_zero_right] using hcop
    have haUnitSign := rational_native_unit_sign a.val num.val haUnit haSign
    simp only [hd, Int.lt_irrefl, ite_false] at hnum hden
    exact ⟨hden.trans hbZero, hnum.trans haUnitSign⟩

private theorem rational_native_representable_constructor {t : IntTy}
    (num den : JInt t)
    (hrep : ComplexScalarFractionRepresentable t num.val den.val) :
    ∃ q, rationalSameBitsSource num den = .ok q ∧
      ComplexScalarFractionValue q num.val den.val := by
  obtain ⟨w, hw⟩ := hrep
  have hnz : ¬ (num.val = 0 ∧ den.val = 0) := by
    intro ⟨hn, hd⟩
    rcases hw.1 with h | h
    · exact h hn
    · exact h hd
  have hg : (Nat.gcd num.val.natAbs den.val.natAbs : Int) ≠ 0 := by
    intro hz
    have hzNat : Nat.gcd num.val.natAbs den.val.natAbs = 0 := by omega
    obtain ⟨hn, hd⟩ := Nat.gcd_eq_zero_iff.mp hzNat
    exact hnz ⟨Int.natAbs_eq_zero.mp hn, Int.natAbs_eq_zero.mp hd⟩
  obtain ⟨a, b, hab, ha, hb, haAbs, hbAbs, hcop, haMul, hbMul,
      hcross, haSign, hbSign⟩ := (dgBits_spec num den).2 hg
  have hcd := checkedDenBits_spec (jintOps t) rfl rfl a b
  by_cases hbNonnegative : 0 ≤ b.val
  · have hrun : rationalSameBitsSource num den = .ok ⟨a, b⟩ := by
      rw [rational_native_nonzero_constructor num den hnz, hab]
      simpa only [bind, Except.bind] using hcd.1 hbNonnegative
    exact ⟨⟨a, b⟩, hrun, rational_native_constructor_fraction num den ⟨a, b⟩ hrun⟩
  · have hbNegative : b.val < 0 := by omega
    have hdNegative :=
      (rational_native_sign_negative_iff b.val den.val hbSign).mp hbNegative
    have hdne : den.val ≠ 0 := by omega
    obtain ⟨hwPositive, hwCross⟩ := hw.2.2.1 hdne
    have hwReduced : w.num.val * b.val = a.val * w.den.val := by
      let g : Int := Nat.gcd num.val.natAbs den.val.natAbs
      have hmul : (w.num.val * b.val) * g = (a.val * w.den.val) * g := by
        calc
          (w.num.val * b.val) * g = w.num.val * (b.val * g) := by
            rw [Int.mul_assoc]
          _ = w.num.val * den.val := by rw [hbMul]
          _ = num.val * w.den.val := hwCross
          _ = (a.val * g) * w.den.val := by rw [haMul]
          _ = (a.val * w.den.val) * g := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      have h := congrArg (fun v : Int => v / g) hmul
      change g ≠ 0 at hg
      simpa only [Int.mul_ediv_cancel _ hg] using h
    have hcanonicalCross : (-a.val) * w.den.val = w.num.val * (-b.val) := by
      rw [Int.neg_mul, Int.mul_neg, hwReduced]
    have hcanonicalCop : Nat.gcd (-a.val).natAbs (-b.val).natAbs = 1 := by
      simpa only [Int.natAbs_neg] using hcop
    obtain ⟨hnum, hden⟩ := rational_native_fraction_unique
      (-a.val) (-b.val) w.num.val w.den.val
      (by omega) hwPositive hcanonicalCop hw.2.1.2 hcanonicalCross
    have hnumFit : t.min ≤ -a.val ∧ -a.val ≤ t.max := by
      rw [hnum]
      exact w.num.property
    have hdenFit : t.min ≤ -b.val ∧ -b.val ≤ t.max := by
      rw [hden]
      exact w.den.property
    obtain ⟨q, hq, _, _, _⟩ := hcd.2.1 hbNegative hdenFit hnumFit
    have hrun : rationalSameBitsSource num den = .ok q := by
      rw [rational_native_nonzero_constructor num den hnz, hab]
      simpa only [bind, Except.bind] using hq
    exact ⟨q, hrun, rational_native_constructor_fraction num den q hrun⟩

private theorem rational_native_unrepresentable_constructor {t : IntTy}
    (num den : JInt t) (hnz : num.val ≠ 0 ∨ den.val ≠ 0)
    (hrep : ¬ ComplexScalarFractionRepresentable t num.val den.val) :
    ∃ message, rationalSameBitsSource num den = .error (.overflowError message) := by
  have hnotzero : ¬ (num.val = 0 ∧ den.val = 0) := by
    intro ⟨hn, hd⟩
    rcases hnz with h | h
    · exact h hn
    · exact h hd
  have hc := rational_native_constructor_canonical t num den
  cases hr : rationalSameBitsSource num den with
  | ok q =>
      exact False.elim (hrep ⟨q, rational_native_constructor_fraction num den q hr⟩)
  | error e =>
      rw [hr] at hc
      simp only [NativeRationalCanonicalOutcome, hnotzero, ite_false, liftJulia] at hc
      obtain ⟨_, message, he⟩ := hc
      cases he
      exact ⟨message, rfl⟩

private theorem rational_native_component_outcome {t s : IntTy}
    (num : JInt t) (den : JInt s) :
    let p := t.promote s
    let run := rationalPromoteSource (jintPromoteOps t s).promote
      rationalSameBitsSource num den
    ComplexScalarComponentErrors p num.val den.val run ∧
      (ComplexScalarComponentReady p num.val den.val →
        ∃ q, run = .ok q ∧ ComplexScalarFractionValue q num.val den.val) := by
  dsimp only
  let p := t.promote s
  change
    let run := (do
      let (n, d) ← (do
        let n ← JInt.convert p.name p num.val
        let d ← JInt.convert p.name p den.val
        pure (n, d))
      rationalSameBitsSource n d)
    ComplexScalarComponentErrors p num.val den.val run ∧
      (ComplexScalarComponentReady p num.val den.val →
        ∃ q, run = .ok q ∧ ComplexScalarFractionValue q num.val den.val)
  by_cases hn : p.min ≤ num.val ∧ num.val ≤ p.max
  · rw [convert_of_fits hn]
    by_cases hd : p.min ≤ den.val ∧ den.val ≤ p.max
    · rw [convert_of_fits hd]
      simp only [bind, Except.bind]
      let n : JInt p := ⟨num.val, hn⟩
      let d : JInt p := ⟨den.val, hd⟩
      have hfit : ComplexScalarInputsFit p num.val den.val := ⟨hn.1, hn.2, hd.1, hd.2⟩
      refine ⟨⟨fun h => False.elim (h hfit), ?_⟩, ?_⟩
      · intro _
        refine ⟨?_, ?_⟩
        · intro hnZero hdZero
          simp [rationalSameBitsSource, rational_native_iszero,
            hnZero, hdZero, throwRationalZeroSource,
            bind, pure, Except.bind, Except.pure]
        · intro hnz hnotrep
          exact rational_native_unrepresentable_constructor n d hnz hnotrep
      · intro hready
        exact rational_native_representable_constructor n d hready.2
    · rw [convert_of_not_fits hd]
      simp only [bind, Except.bind]
      have hnotfit : ¬ ComplexScalarInputsFit p num.val den.val := by
        intro h
        exact hd ⟨h.2.2.1, h.2.2.2⟩
      refine ⟨⟨fun _ => ⟨_, rfl⟩, fun h => False.elim (hnotfit h)⟩, ?_⟩
      intro h
      exact False.elim (hnotfit h.1)
  · rw [convert_of_not_fits hn]
    simp only [bind, Except.bind]
    have hnotfit : ¬ ComplexScalarInputsFit p num.val den.val := by
      intro h
      exact hn ⟨h.1, h.2.1⟩
    refine ⟨⟨fun _ => ⟨_, rfl⟩, fun h => False.elim (hnotfit h)⟩, ?_⟩
    intro h
    exact False.elim (hnotfit h.1)

private theorem rational_native_component_errors_bind {A B : Type}
    (p : IntTy) (n d : Int) (run : Jl A) (next : A → Jl B)
    (h : ComplexScalarComponentErrors p n d run) :
    ComplexScalarComponentErrors p n d (do let a ← run; next a) := by
  refine ⟨?_, ?_⟩
  · intro hfit
    obtain ⟨message, he⟩ := h.1 hfit
    exact ⟨message, by rw [he]; rfl⟩
  · intro hfit
    refine ⟨?_, ?_⟩
    · intro hn hd
      obtain ⟨message, he⟩ := (h.2 hfit).1 hn hd
      exact ⟨message, by rw [he]; rfl⟩
    · intro hnz hrep
      obtain ⟨message, he⟩ := (h.2 hfit).2 hnz hrep
      exact ⟨message, by rw [he]; rfl⟩

private theorem rational_native_complex_scalar_at {t s : IntTy}
    (x : JuliaLean.base.complex.Complex (JInt t)) (y : JInt s) :
    let p := t.promote s
    let run := complexIntegerScalarQuotient x y
    ComplexScalarComponentErrors p x.re.val y.val run ∧
    (ComplexScalarComponentReady p x.re.val y.val →
      ComplexScalarComponentErrors p x.im.val y.val run) ∧
    (ComplexScalarComponentReady p x.re.val y.val →
      ComplexScalarComponentReady p x.im.val y.val →
      ∃ q, run = .ok q ∧
        ComplexScalarFractionValue q.re x.re.val y.val ∧
        ComplexScalarFractionValue q.im x.im.val y.val) := by
  let reRun := rationalPromoteSource (jintPromoteOps t s).promote
    rationalSameBitsSource x.re y
  let imRun := rationalPromoteSource (jintPromoteOps t s).promote
    rationalSameBitsSource x.im y
  have hrun : complexIntegerScalarQuotient x y =
      (do
        let re ← reRun
        let im ← imRun
        pure ⟨re, im⟩) := by
    rfl
  have hre := rational_native_component_outcome x.re y
  have him := rational_native_component_outcome x.im y
  dsimp only
  simp only [hrun]
  refine ⟨?_, ?_, ?_⟩
  · exact rational_native_component_errors_bind _ _ _ reRun _ hre.1
  · intro hready
    obtain ⟨re, he, _⟩ := hre.2 hready
    change reRun = .ok re at he
    rw [he]
    simp only [bind, Except.bind]
    exact rational_native_component_errors_bind _ _ _ imRun _ him.1
  · intro hr hi
    obtain ⟨re, he, hrv⟩ := hre.2 hr
    obtain ⟨im, hi, hiv⟩ := him.2 hi
    change reRun = .ok re at he
    change imRun = .ok im at hi
    exact ⟨⟨re, im⟩, by rw [he, hi]; rfl, hrv, hiv⟩

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
open JuliaLean.Proofs.base.int

private def rational_native_integer_complex_core {p : IntTy}
    (a b c d : JInt p) : Jl (JuliaLean.base.complex.Complex (Rat p)) := do
  let (cr, dr) ← divgcdMixed c d
  let c2 ← checkedMul c cr
  let d2 ← checkedMul d dr
  let den ← checkedAdd c2 d2
  let ac ← checkedMul a cr
  let bd ← checkedMul b dr
  let re ← checkedAdd ac bd
  let bc ← checkedMul b cr
  let ad ← checkedMul a dr
  let negAD ← checkedNeg ad
  let im ← checkedAdd bc negAD
  let qr ← rationalSameBitsSource re den
  let qi ← rationalSameBitsSource im den
  pure ⟨qr, qi⟩

private theorem rational_native_mul_outcome {p : IntTy} (a b : JInt p) :
    (∃ z, checkedMul a b = .ok z ∧ z.val = a.val * b.val) ∨
      ∃ message, checkedMul a b = .error (.overflowError message) := by
  have h := JuliaLean.Proofs.base.checked.mulExact p a b
  unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at h
  split at h
  · exact Or.inl h
  · right
    cases hr : checkedMul a b with
    | ok z =>
        change JuliaLean.base.checked.checkedMulBits a b = .ok z at hr
        rw [hr] at h
        simp [JuliaLean.Proofs.base.checked.Overflowed] at h
    | error e =>
        change JuliaLean.base.checked.checkedMulBits a b = .error e at hr
        rw [hr] at h
        cases e <;> simp_all [checkedMul, JuliaLean.Proofs.base.checked.Overflowed]

private theorem rational_native_neg_outcome {p : IntTy} (a : JInt p) :
    (∃ z, checkedNeg a = .ok z ∧ z.val = -a.val) ∨
      ∃ message, checkedNeg a = .error (.overflowError message) := by
  have h := JuliaLean.Proofs.base.checked.negExact p a
  unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at h
  split at h
  · exact Or.inl h
  · right
    cases hr : checkedNeg a with
    | ok z =>
        change JuliaLean.base.checked.checkedNegBits a = .ok z at hr
        rw [hr] at h
        simp [JuliaLean.Proofs.base.checked.Overflowed] at h
    | error e =>
        change JuliaLean.base.checked.checkedNegBits a = .error e at hr
        rw [hr] at h
        cases e <;> simp_all [checkedNeg, JuliaLean.Proofs.base.checked.Overflowed]

private theorem rational_native_add_outcome {p : IntTy} (a b : JInt p) :
    (∃ z, checkedAdd a b = .ok z ∧ z.val = a.val + b.val) ∨
      ∃ message, checkedAdd a b = .error (.overflowError message) := by
  have h := JuliaLean.Proofs.base.checked.addExact p a b
  unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at h
  split at h
  · exact Or.inl h
  · right
    generalize he : JuliaLean.base.checked.checkedAddBits a b = result at h
    change ∃ message, JuliaLean.base.checked.checkedAddBits a b = .error (.overflowError message)
    rw [he]
    cases result with
    | ok z => cases h
    | error error => cases error <;> simp_all [JuliaLean.Proofs.base.checked.Overflowed]

private theorem rational_native_mul_of_fits {p : IntTy} (a b : JInt p)
    (hfit : Fits p (a.val * b.val)) :
    ∃ z, checkedMul a b = .ok z ∧ z.val = a.val * b.val := by
  have h := JuliaLean.Proofs.base.checked.mulExact p a b
  unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at h
  change p.min ≤ a.val * b.val ∧ a.val * b.val ≤ p.max at hfit
  rw [if_pos hfit] at h
  exact h

private theorem rational_native_neg_of_fits {p : IntTy} (a : JInt p)
    (hfit : Fits p (-a.val)) :
    ∃ z, checkedNeg a = .ok z ∧ z.val = -a.val := by
  have h := JuliaLean.Proofs.base.checked.negExact p a
  unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at h
  change p.min ≤ -a.val ∧ -a.val ≤ p.max at hfit
  rw [if_pos hfit] at h
  exact h

private theorem rational_native_add_of_fits {p : IntTy} (a b : JInt p)
    (hfit : Fits p (a.val + b.val)) :
    ∃ z, checkedAdd a b = .ok z ∧ z.val = a.val + b.val := by
  have h := JuliaLean.Proofs.base.checked.addExact p a b
  unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at h
  change p.min ≤ a.val + b.val ∧ a.val + b.val ≤ p.max at hfit
  rw [if_pos hfit] at h
  exact h

private theorem rational_native_square_nonnegative (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_nonneg hneg hneg

private theorem rational_native_square_positive (x : Int) (hx : x ≠ 0) : 0 < x * x := by
  by_cases hpos : 0 < x
  · exact Int.mul_pos hpos hpos
  · have hneg : 0 < -x := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_pos hneg hneg

private theorem rational_native_positive_constructor {p : IntTy}
    (n d : JInt p) (hd : 0 < d.val) :
    ∃ q, rationalSameBitsSource n d = .ok q ∧
      Normalized q ∧ 0 < q.den.val ∧ q.num.val * d.val = n.val * q.den.val := by
  have hnz : ¬ (n.val = 0 ∧ d.val = 0) := by omega
  have hg : (Nat.gcd n.val.natAbs d.val.natAbs : Int) ≠ 0 := by
    intro hz
    have hzNat : Nat.gcd n.val.natAbs d.val.natAbs = 0 := by omega
    have hdabs := (Nat.gcd_eq_zero_iff.mp hzNat).2
    have hd0 := Int.natAbs_eq_zero.mp hdabs
    omega
  obtain ⟨a, b, hab, ha, hb, haAbs, hbAbs, hcop, haMul, hbMul,
      hcross, haSign, hbSign⟩ := (dgBits_spec n d).2 hg
  have hbNonnegative : 0 ≤ b.val := by
    by_cases hb : 0 ≤ b.val
    · exact hb
    exfalso
    have hdNegative :=
      (rational_native_sign_negative_iff b.val d.val hbSign).mp (by omega)
    omega
  have hrun : rationalSameBitsSource n d = .ok ⟨a, b⟩ := by
    rw [rational_native_nonzero_constructor n d hnz, hab]
    simpa only [bind, Except.bind] using
      (checkedDenBits_spec (jintOps p) rfl rfl a b).1 hbNonnegative
  obtain ⟨hnorm, hratio, hpositive⟩ :=
    rational_native_constructor_success n d ⟨a, b⟩ hrun
  exact ⟨⟨a, b⟩, hrun, hnorm, hpositive hd, hratio⟩

private theorem rational_native_promote_four {t s : IntTy}
    (x y : JInt t) (z w : JInt s) :
    JuliaLean.base.promotion.promoteFourBitIntegers x y z w =
      (do
        let a ← JuliaLean.base.int.convert (((t.promote t).promote s).promote s) x
        let b ← JuliaLean.base.int.convert (((t.promote t).promote s).promote s) y
        let c ← JuliaLean.base.int.convert (((t.promote t).promote s).promote s) z
        let d ← JuliaLean.base.int.convert (((t.promote t).promote s).promote s) w
        pure (a, b, c, d)) := by
  by_cases hsame : t = s
  · subst s
    cases t <;>
      simp [JuliaLean.base.promotion.promoteFourBitIntegers,
        JuliaLean.base.promotion.promoteSameType, IntTy.promote,
        IntTy.signed, rational_native_convert_self, bind, pure, Except.bind, Except.pure]
  · let p := ((t.promote t).promote s).promote s
    have hnot : ¬ (t = p ∧ t = p ∧ s = p ∧ s = p) := by
      intro h
      exact hsame (h.1.trans h.2.2.1.symm)
    have hflag : (t == p && t == p && s == p && s == p) = false := by
      by_cases hp : t = p
      · have hs : s ≠ p := fun hs => hsame (hp.trans hs.symm)
        simp [hp, hs]
      · simp [hp]
    unfold JuliaLean.base.promotion.promoteFourBitIntegers
    dsimp only [p] at hnot hflag
    simp only [dif_neg hnot, JuliaLean.base.promotion.promoteManyValues,
      JuliaLean.base.promotion.promoteRestValues, hflag, Bool.false_eq_true, if_false,
      JuliaLean.base.promotion.notSameTypeDifferent, List.mapM_cons, List.mapM_nil,
      bind, pure, Except.bind, Except.pure]
    generalize JuliaLean.base.int.convert (((t.promote t).promote s).promote s) x = cx
    generalize JuliaLean.base.int.convert (((t.promote t).promote s).promote s) y = cy
    generalize JuliaLean.base.int.convert (((t.promote t).promote s).promote s) z = cz
    generalize JuliaLean.base.int.convert (((t.promote t).promote s).promote s) w = cw
    cases cx <;> cases cy <;> cases cz <;> cases cw <;> rfl

private theorem rational_native_integer_complex_safe {p : IntTy}
    (a b c d : JInt p) (hb : b.val = 0)
    (hne : c.val ≠ 0 ∨ d.val ≠ 0)
    (hfit : ComplexQuotientFits p a.val b.val c.val d.val) :
    ∃ q, rational_native_integer_complex_core a b c d = .ok q ∧
      RepresentsFinite q.re (a.val * c.val) (c.val ^ 2 + d.val ^ 2) ∧
      RepresentsFinite q.im (-(a.val * d.val)) (c.val ^ 2 + d.val ^ 2) := by
  have hg : (Nat.gcd c.val.natAbs d.val.natAbs : Int) ≠ 0 := by
    intro hz
    have hzNat : Nat.gcd c.val.natAbs d.val.natAbs = 0 := by omega
    obtain ⟨hc, hd⟩ := Nat.gcd_eq_zero_iff.mp hzNat
    rcases hne with h | h
    · exact h (Int.natAbs_eq_zero.mp hc)
    · exact h (Int.natAbs_eq_zero.mp hd)
  obtain ⟨cr, dr, hpair, hcr, hdr, hcrAbs, hdrAbs, hcop, hcrMul, hdrMul,
      hcross, hcrSign, hdrSign⟩ := (dgBits_spec c d).2 hg
  have hdiv : divgcdMixed c d = .ok (cr, dr) := by
    rw [JuliaLean.Derived.Topic10.Group2.g20DivgcdMixed_eq_dgBits, hpair]
  have hfit' :
      Fits p (c.val * cr.val) ∧ Fits p (d.val * dr.val) ∧
      Fits p (c.val * cr.val + d.val * dr.val) ∧
      Fits p (a.val * cr.val) ∧ Fits p (b.val * dr.val) ∧
      Fits p (a.val * cr.val + b.val * dr.val) ∧
      Fits p (b.val * cr.val) ∧ Fits p (a.val * dr.val) ∧
      Fits p (-(a.val * dr.val)) ∧ Fits p (b.val * cr.val - a.val * dr.val) := by
    simpa only [ComplexQuotientFits, ← hcr, ← hdr] using hfit
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := hfit'
  obtain ⟨c2, hc2, hc2v⟩ := rational_native_mul_of_fits c cr f1
  obtain ⟨d2, hd2, hd2v⟩ := rational_native_mul_of_fits d dr f2
  obtain ⟨den, hden, hdenv⟩ := rational_native_add_of_fits c2 d2
    (by simpa only [hc2v, hd2v] using f3)
  obtain ⟨ac, hac, hacv⟩ := rational_native_mul_of_fits a cr f4
  obtain ⟨bd, hbd, hbdv⟩ := rational_native_mul_of_fits b dr f5
  obtain ⟨re, hre, hrev⟩ := rational_native_add_of_fits ac bd
    (by simpa only [hacv, hbdv] using f6)
  obtain ⟨bc, hbc, hbcv⟩ := rational_native_mul_of_fits b cr f7
  obtain ⟨ad, had, hadv⟩ := rational_native_mul_of_fits a dr f8
  obtain ⟨negAD, hneg, hnegv⟩ := rational_native_neg_of_fits ad
    (by simpa only [hadv] using f9)
  obtain ⟨im, him, himv⟩ := rational_native_add_of_fits bc negAD
    (by simpa only [hbcv, hnegv, hadv, Int.sub_eq_add_neg] using f10)
  have hdenvalue : den.val = c.val * cr.val + d.val * dr.val := by
    simpa only [hc2v, hd2v] using hdenv
  have hrevalue : re.val = a.val * cr.val := by
    simpa only [hacv, hbdv, hb, Int.zero_mul, Int.add_zero] using hrev
  have himvalue : im.val = -(a.val * dr.val) := by
    simpa only [hbcv, hnegv, hadv, hb, Int.zero_mul, Int.zero_add] using himv
  let g : Int := Nat.gcd c.val.natAbs d.val.natAbs
  have hgpos : 0 < g := by dsimp only [g]; omega
  have hscaled : den.val * g = c.val ^ 2 + d.val ^ 2 := by
    rw [hdenvalue, Int.add_mul]
    dsimp only [g]
    simp only [Int.mul_assoc, hcrMul, hdrMul, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have hnormPositive : 0 < c.val ^ 2 + d.val ^ 2 := by
    have hc := rational_native_square_nonnegative c.val
    have hd := rational_native_square_nonnegative d.val
    rcases hne with h | h
    · have hp := rational_native_square_positive c.val h
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      omega
    · have hp := rational_native_square_positive d.val h
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      omega
  have hdenPositive : 0 < den.val := by
    by_cases hpos : 0 < den.val
    · exact hpos
    exfalso
    have hm := Int.mul_le_mul_of_nonneg_right (by omega : den.val ≤ 0)
      (by omega : 0 ≤ g)
    rw [Int.zero_mul, hscaled] at hm
    omega
  obtain ⟨qr, hqr, hqrNorm, hqrPositive, hqrValue⟩ :=
    rational_native_positive_constructor re den hdenPositive
  obtain ⟨qi, hqi, hqiNorm, hqiPositive, hqiValue⟩ :=
    rational_native_positive_constructor im den hdenPositive
  refine ⟨⟨qr, qi⟩, ?_, ⟨hqrNorm, hqrPositive, ?_⟩,
    ⟨hqiNorm, hqiPositive, ?_⟩⟩
  · simp only [rational_native_integer_complex_core, hdiv, hc2, hd2, hden,
      hac, hbd, hre, hbc, had, hneg, him, hqr, hqi,
      bind, pure, Except.bind, Except.pure]
  · calc
      qr.num.val * (c.val ^ 2 + d.val ^ 2) = (qr.num.val * den.val) * g := by
        rw [← hscaled, Int.mul_assoc]
      _ = (re.val * qr.den.val) * g := congrArg (fun v : Int => v * g) hqrValue
      _ = (a.val * c.val) * qr.den.val := by
        rw [hrevalue, ← hcrMul]
        simp [g, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  · calc
      qi.num.val * (c.val ^ 2 + d.val ^ 2) = (qi.num.val * den.val) * g := by
        rw [← hscaled, Int.mul_assoc]
      _ = (im.val * qi.den.val) * g := congrArg (fun v : Int => v * g) hqiValue
      _ = (-(a.val * d.val)) * qi.den.val := by
        rw [himvalue, ← hdrMul]
        simp [g, Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

private theorem rational_native_integer_complex_unsafe {p : IntTy}
    (a b c d : JInt p) (hne : c.val ≠ 0 ∨ d.val ≠ 0)
    (hfit : ¬ ComplexQuotientFits p a.val b.val c.val d.val) :
    ∃ message, rational_native_integer_complex_core a b c d =
      .error (.overflowError message) := by
  classical
  apply Classical.byContradiction
  intro hno
  have hg : (Nat.gcd c.val.natAbs d.val.natAbs : Int) ≠ 0 := by
    intro hz
    have hzNat : Nat.gcd c.val.natAbs d.val.natAbs = 0 := by omega
    obtain ⟨hc, hd⟩ := Nat.gcd_eq_zero_iff.mp hzNat
    rcases hne with h | h
    · exact h (Int.natAbs_eq_zero.mp hc)
    · exact h (Int.natAbs_eq_zero.mp hd)
  obtain ⟨cr, dr, hpair, hcr, hdr, hcrAbs, hdrAbs, hcop, hcrMul, hdrMul,
      hcross, hcrSign, hdrSign⟩ := (dgBits_spec c d).2 hg
  have hdiv : divgcdMixed c d = .ok (cr, dr) := by
    rw [JuliaLean.Derived.Topic10.Group2.g20DivgcdMixed_eq_dgBits, hpair]
  obtain ⟨c2, hc2, hc2v⟩ : ∃ z, checkedMul c cr = .ok z ∧ z.val = c.val * cr.val := by
    rcases rational_native_mul_outcome c cr with h | ⟨message, he⟩
    · exact h
    · apply False.elim
      apply hno
      exact ⟨message, by
        simp only [rational_native_integer_complex_core, hdiv, he,
          bind, Except.bind]⟩
  obtain ⟨d2, hd2, hd2v⟩ : ∃ z, checkedMul d dr = .ok z ∧ z.val = d.val * dr.val := by
    rcases rational_native_mul_outcome d dr with h | ⟨message, he⟩
    · exact h
    · apply False.elim
      apply hno
      exact ⟨message, by
        simp only [rational_native_integer_complex_core, hdiv, hc2, he,
          bind, Except.bind]⟩
  obtain ⟨den, hden, hdenv⟩ : ∃ z, checkedAdd c2 d2 = .ok z ∧ z.val = c2.val + d2.val := by
    rcases rational_native_add_outcome c2 d2 with h | ⟨message, he⟩
    · exact h
    · apply False.elim
      apply hno
      exact ⟨message, by
        simp only [rational_native_integer_complex_core, hdiv, hc2, hd2, he,
          bind, Except.bind]⟩
  obtain ⟨ac, hac, hacv⟩ : ∃ z, checkedMul a cr = .ok z ∧ z.val = a.val * cr.val := by
    rcases rational_native_mul_outcome a cr with h | ⟨message, he⟩
    · exact h
    · apply False.elim
      apply hno
      exact ⟨message, by
        simp only [rational_native_integer_complex_core, hdiv, hc2, hd2, hden, he,
          bind, Except.bind]⟩
  obtain ⟨bd, hbd, hbdv⟩ : ∃ z, checkedMul b dr = .ok z ∧ z.val = b.val * dr.val := by
    rcases rational_native_mul_outcome b dr with h | ⟨message, he⟩
    · exact h
    · apply False.elim
      apply hno
      exact ⟨message, by
        simp only [rational_native_integer_complex_core, hdiv, hc2, hd2, hden, hac, he,
          bind, Except.bind]⟩
  obtain ⟨re, hre, hrev⟩ : ∃ z, checkedAdd ac bd = .ok z ∧ z.val = ac.val + bd.val := by
    rcases rational_native_add_outcome ac bd with h | ⟨message, he⟩
    · exact h
    · apply False.elim
      apply hno
      exact ⟨message, by
        simp only [rational_native_integer_complex_core, hdiv, hc2, hd2, hden, hac, hbd, he,
          bind, Except.bind]⟩
  obtain ⟨bc, hbc, hbcv⟩ : ∃ z, checkedMul b cr = .ok z ∧ z.val = b.val * cr.val := by
    rcases rational_native_mul_outcome b cr with h | ⟨message, he⟩
    · exact h
    · apply False.elim
      apply hno
      exact ⟨message, by
        simp only [rational_native_integer_complex_core, hdiv, hc2, hd2, hden, hac, hbd, hre, he,
          bind, Except.bind]⟩
  obtain ⟨ad, had, hadv⟩ : ∃ z, checkedMul a dr = .ok z ∧ z.val = a.val * dr.val := by
    rcases rational_native_mul_outcome a dr with h | ⟨message, he⟩
    · exact h
    · apply False.elim
      apply hno
      exact ⟨message, by
        simp only [rational_native_integer_complex_core, hdiv, hc2, hd2, hden, hac, hbd, hre, hbc, he,
          bind, Except.bind]⟩
  obtain ⟨negAD, hnegAD, hnegADv⟩ : ∃ z, checkedNeg ad = .ok z ∧ z.val = -ad.val := by
    rcases rational_native_neg_outcome ad with h | ⟨message, he⟩
    · exact h
    · apply False.elim
      apply hno
      exact ⟨message, by
        simp only [rational_native_integer_complex_core, hdiv, hc2, hd2, hden, hac, hbd, hre, hbc, had, he,
          bind, Except.bind]⟩
  obtain ⟨im, him, himv⟩ : ∃ z, checkedAdd bc negAD = .ok z ∧ z.val = bc.val + negAD.val := by
    rcases rational_native_add_outcome bc negAD with h | ⟨message, he⟩
    · exact h
    · apply False.elim
      apply hno
      exact ⟨message, by
        simp only [rational_native_integer_complex_core, hdiv, hc2, hd2, hden, hac, hbd, hre, hbc, had, hnegAD, he,
          bind, Except.bind]⟩
  apply hfit
  unfold ComplexQuotientFits
  simp only [← hcr, ← hdr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Fits, hc2v] using c2.property
  · simpa only [Fits, hd2v] using d2.property
  · simpa only [Fits, hdenv, hc2v, hd2v] using den.property
  · simpa only [Fits, hacv] using ac.property
  · simpa only [Fits, hbdv] using bd.property
  · simpa only [Fits, hrev, hacv, hbdv] using re.property
  · simpa only [Fits, hbcv] using bc.property
  · simpa only [Fits, hadv] using ad.property
  · simpa only [Fits, hnegADv, hadv] using negAD.property
  · simpa only [Fits, himv, hbcv, hnegADv, hadv, Int.sub_eq_add_neg] using im.property

private theorem rational_native_bind_assoc {A B C : Type}
    (run : Jl A) (next : A → Jl B) (finish : B → Jl C) :
    (do let b ← (do let a ← run; next a); finish b) =
      (do let a ← run; let b ← next a; finish b) := by
  cases run <;> rfl

private theorem rational_native_integer_complex_adapter {t s : IntTy}
    (x : JInt t) (y : JuliaLean.base.complex.Complex (JInt s)) :
    integerComplexQuotient x y =
      (do
        let a ← JuliaLean.base.int.convert (((t.promote t).promote s).promote s) x
        let b ← JuliaLean.base.int.convert (((t.promote t).promote s).promote s)
          (JuliaLean.base.int.zero x)
        let c ← JuliaLean.base.int.convert (((t.promote t).promote s).promote s) y.re
        let d ← JuliaLean.base.int.convert (((t.promote t).promote s).promote s) y.im
        rational_native_integer_complex_core a b c d) := by
  have hforward : integerComplexQuotient x y =
      complexIntegerQuotient ⟨x, JuliaLean.base.int.zero x⟩ y := by
    change (do
      let z ← (do
        let re ← JuliaLean.base.int.convert t x
        let im ← JuliaLean.base.int.convert t (JuliaLean.base.int.zero x)
        pure (⟨re, im⟩ : JuliaLean.base.complex.Complex (JInt t)))
      complexIntegerQuotient z y) = _
    rw [rational_native_convert_self, rational_native_convert_self]
    rfl
  rw [hforward]
  change (do
    let (a, b, c, d) ← JuliaLean.base.promotion.promoteFourBitIntegers x
      (JuliaLean.base.int.zero x) y.re y.im
    rational_native_integer_complex_core a b c d) = _
  rw [rational_native_promote_four]
  simp only [rational_native_bind_assoc]
  rfl

private theorem rational_native_convert_exact {t p : IntTy} (x : JInt t)
    (hfit : Fits p x.val) :
    JuliaLean.base.int.convert p x = .ok ⟨x.val, hfit⟩ := by
  unfold JuliaLean.base.int.convert
  rw [convert_of_fits hfit]

private theorem rational_native_convert_inexact {t p : IntTy} (x : JInt t)
    (hfit : ¬ Fits p x.val) :
    ∃ message, JuliaLean.base.int.convert p x = .error (.inexactError message) := by
  unfold JuliaLean.base.int.convert
  rw [convert_of_not_fits hfit]
  exact ⟨_, rfl⟩

private theorem rational_native_integer_complex_at {t s : IntTy}
    (x : JInt t) (y : JuliaLean.base.complex.Complex (JInt s)) :
    let p := ((t.promote t).promote s).promote s
    let converted := Fits p x.val ∧ Fits p y.re.val ∧ Fits p y.im.val
    let zeroDivisor := y.re.val = 0 ∧ y.im.val = 0
    let safe := ComplexQuotientFits p x.val 0 y.re.val y.im.val
    let run := integerComplexQuotient x y
    (¬converted → ∃ msg, run = .error (.inexactError msg)) ∧
    (converted → zeroDivisor → run = .error .divideError) ∧
    (converted → ¬zeroDivisor → safe →
      ∃ q, run = .ok q ∧
        RepresentsFinite q.re (x.val * y.re.val) (y.re.val ^ 2 + y.im.val ^ 2) ∧
        RepresentsFinite q.im (-(x.val * y.im.val)) (y.re.val ^ 2 + y.im.val ^ 2)) ∧
    (converted → ¬zeroDivisor → ¬safe → ∃ msg, run = .error (.overflowError msg)) := by
  dsimp only
  let p := ((t.promote t).promote s).promote s
  have hzval : (JuliaLean.base.int.zero x).val = 0 := by cases t <;> rfl
  have hzfit : Fits p (JuliaLean.base.int.zero x).val := by
    rw [hzval]
    exact ⟨min_le_zero p, Int.le_trans (by decide) (one_le_max p)⟩
  have hzrun := rational_native_convert_exact (JuliaLean.base.int.zero x) hzfit
  by_cases hxfit : Fits p x.val
  · have hxrun := rational_native_convert_exact x hxfit
    by_cases hcfit : Fits p y.re.val
    · have hcrun := rational_native_convert_exact y.re hcfit
      by_cases hdfit : Fits p y.im.val
      · have hdrun := rational_native_convert_exact y.im hdfit
        let a : JInt p := ⟨x.val, hxfit⟩
        let b : JInt p := ⟨(JuliaLean.base.int.zero x).val, hzfit⟩
        let c : JInt p := ⟨y.re.val, hcfit⟩
        let d : JInt p := ⟨y.im.val, hdfit⟩
        have hb : b.val = 0 := hzval
        have hrun : integerComplexQuotient x y =
            rational_native_integer_complex_core a b c d := by
          rw [rational_native_integer_complex_adapter, hxrun, hzrun, hcrun, hdrun]
          rfl
        refine ⟨fun h => False.elim (h ⟨hxfit, hcfit, hdfit⟩), ?_, ?_, ?_⟩
        · intro _ ⟨hc0, hd0⟩
          rw [hrun]
          have hg0 : (Nat.gcd c.val.natAbs d.val.natAbs : Int) = 0 := by
            simp [c, d, hc0, hd0]
          have hdiv : divgcdMixed c d = .error .divideError := by
            rw [JuliaLean.Derived.Topic10.Group2.g20DivgcdMixed_eq_dgBits, (dgBits_spec c d).1 hg0]
          simp only [rational_native_integer_complex_core, hdiv, bind, Except.bind]
        · intro _ hnz hsafe
          have hne : c.val ≠ 0 ∨ d.val ≠ 0 := by
            by_cases hc : y.re.val = 0
            · exact Or.inr (fun hd => hnz ⟨hc, hd⟩)
            · exact Or.inl hc
          have hsafe' : ComplexQuotientFits p a.val b.val c.val d.val := by
            simpa only [a, b, c, d, hzval] using hsafe
          obtain ⟨q, hq, hqr, hqi⟩ :=
            rational_native_integer_complex_safe a b c d hb hne hsafe'
          exact ⟨q, hrun.trans hq, hqr, hqi⟩
        · intro _ hnz hunsafe
          have hne : c.val ≠ 0 ∨ d.val ≠ 0 := by
            by_cases hc : y.re.val = 0
            · exact Or.inr (fun hd => hnz ⟨hc, hd⟩)
            · exact Or.inl hc
          have hunsafe' : ¬ ComplexQuotientFits p a.val b.val c.val d.val := by
            simpa only [a, b, c, d, hzval] using hunsafe
          obtain ⟨message, he⟩ := rational_native_integer_complex_unsafe a b c d hne hunsafe'
          exact ⟨message, hrun.trans he⟩
      · obtain ⟨message, he⟩ := rational_native_convert_inexact y.im hdfit
        have hrun : integerComplexQuotient x y = .error (.inexactError message) := by
          rw [rational_native_integer_complex_adapter, hxrun, hzrun, hcrun, he]
          rfl
        have hn : ¬ (Fits p x.val ∧ Fits p y.re.val ∧ Fits p y.im.val) := fun h => hdfit h.2.2
        exact ⟨fun _ => ⟨message, hrun⟩, fun h => False.elim (hn h),
          fun h => False.elim (hn h), fun h => False.elim (hn h)⟩
    · obtain ⟨message, he⟩ := rational_native_convert_inexact y.re hcfit
      have hrun : integerComplexQuotient x y = .error (.inexactError message) := by
        rw [rational_native_integer_complex_adapter, hxrun, hzrun, he]
        rfl
      have hn : ¬ (Fits p x.val ∧ Fits p y.re.val ∧ Fits p y.im.val) := fun h => hcfit h.2.1
      exact ⟨fun _ => ⟨message, hrun⟩, fun h => False.elim (hn h),
        fun h => False.elim (hn h), fun h => False.elim (hn h)⟩
  · obtain ⟨message, he⟩ := rational_native_convert_inexact x hxfit
    have hrun : integerComplexQuotient x y = .error (.inexactError message) := by
      rw [rational_native_integer_complex_adapter, he]
      rfl
    have hn : ¬ (Fits p x.val ∧ Fits p y.re.val ∧ Fits p y.im.val) := fun h => hxfit h.1
    exact ⟨fun _ => ⟨message, hrun⟩, fun h => False.elim (hn h),
      fun h => False.elim (hn h), fun h => False.elim (hn h)⟩

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

theorem RationalSameNativeReasonable_proven : RationalSameNativeReasonable := by
  intro target num den hn hd
  exact rational_native_constructor_canonical target num den

theorem RationalSameNative_proven : RationalSameNative := by
  intro target num den
  exact rational_native_constructor_canonical target num den

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models1Group20

theorem ComplexIntegerScalarDivisionCorrectReasonable_proven :
    ComplexIntegerScalarDivisionCorrectReasonable := by
  intro t s x y _ _ _
  exact JuliaLean.Proofs.base.rational.Models2Group10.rational_native_complex_scalar_at x y

theorem ComplexIntegerScalarDivisionCorrect_proven :
    ComplexIntegerScalarDivisionCorrect := by
  intro t s x y
  exact JuliaLean.Proofs.base.rational.Models2Group10.rational_native_complex_scalar_at x y

end JuliaLean.Proofs.base.rational.Models1Group20

namespace JuliaLean.Proofs.base.rational.Models1Group20

theorem IntegerComplexDivisionCorrectReasonable_proven :
    IntegerComplexDivisionCorrectReasonable := by
  intro t s x y _ _ _
  exact JuliaLean.Proofs.base.rational.Models2Group10.rational_native_integer_complex_at x y

theorem IntegerComplexDivisionCorrect_proven : IntegerComplexDivisionCorrect := by
  intro t s x y
  exact JuliaLean.Proofs.base.rational.Models2Group10.rational_native_integer_complex_at x y

end JuliaLean.Proofs.base.rational.Models1Group20
