import JuliaLean.Proofs.base.rational.IoAndGcdxContracts

namespace JuliaLean.Proofs.base.rational.Layer17
open JuliaLean JuliaLean.base.rational
private theorem promoteIntegerPairYX_zero (t s : IntTy) :
    promoteIntegerPairYX (JInt.lit s 0) (JInt.lit t 0) =
      .ok (JInt.lit (t.promote s) 0, JInt.lit (t.promote s) 0) := by
  cases t <;> cases s <;>
    simp [promoteIntegerPairYX, JInt.convert, JInt.lit, JInt.wrap, wrapInt,
      IntTy.promote, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits,
      Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem layer4_dg_zero_error (t : IntTy) :
    JuliaLean.Proofs.base.rational.Layer4.dg (.bits t) (.bits t)
      (JInt.lit t 0) (JInt.lit t 0) = .error .divideError := by
  cases t <;> decide

private theorem integer_left_mul_zero_gcd_error (t s : IntTy) (x : Rat t)
    (k : JInt s) (hk : k.val = 0) (hd : x.den.val = 0) :
    mulIntRatSource (JuliaLean.Proofs.base.rational.Layer6.nativePromotion t s)
      promoteIntegerPairYX
      (JuliaLean.Proofs.base.rational.Layer4.dg (.bits (t.promote s)) (.bits (t.promote s)))
      k x = .error .divideError := by
  rcases x with ⟨n, d⟩
  have hk0 : k = JInt.lit s 0 := by
    apply Subtype.ext
    have hzero : (JInt.lit s 0).val = 0 := by cases s <;> decide
    rw [hzero]
    exact hk
  have hd0 : d = JInt.lit t 0 := by
    apply Subtype.ext
    have hzero : (JInt.lit t 0).val = 0 := by cases t <;> decide
    rw [hzero]
    exact hd
  subst k
  subst d
  unfold mulIntRatSource
  simp [promoteIntegerPairYX_zero, layer4_dg_zero_error,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem integerRationalOpSource_mul_input_error
    (t s : IntTy)
    (chop : JInt (t.promote s) → JInt t → Jl (JInt (t.promote s)))
    (x : Rat t) (k : JInt s)
    (hnot : ¬ ((Layer4.IntegerParameters.bits (t.promote s)).fits x.den.val ∧
      (Layer4.IntegerParameters.bits (t.promote s)).fits k.val)) :
    JuliaLean.Statements.rational.Layer17.HasError
      (JuliaLean.base.rational.integerRationalOpSource
        (JuliaLean.Proofs.base.rational.Layer6.nativePromotion t s) chop k x) := by
  let m : Layer4.PromotionParameters (.bits t) (.bits s) (.bits (t.promote s)) := .bits t s
  have hnot' : ¬ Layer4.FitsPair (.bits (t.promote s)) x.den.val k.val := by
    change ¬ ((Layer4.IntegerParameters.bits (t.promote s)).fits x.den.val ∧
      (Layer4.IntegerParameters.bits (t.promote s)).fits k.val)
    exact hnot
  obtain ⟨msg, herr⟩ := (Layer4.prom_checkedMulXY_spec m x.den k).1 hnot'
  have hmul :
      (JuliaLean.Proofs.base.rational.Layer6.nativePromotion t s).checkedMulXY
        x.den k = .error (.inexactError msg) := by
    change m.prom.checkedMulXY x.den k = .error (.inexactError msg)
    exact herr
  refine ⟨.inexactError msg, ?_⟩
  simp [JuliaLean.base.rational.integerRationalOpSource, hmul]

private theorem integerRationalOpSource_mul_overflow_error
    (t s : IntTy)
    (chop : JInt (t.promote s) → JInt t → Jl (JInt (t.promote s)))
    (x : Rat t) (k : JInt s)
    (hfits : (Layer4.IntegerParameters.bits (t.promote s)).fits x.den.val ∧
      (Layer4.IntegerParameters.bits (t.promote s)).fits k.val)
    (hoverflow : ¬ (Layer4.IntegerParameters.bits (t.promote s)).fits
      (x.den.val * k.val)) :
    JuliaLean.Statements.rational.Layer17.HasError
      (JuliaLean.base.rational.integerRationalOpSource
        (JuliaLean.Proofs.base.rational.Layer6.nativePromotion t s) chop k x) := by
  let m : Layer4.PromotionParameters (.bits t) (.bits s) (.bits (t.promote s)) := .bits t s
  have hfits' : Layer4.FitsPair (.bits (t.promote s)) x.den.val k.val := by
    change (Layer4.IntegerParameters.bits (t.promote s)).fits x.den.val ∧
      (Layer4.IntegerParameters.bits (t.promote s)).fits k.val
    exact hfits
  obtain ⟨_, hmul_overflow⟩ := (Layer4.prom_checkedMulXY_spec m x.den k).2 hfits'
  obtain ⟨msg, herr⟩ := hmul_overflow hoverflow
  have hmul :
      (JuliaLean.Proofs.base.rational.Layer6.nativePromotion t s).checkedMulXY
        x.den k = .error (.overflowError msg) := by
    change m.prom.checkedMulXY x.den k = .error (.overflowError msg)
    exact herr
  refine ⟨.overflowError msg, ?_⟩
  simp [JuliaLean.base.rational.integerRationalOpSource, hmul]

private theorem integer_left_mul_gcd_zero_error (t s : IntTy) (x : Rat t)
    (k : JInt s)
    (hg : (Nat.gcd k.val.natAbs x.den.val.natAbs : Int) = 0) :
    JuliaLean.Statements.rational.Layer17.HasError
      (mulIntRatSource (Layer6.nativePromotion t s) promoteIntegerPairYX
        (Layer4.dg (.bits (t.promote s)) (.bits (t.promote s))) k x) := by
  have hgNat : Nat.gcd k.val.natAbs x.den.val.natAbs = 0 := by omega
  have ⟨hkAbs, hdAbs⟩ := Nat.gcd_eq_zero_iff.mp hgNat
  have hk : k.val = 0 := by omega
  have hd : x.den.val = 0 := by omega
  exact ⟨.divideError, integer_left_mul_zero_gcd_error t s x k hk hd⟩

private theorem integer_left_mul_promotion_error (t s : IntTy) (x : Rat t)
    (k : JInt s)
    (hnot : ¬ ((Layer4.IntegerParameters.bits (t.promote s)).fits k.val ∧
      (Layer4.IntegerParameters.bits (t.promote s)).fits x.den.val)) :
    JuliaLean.Statements.rational.Layer17.HasError
      (mulIntRatSource (Layer6.nativePromotion t s) promoteIntegerPairYX
        (Layer4.dg (.bits (t.promote s)) (.bits (t.promote s))) k x) := by
  by_cases hk : (t.promote s).min ≤ k.val ∧ k.val ≤ (t.promote s).max
  · have hden : ¬ ((t.promote s).min ≤ x.den.val ∧ x.den.val ≤ (t.promote s).max) := by
      intro hd
      apply hnot
      exact ⟨by simpa [Layer4.IntegerParameters.fits] using hk,
        by simpa [Layer4.IntegerParameters.fits] using hd⟩
    refine ⟨.inexactError (t.promote s).name, ?_⟩
    simp [JuliaLean.base.rational.mulIntRatSource,
      JuliaLean.base.rational.promoteIntegerPairYX, JInt.convert, hk, hden]
  · refine ⟨.inexactError (t.promote s).name, ?_⟩
    simp [JuliaLean.base.rational.mulIntRatSource,
      JuliaLean.base.rational.promoteIntegerPairYX, JInt.convert, hk]

private theorem integer_left_scalar_num_error (sub : Bool) (t s : IntTy)
    (x : Rat t) (k : JInt s)
    (hden : (Layer4.IntegerParameters.bits (t.promote s)).fits x.den.val)
    (hk : (Layer4.IntegerParameters.bits (t.promote s)).fits k.val)
    (hprod : (Layer4.IntegerParameters.bits (t.promote s)).fits (x.den.val * k.val))
    (hnum : ¬ (Layer4.IntegerParameters.bits (t.promote s)).fits x.num.val) :
    JuliaLean.Statements.rational.Layer17.HasError
      (JuliaLean.base.rational.integerRationalOpSource
        (Layer6.nativePromotion t s)
        (fun a b => Layer6.castInteger (Layer6.promote_absorption_proven t s).2.2.1
          (if sub then JuliaLean.base.checked.checkedSubMixedBits a b
          else JuliaLean.base.checked.checkedAddMixedBits a b)) k x) := by
  let m : Layer4.PromotionParameters (.bits t) (.bits s) (.bits (t.promote s)) := .bits t s
  have hfit : Layer4.FitsPair (.bits (t.promote s)) x.den.val k.val := by
    change (Layer4.IntegerParameters.bits (t.promote s)).fits x.den.val ∧
      (Layer4.IntegerParameters.bits (t.promote s)).fits k.val
    exact ⟨hden, hk⟩
  obtain ⟨a, hmul, haVal⟩ := ((Layer4.prom_checkedMulXY_spec m x.den k).2 hfit).1 hprod
  have haVal' : a.val = x.den.val * k.val := by
    change a.val = x.den.val * k.val at haVal
    exact haVal
  have hfitA : (Layer4.IntegerParameters.bits (t.promote s)).fits a.val := by
    change (t.promote s).min ≤ a.val ∧ a.val ≤ (t.promote s).max
    rw [haVal']
    exact hprod
  change (t.promote s).min ≤ a.val ∧ a.val ≤ (t.promote s).max at hfitA
  have hnum' : ¬ ((t.promote s).min ≤ x.num.val ∧ x.num.val ≤ (t.promote s).max) := by
    change ¬ ((t.promote s).min ≤ x.num.val ∧ x.num.val ≤ (t.promote s).max) at hnum
    exact hnum
  have hAbs := (Layer6.promote_absorption_proven t s).2.2.1
  have hprom :
      JuliaLean.base.checked.promoteBits a x.num =
        .error (.inexactError (t.promote s).name) := by
    simp [JuliaLean.base.checked.promoteBits, JInt.convert, hAbs, hfitA, hnum']
  have hmul' : (Layer6.nativePromotion t s).checkedMulXY x.den k = .ok a := by
    change m.prom.checkedMulXY x.den k = .ok a
    exact hmul
  refine ⟨.inexactError (t.promote s).name, ?_⟩
  cases sub <;>
    simp [JuliaLean.base.rational.integerRationalOpSource, Layer6.castInteger,
      JuliaLean.base.checked.checkedAddMixedBits, JuliaLean.base.checked.checkedSubMixedBits,
      JuliaLean.base.checked.checkedAddPromoted, JuliaLean.base.checked.checkedSubPromoted,
      hmul', hprom]

private theorem integer_left_add_sub_num_errors (t s : IntTy)
    (x : Rat t) (k : JInt s) :
    ((Layer4.IntegerParameters.bits (t.promote s)).fits x.den.val →
      (Layer4.IntegerParameters.bits (t.promote s)).fits k.val →
      (Layer4.IntegerParameters.bits (t.promote s)).fits (x.den.val * k.val) →
      ¬ (Layer4.IntegerParameters.bits (t.promote s)).fits x.num.val →
      JuliaLean.Statements.rational.Layer17.HasError
        (JuliaLean.base.rational.integerRationalOpSource
          (Layer6.nativePromotion t s)
          (fun a b => Layer6.castInteger (Layer6.promote_absorption_proven t s).2.2.1
            (JuliaLean.base.checked.checkedAddMixedBits a b)) k x)) ∧
    ((Layer4.IntegerParameters.bits (t.promote s)).fits x.den.val →
      (Layer4.IntegerParameters.bits (t.promote s)).fits k.val →
      (Layer4.IntegerParameters.bits (t.promote s)).fits (x.den.val * k.val) →
      ¬ (Layer4.IntegerParameters.bits (t.promote s)).fits x.num.val →
      JuliaLean.Statements.rational.Layer17.HasError
        (JuliaLean.base.rational.integerRationalOpSource
          (Layer6.nativePromotion t s)
          (fun a b => Layer6.castInteger (Layer6.promote_absorption_proven t s).2.2.1
            (JuliaLean.base.checked.checkedSubMixedBits a b)) k x)) := by
  constructor
  · intro hden hk hprod hnum
    simpa using integer_left_scalar_num_error false t s x k hden hk hprod hnum
  · intro hden hk hprod hnum
    simpa using integer_left_scalar_num_error true t s x k hden hk hprod hnum

private theorem integer_left_add_sub_early_errors (t s : IntTy)
    (x : Rat t) (k : JInt s) :
    ((¬ ((Layer4.IntegerParameters.bits (t.promote s)).fits x.den.val ∧
        (Layer4.IntegerParameters.bits (t.promote s)).fits k.val) →
        JuliaLean.Statements.rational.Layer17.HasError
          (JuliaLean.base.rational.integerRationalOpSource
            (Layer6.nativePromotion t s)
            (fun a b => Layer6.castInteger (Layer6.promote_absorption_proven t s).2.2.1
              (JuliaLean.base.checked.checkedAddMixedBits a b)) k x)) ∧
      ((Layer4.IntegerParameters.bits (t.promote s)).fits x.den.val →
        (Layer4.IntegerParameters.bits (t.promote s)).fits k.val →
        ¬ (Layer4.IntegerParameters.bits (t.promote s)).fits (x.den.val * k.val) →
        JuliaLean.Statements.rational.Layer17.HasError
          (JuliaLean.base.rational.integerRationalOpSource
            (Layer6.nativePromotion t s)
            (fun a b => Layer6.castInteger (Layer6.promote_absorption_proven t s).2.2.1
              (JuliaLean.base.checked.checkedAddMixedBits a b)) k x))) ∧
    ((¬ ((Layer4.IntegerParameters.bits (t.promote s)).fits x.den.val ∧
        (Layer4.IntegerParameters.bits (t.promote s)).fits k.val) →
        JuliaLean.Statements.rational.Layer17.HasError
          (JuliaLean.base.rational.integerRationalOpSource
            (Layer6.nativePromotion t s)
            (fun a b => Layer6.castInteger (Layer6.promote_absorption_proven t s).2.2.1
              (JuliaLean.base.checked.checkedSubMixedBits a b)) k x)) ∧
      ((Layer4.IntegerParameters.bits (t.promote s)).fits x.den.val →
        (Layer4.IntegerParameters.bits (t.promote s)).fits k.val →
        ¬ (Layer4.IntegerParameters.bits (t.promote s)).fits (x.den.val * k.val) →
        JuliaLean.Statements.rational.Layer17.HasError
          (JuliaLean.base.rational.integerRationalOpSource
            (Layer6.nativePromotion t s)
            (fun a b => Layer6.castInteger (Layer6.promote_absorption_proven t s).2.2.1
              (JuliaLean.base.checked.checkedSubMixedBits a b)) k x))) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hnot
    exact integerRationalOpSource_mul_input_error t s
      (fun a b => Layer6.castInteger (Layer6.promote_absorption_proven t s).2.2.1
        (JuliaLean.base.checked.checkedAddMixedBits a b)) x k hnot
  · intro hden hk hprod
    exact integerRationalOpSource_mul_overflow_error t s
      (fun a b => Layer6.castInteger (Layer6.promote_absorption_proven t s).2.2.1
        (JuliaLean.base.checked.checkedAddMixedBits a b)) x k ⟨hden, hk⟩ hprod
  · intro hnot
    exact integerRationalOpSource_mul_input_error t s
      (fun a b => Layer6.castInteger (Layer6.promote_absorption_proven t s).2.2.1
        (JuliaLean.base.checked.checkedSubMixedBits a b)) x k hnot
  · intro hden hk hprod
    exact integerRationalOpSource_mul_overflow_error t s
      (fun a b => Layer6.castInteger (Layer6.promote_absorption_proven t s).2.2.1
        (JuliaLean.base.checked.checkedSubMixedBits a b)) x k ⟨hden, hk⟩ hprod

end JuliaLean.Proofs.base.rational.Layer17

namespace JuliaLean.Proofs.base.rational.Layer17
open JuliaLean JuliaLean.base.rational Layer4
open JuliaLean.Proofs.base.rational.ComparisonAndRoundingLemmas
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
private theorem mixed_chop_eq (sub : Bool) (t s : IntTy)
    (a : JInt (t.promote s)) (b : JInt t)
    (hb : (t.promote s).min ≤ b.val ∧ b.val ≤ (t.promote s).max) :
    Layer6.castInteger (Layer6.promote_absorption_proven t s).2.2.1
      (if sub then JuliaLean.base.checked.checkedSubMixedBits a b
      else JuliaLean.base.checked.checkedAddMixedBits a b) =
    (if sub then JuliaLean.base.checked.checkedSubBits a ⟨b.val, hb⟩
      else JuliaLean.base.checked.checkedAddBits a ⟨b.val, hb⟩) := by
  have hAbs := (Layer6.promote_absorption_proven t s).2.2.1
  have ha := a.property
  cases sub <;>
    simp [JuliaLean.base.checked.checkedAddMixedBits, JuliaLean.base.checked.checkedSubMixedBits,
      JuliaLean.base.checked.checkedAddPromoted, JuliaLean.base.checked.checkedSubPromoted,
      JuliaLean.base.checked.promoteBits, JInt.convert, hAbs, ha, hb, Layer6.castInteger]
  all_goals
    have map_id {α : Type} (e : Except JlError α) : Except.map id e = e := by cases e <;> rfl
    cases t <;> cases s <;> change Except.map id _ = _
    all_goals exact map_id _

private theorem scalar_late_outcomes (sub : Bool) (t s : IntTy)
    (x : Rat t) (k : JInt s) (hx : Normalized x)
    (hd : (IntegerParameters.bits (t.promote s)).fits x.den.val)
    (hk : (IntegerParameters.bits (t.promote s)).fits k.val)
    (hp : (IntegerParameters.bits (t.promote s)).fits (x.den.val*k.val))
    (hn : (IntegerParameters.bits (t.promote s)).fits x.num.val) :
    let p := IntegerParameters.bits (t.promote s)
    let result := if sub then x.den.val*k.val-x.num.val else x.den.val*k.val+x.num.val
    let run := integerRationalOpSource (Layer6.nativePromotion t s)
      (fun a b => Layer6.castInteger (Layer6.promote_absorption_proven t s).2.2.1
        (if sub then JuliaLean.base.checked.checkedSubMixedBits a b
        else JuliaLean.base.checked.checkedAddMixedBits a b)) k x
    (¬ p.fits result → JuliaLean.Statements.rational.Layer17.HasError run) ∧
    (p.fits result → ExactResult p run result x.den.val) := by
  intro p result run
  let m : PromotionParameters (.bits t) (.bits s) (.bits (t.promote s)) := .bits t s
  obtain ⟨a, ha, hav⟩ := ((prom_checkedMulXY_spec m x.den k).2 ⟨hd,hk⟩).1 hp
  change a.val = x.den.val*k.val at hav
  have ha' : (Layer6.nativePromotion t s).checkedMulXY x.den k = .ok a := ha
  have hchop := mixed_chop_eq sub t s a x.num hn
  let b : JInt (t.promote s) := ⟨x.num.val,hn⟩
  have hop : JuliaLean.Proofs.base.checked.ExactOrOverflow
      (if sub then JuliaLean.base.checked.checkedSubBits a b
        else JuliaLean.base.checked.checkedAddBits a b) result := by
    cases sub
    · simpa only [Bool.false_eq_true, ↓reduceIte, result, hav] using
        JuliaLean.Proofs.base.checked.addExact (t.promote s) a b
    · simpa only [↓reduceIte, result, hav] using
        JuliaLean.Proofs.base.checked.subExact (t.promote s) a b
  unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at hop
  constructor
  · intro hnot
    change ¬ ((t.promote s).min ≤ result ∧ result ≤ (t.promote s).max) at hnot
    rw [if_neg hnot] at hop
    cases hc : (if sub then JuliaLean.base.checked.checkedSubBits a b
        else JuliaLean.base.checked.checkedAddBits a b) with
    | error e =>
      refine ⟨e, ?_⟩
      simp [run, integerRationalOpSource, ha', hchop, show
        (if sub then JuliaLean.base.checked.checkedSubBits a ⟨x.num.val, hn⟩
        else JuliaLean.base.checked.checkedAddBits a ⟨x.num.val, hn⟩) = .error e from hc]
    | ok z => rw [hc] at hop; contradiction
  · intro hfit
    change (t.promote s).min ≤ result ∧ result ≤ (t.promote s).max at hfit
    rw [if_pos hfit] at hop
    obtain ⟨n,hcall,hnval⟩ := hop
    obtain ⟨d,hdcall,hdval⟩ := prom_promotePX_spec m n x.den hd
    have hdcall' : (Layer6.nativePromotion t s).promotePX n x.den = .ok (n,d) := hdcall
    have hrun : run = .ok ⟨n,d⟩ := by
      simp [run, integerRationalOpSource, ha', hchop, show
        (if sub then JuliaLean.base.checked.checkedSubBits a ⟨x.num.val, hn⟩
        else JuliaLean.base.checked.checkedAddBits a ⟨x.num.val, hn⟩) = .ok n from hcall,
        unsafeRationalPromoteSource, hdcall', unsafeRationalSameSource_pair]
    change d.val = x.den.val at hdval
    refine ⟨⟨n,d⟩,hrun,?_,?_,?_,?_⟩
    · change 0 ≤ d.val ∧ Nat.gcd n.val.natAbs d.val.natAbs = 1
      rw [hnval,hdval]
      refine ⟨hx.1,?_⟩
      cases sub
      · have hg := gcd_sub_mul_coprime x.num.val x.den.val (-k.val) hx.2
        simpa [result, Int.mul_neg, Int.sub_neg, Int.add_comm] using hg
      · have hg := gcd_sub_mul_coprime x.num.val x.den.val k.val hx.2
        have heq : x.den.val*k.val-x.num.val = -(x.num.val-x.den.val*k.val) := by omega
        simpa [result,heq,Int.natAbs_neg] using hg
    · change n.val*x.den.val = result*d.val
      rw [hnval,hdval]
    · change x.den.val ≠ 0 → d.val > 0
      rw [hdval]; have := hx.1; omega
    · intro hd0
      change d.val = 0 ∧ intSign n.val = intSign result
      exact ⟨hdval.trans hd0,congrArg intSign hnval⟩

private theorem mixed_mul_eq (t s : IntTy)
    (a : JInt (t.promote s)) (b : JInt t)
    (hb : (t.promote s).min ≤ b.val ∧ b.val ≤ (t.promote s).max) :
    (Layer6.nativePromotion t s).checkedMulPX a b =
      JuliaLean.base.checked.checkedMulBits a ⟨b.val,hb⟩ := by
  have hAbs := (Layer6.promote_absorption_proven t s).2.2.1
  have ha := a.property
  simp [Layer6.nativePromotion, Layer6.castInteger,
    JuliaLean.base.checked.checkedMulMixedBits, JuliaLean.base.checked.checkedMulPromoted,
    JuliaLean.base.checked.promoteBits, JInt.convert, hAbs, ha, hb]
  have map_id {α : Type} (e : Except JlError α) : Except.map id e = e := by cases e <;> rfl
  cases t <;> cases s <;> change Except.map id _ = _
  all_goals exact map_id _

private theorem mul_left_nonzero (t s : IntTy) (x : Rat t) (k : JInt s)
    (hx : Normalized x)
    (hk : (IntegerParameters.bits (t.promote s)).fits k.val)
    (hd : (IntegerParameters.bits (t.promote s)).fits x.den.val)
    (hg : (Nat.gcd k.val.natAbs x.den.val.natAbs : Int) ≠ 0) :
    let p := IntegerParameters.bits (t.promote s)
    let g : Int := Nat.gcd k.val.natAbs x.den.val.natAbs
    let run := mulIntRatSource (Layer6.nativePromotion t s) promoteIntegerPairYX (dg p p) k x
    (¬ p.fits x.num.val → JuliaLean.Statements.rational.Layer17.HasError run) ∧
    (p.fits x.num.val →
      (p.fits (k.val.tdiv g*x.num.val) → ExactResult p run (k.val*x.num.val) x.den.val) ∧
      (¬ p.fits (k.val.tdiv g*x.num.val) → JuliaLean.Statements.rational.Layer17.HasError run)) := by
  intro p g run
  let kp : JInt (t.promote s) := ⟨k.val,hk⟩
  let dp : JInt (t.promote s) := ⟨x.den.val,hd⟩
  have hprom : promoteIntegerPairYX k x.den = .ok (kp,dp) := by
    simp [promoteIntegerPairYX, JuliaLean.Proofs.base.rational.CoreLemmas.convert_of_fits hk,
      JuliaLean.Proofs.base.rational.CoreLemmas.convert_of_fits hd, kp, dp]
  obtain ⟨a,b,hdg,hav,hbv,haabs,hbabs,hcop,hamul,hbmul,_,_,_⟩ :=
    (JuliaLean.Proofs.base.rational.DivGcdCtorLemmas.dgBits_spec kp dp).2 hg
  have hbase : run = (do
      let n ← (Layer6.nativePromotion t s).checkedMulPX a x.num
      pure (unsafeRationalSameSource n b)) := by
    simp [run,mulIntRatSource,hprom,show dg p p = JuliaLean.Proofs.base.rational.DivGcdCtorLemmas.dgBits from rfl,hdg]
  change a.val = k.val.tdiv g at hav
  change b.val = x.den.val.tdiv g at hbv
  change a.val*g = k.val at hamul
  change b.val*g = x.den.val at hbmul
  have hgpos : 0 < g := by dsimp [g]; omega
  constructor
  · intro hn
    have hAbs := (Layer6.promote_absorption_proven t s).2.2.1
    have ha := a.property
    have hnot : ¬ ((t.promote s).min ≤ x.num.val ∧ x.num.val ≤ (t.promote s).max) := hn
    refine ⟨.inexactError (t.promote s).name,?_⟩
    simp [hbase,Layer6.nativePromotion,Layer6.castInteger,
      JuliaLean.base.checked.checkedMulMixedBits,JuliaLean.base.checked.checkedMulPromoted,
      JuliaLean.base.checked.promoteBits,JInt.convert,hAbs,ha,hnot]
  · intro hn
    have hm := JuliaLean.Proofs.base.checked.mulExact (t.promote s) a ⟨x.num.val,hn⟩
    unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at hm
    rw [hav] at hm
    rw [hbase,mixed_mul_eq t s a x.num hn]
    constructor
    · intro hfit
      change (t.promote s).min ≤ k.val.tdiv g*x.num.val ∧ k.val.tdiv g*x.num.val ≤ (t.promote s).max at hfit
      rw [if_pos hfit] at hm
      obtain ⟨n,hncall,hnval⟩ := hm
      refine ⟨⟨n,b⟩,by simp [hncall,unsafeRationalSameSource_pair],?_⟩
      have hbnn : 0 ≤ b.val := by
        have h := (JuliaLean.Proofs.base.int.tdiv_between x.den.val g hgpos).1 hx.1
        rw [hbv]; exact h.1
      have hnorm : Canonical p (⟨n,b⟩ : Rational (JInt (t.promote s))) := by
        change 0 ≤ b.val ∧ Nat.gcd n.val.natAbs b.val.natAbs = 1
        refine ⟨hbnn,?_⟩
        rw [hnval,← hav,Int.natAbs_mul]
        exact Nat.Coprime.mul_left hcop
          (Nat.Coprime.coprime_dvd_right (by
            rw [hbabs]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)) hx.2)
      have hrep : Represents p (⟨n,b⟩ : Rational (JInt (t.promote s))) n.val b.val :=
        ⟨hnorm,rfl,fun hz => by change 0 < b.val; omega,fun hz => ⟨hz,rfl⟩⟩
      have hscaled := represents_scale_pos hgpos hrep
      have hnscale : n.val*g = k.val*x.num.val := by
        rw [hnval,← hav,Int.mul_right_comm a.val x.num.val g,hamul]
      simpa only [hnscale,hbmul] using hscaled
    · intro hnot
      change ¬ ((t.promote s).min ≤ k.val.tdiv g*x.num.val ∧ k.val.tdiv g*x.num.val ≤ (t.promote s).max) at hnot
      rw [if_neg hnot] at hm
      cases hc : JuliaLean.base.checked.checkedMulBits a ⟨x.num.val,hn⟩ with
      | error e => exact ⟨e,by simp [hc]⟩
      | ok z => rw [hc] at hm; contradiction

theorem mixed_left_value_proven : JuliaLean.Statements.rational.Layer17.mixed_left_value := by
  intro t s x k hx p prom addL subL mulL prod g
  have hearly := integer_left_add_sub_early_errors t s x k
  have hnum := integer_left_add_sub_num_errors t s x k
  refine ⟨⟨?_,?_⟩,integer_left_mul_promotion_error t s x k,?_⟩
  · refine ⟨hearly.1.1,hearly.1.2,hnum.1,?_,?_⟩
    · intro hd hk hp hn hr
      exact (scalar_late_outcomes false t s x k hx hd hk hp hn).1 hr
    · intro hd hk hp hn hr
      exact (scalar_late_outcomes false t s x k hx hd hk hp hn).2 hr
  · refine ⟨hearly.2.1,hearly.2.2,hnum.2,?_,?_⟩
    · intro hd hk hp hn hr
      exact (scalar_late_outcomes true t s x k hx hd hk hp hn).1 hr
    · intro hd hk hp hn hr
      exact (scalar_late_outcomes true t s x k hx hd hk hp hn).2 hr
  · intro hk hd
    exact ⟨integer_left_mul_gcd_zero_error t s x k,
      fun hg => mul_left_nonzero t s x k hx hk hd hg⟩

end JuliaLean.Proofs.base.rational.Layer17
