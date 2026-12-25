import JuliaLean.Proofs.base.rational.Fma

namespace JuliaLean.Proofs.base.rational.MixedProof
set_option maxRecDepth 4096
open JuliaLean JuliaLean.base.rational Layer4
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
open JuliaLean.Proofs.base.int
private theorem native_mulXP_eq (t s : IntTy) (a : JInt t) (b : JInt (t.promote s))
    (ha : (t.promote s).min ≤ a.val ∧ a.val ≤ (t.promote s).max) :
    (Layer6.nativePromotion t s).checkedMulXP a b =
      (PromotionParameters.bits t s).prom.checkedMulXP a b := by
  have hAbs := (Layer6.promote_absorption_proven t s).1
  have hb := b.property
  simp [Layer6.nativePromotion,Layer6.castInteger,
    JuliaLean.base.checked.checkedMulMixedBits,JuliaLean.base.checked.checkedMulPromoted,
    JuliaLean.base.checked.promoteBits,PromotionParameters.prom,jintPromoteOps,
    JInt.convert,hAbs,ha,hb,JuliaLean.base.rational.checkedMul,Bind.bind,Except.bind]
  have map_id {α : Type} (e : Except JlError α) : Except.map id e = e := by cases e <;> rfl
  cases t <;> cases s <;> change Except.map id _ = _
  all_goals exact map_id _
private theorem native_mulPY_eq (t s : IntTy) (a : JInt (t.promote s)) (b : JInt s)
    (hb : (t.promote s).min ≤ b.val ∧ b.val ≤ (t.promote s).max) :
    (Layer6.nativePromotion t s).checkedMulPY a b =
      (PromotionParameters.bits t s).prom.checkedMulPY a b := by
  have hAbs := (Layer6.promote_absorption_proven t s).2.2.2
  have ha := a.property
  have hwb : JInt.wrap (t.promote s) b.val = ⟨b.val,hb⟩ :=
    Subtype.ext (wrapInt_of_inRange _ _ hb)
  simp [Layer6.nativePromotion,Layer6.castInteger,
    JuliaLean.base.checked.checkedMulMixedBits,JuliaLean.base.checked.checkedMulPromoted,
    JuliaLean.base.checked.promoteBits,PromotionParameters.prom,jintPromoteOps,
    JInt.convert,hAbs,ha,hb,hwb,JuliaLean.base.rational.checkedMul]
  have map_id {α : Type} (e : Except JlError α) : Except.map id e = e := by cases e <;> rfl
  cases t <;> cases s <;> change Except.map id _ = _
  all_goals exact map_id _
private theorem native_divInt_eq (t s : IntTy) (k : JInt t) (y : Rat s)
    (hy : Normalized y) :
    divIntRatSource (Layer6.nativePromotion t s) (dg (.bits (t.promote s)) (.bits (t.promote s))) k y =
    divIntRatSource (PromotionParameters.bits t s).prom (dg (.bits (t.promote s)) (.bits (t.promote s))) k y := by
  have hd : (t.promote s).min ≤ y.den.val ∧ y.den.val ≤ (t.promote s).max :=
    ⟨Int.le_trans (min_le_zero _) hy.1,Int.le_trans y.den.property.2 (max_le_promote_right t s)⟩
  have heq := native_mulPY_eq t s
  unfold divIntRatSource
  simp only [heq _ y.den hd]
  rfl

theorem public_integer_left_proven : JuliaLean.Statements.rational.Layer21.public_integer_left := by
  exact Layer17.mixed_left_value_proven

theorem public_integer_left_quotient_proven : JuliaLean.Statements.rational.Layer21.public_integer_left_quotient := by
  intro s t k y hy p run slashRun cv g dn dd safe
  have heq := native_divInt_eq s t k y hy
  have h := integer_rational_exact_aux (.bits s) (.bits t) (.bits (s.promote t)) (.bits s t) k y hy
  change (¬ cv → _) ∧ (cv → g = 0 → _) ∧ (cv → g ≠ 0 → _) ∧ (cv → g ≠ 0 → _) at h
  have hrun : run = divIntRatSource (PromotionParameters.bits s t).prom (dg p p) k y := heq
  have hslash : slashRun = run := rfl
  rw [hslash]
  refine ⟨?_,?_,?_⟩
  · intro hn
    obtain ⟨msg,he⟩ := h.1 hn
    exact ⟨⟨.inexactError msg,hrun.trans he⟩,⟨.inexactError msg,hrun.trans he⟩⟩
  · intro hc hg
    have he := h.2.1 hc hg
    exact ⟨⟨.divideError,hrun.trans he⟩,⟨.divideError,hrun.trans he⟩⟩
  · intro hc hg
    refine ⟨fun hs => ?_,fun hn => ?_⟩
    · have hh := h.2.2.1 hc hg hs
      rw [← hrun] at hh
      exact ⟨hh,hh⟩
    · obtain ⟨msg,he⟩ := h.2.2.2 hc hg hn
      exact ⟨⟨.overflowError msg,hrun.trans he⟩,⟨.overflowError msg,hrun.trans he⟩⟩

private theorem chopX_eq (sub : Bool) (t s : IntTy)
    (a : JInt t) (b : JInt (t.promote s))
    (ha : (t.promote s).min ≤ a.val ∧ a.val ≤ (t.promote s).max) :
    Layer6.castInteger (Layer6.promote_absorption_proven t s).1
      (if sub then JuliaLean.base.checked.checkedSubMixedBits a b
      else JuliaLean.base.checked.checkedAddMixedBits a b) =
    (if sub then JuliaLean.base.checked.checkedSubBits ⟨a.val,ha⟩ b
      else JuliaLean.base.checked.checkedAddBits ⟨a.val,ha⟩ b) := by
  have hAbs := (Layer6.promote_absorption_proven t s).1
  have hb := b.property
  cases sub <;> simp [JuliaLean.base.checked.checkedAddMixedBits,
    JuliaLean.base.checked.checkedSubMixedBits,JuliaLean.base.checked.checkedAddPromoted,
    JuliaLean.base.checked.checkedSubPromoted,JuliaLean.base.checked.promoteBits,
    JInt.convert,hAbs,ha,hb,Layer6.castInteger]
  all_goals
    have map_id {α : Type} (e : Except JlError α) : Except.map id e = e := by cases e <;> rfl
    cases t <;> cases s <;> change Except.map id _ = _
    all_goals exact map_id _

private theorem scalar_outcome (sub : Bool) (t s : IntTy) (x : Rat t) (k : JInt s)
    (hx : Normalized x) :
    let p := IntegerParameters.bits (t.promote s)
    let run := rationalIntegerOpSource (Layer6.nativePromotion t s)
      (fun a b => Layer6.castInteger (Layer6.promote_absorption_proven t s).1
        (if sub then JuliaLean.base.checked.checkedSubMixedBits a b
          else JuliaLean.base.checked.checkedAddMixedBits a b)) x k
    JuliaLean.Statements.rational.Layer21.ScalarOutcome p run x.num.val x.den.val k.val
      (x.den.val*k.val) (if sub then x.num.val-x.den.val*k.val else x.num.val+x.den.val*k.val) := by
  intro p run
  let m : PromotionParameters (.bits t) (.bits s) p := .bits t s
  have hm := prom_checkedMulXY_spec m x.den k
  unfold JuliaLean.Statements.rational.Layer21.ScalarOutcome
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hn
    obtain ⟨msg,he⟩ := hm.1 hn
    have he' : (Layer6.nativePromotion t s).checkedMulXY x.den k = .error (.inexactError msg) := he
    exact ⟨.inexactError msg,by simp [run,rationalIntegerOpSource,he']⟩
  · intro hd hk hn
    obtain ⟨msg,he⟩ := (hm.2 ⟨hd,hk⟩).2 hn
    have he' : (Layer6.nativePromotion t s).checkedMulXY x.den k = .error (.overflowError msg) := he
    exact ⟨.overflowError msg,by simp [run,rationalIntegerOpSource,he']⟩
  · intro hd hk hp hn
    obtain ⟨a,ha,hav⟩ := (hm.2 ⟨hd,hk⟩).1 hp
    have ha' : (Layer6.nativePromotion t s).checkedMulXY x.den k = .ok a := ha
    have hAbs := (Layer6.promote_absorption_proven t s).1
    have haFit := a.property
    change ¬ ((t.promote s).min ≤ x.num.val ∧ x.num.val ≤ (t.promote s).max) at hn
    refine ⟨.inexactError (t.promote s).name,?_⟩
    cases sub <;> simp [run,rationalIntegerOpSource,ha',Layer6.castInteger,
      JuliaLean.base.checked.checkedAddMixedBits,JuliaLean.base.checked.checkedSubMixedBits,
      JuliaLean.base.checked.checkedAddPromoted,JuliaLean.base.checked.checkedSubPromoted,
      JuliaLean.base.checked.promoteBits,JInt.convert,hAbs,haFit,hn]
  all_goals
    intro hd hk hp hn hr
    obtain ⟨a,ha,hav⟩ := (hm.2 ⟨hd,hk⟩).1 hp
    have ha' : (Layer6.nativePromotion t s).checkedMulXY x.den k = .ok a := ha
    change a.val = x.den.val*k.val at hav
    have hc := chopX_eq sub t s x.num a hn
    let num : JInt (t.promote s) := ⟨x.num.val,hn⟩
    have hop : JuliaLean.Proofs.base.checked.ExactOrOverflow
        (if sub then JuliaLean.base.checked.checkedSubBits num a
        else JuliaLean.base.checked.checkedAddBits num a)
        (if sub then x.num.val-x.den.val*k.val else x.num.val+x.den.val*k.val) := by
      cases sub
      · simpa only [Bool.false_eq_true,↓reduceIte,hav] using JuliaLean.Proofs.base.checked.addExact _ num a
      · simpa only [↓reduceIte,hav] using JuliaLean.Proofs.base.checked.subExact _ num a
    unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at hop
  · change ¬ ((t.promote s).min ≤ _ ∧ _ ≤ (t.promote s).max) at hr
    rw [if_neg hr] at hop
    cases he : (if sub then JuliaLean.base.checked.checkedSubBits num a
        else JuliaLean.base.checked.checkedAddBits num a) with
    | error e => exact ⟨e,by simp [run,rationalIntegerOpSource,ha',hc,show
        (if sub then JuliaLean.base.checked.checkedSubBits ⟨x.num.val,hn⟩ a
        else JuliaLean.base.checked.checkedAddBits ⟨x.num.val,hn⟩ a) = .error e from he]⟩
    | ok n => rw [he] at hop; contradiction
  · change (t.promote s).min ≤ _ ∧ _ ≤ (t.promote s).max at hr
    rw [if_pos hr] at hop
    obtain ⟨n,hncall,hnval⟩ := hop
    obtain ⟨d,hdcall,hdval⟩ := prom_promotePX_spec m n x.den hd
    have hdcall' : (Layer6.nativePromotion t s).promotePX n x.den = .ok (n,d) := hdcall
    have hrun : run = .ok ⟨n,d⟩ := by
      simp [run,rationalIntegerOpSource,ha',hc,show
        (if sub then JuliaLean.base.checked.checkedSubBits ⟨x.num.val,hn⟩ a
        else JuliaLean.base.checked.checkedAddBits ⟨x.num.val,hn⟩ a) = .ok n from hncall,
        unsafeRationalPromoteSource,hdcall',unsafeRationalSameSource_pair]
    change d.val = x.den.val at hdval
    refine ⟨⟨n,d⟩,hrun,?_,?_,?_,?_⟩
    · change 0 ≤ d.val ∧ Nat.gcd n.val.natAbs d.val.natAbs = 1
      rw [hnval,hdval]
      refine ⟨hx.1,?_⟩
      cases sub
      · simpa [Int.mul_neg,Int.sub_neg] using gcd_sub_mul_coprime x.num.val x.den.val (-k.val) hx.2
      · exact gcd_sub_mul_coprime x.num.val x.den.val k.val hx.2
    · change n.val*x.den.val = _*d.val
      rw [hnval,hdval]
    · change x.den.val ≠ 0 → d.val > 0
      rw [hdval]; have := hx.1; omega
    · intro hd0
      change d.val = 0 ∧ intSign n.val = intSign _
      exact ⟨hdval.trans hd0,congrArg intSign hnval⟩

private theorem native_mulXP_num_error (t s : IntTy) (n : JInt t) (v : JInt (t.promote s))
    (hn : ¬ (IntegerParameters.bits (t.promote s)).fits n.val) :
    (Layer6.nativePromotion t s).checkedMulXP n v = .error (.inexactError (t.promote s).name) := by
  have hAbs := (Layer6.promote_absorption_proven t s).1
  have hv := v.property
  change ¬ ((t.promote s).min ≤ n.val ∧ n.val ≤ (t.promote s).max) at hn
  simp [Layer6.nativePromotion,Layer6.castInteger,
    JuliaLean.base.checked.checkedMulMixedBits,JuliaLean.base.checked.checkedMulPromoted,
    JuliaLean.base.checked.promoteBits,JInt.convert,hAbs,hv,hn]

private theorem native_mulXP_checked (t s : IntTy) (a : JInt t) (b : JInt (t.promote s)) :
    (Layer6.nativePromotion t s).checkedMulXP a b =
      (PromotionParameters.bits t s).prom.checkedMulXP a b := by
  by_cases ha : (t.promote s).min ≤ a.val ∧ a.val ≤ (t.promote s).max
  · exact native_mulXP_eq t s a b ha
  · rw [native_mulXP_num_error t s a b ha]
    change _ = (JInt.convert (t.promote s).name (t.promote s) a.val >>= fun z => checkedMul z b)
    rw [convert_of_not_fits ha]
    rfl

private theorem scalarChop_checked (sub : Bool) (t s : IntTy)
    (a : JInt t) (b : JInt (t.promote s)) :
    Layer6.castInteger (Layer6.promote_absorption_proven t s).1
      (if sub then JuliaLean.base.checked.checkedSubMixedBits a b
      else JuliaLean.base.checked.checkedAddMixedBits a b) =
    (do
      let z ← JInt.convert (t.promote s).name (t.promote s) a.val
      if sub then JuliaLean.base.checked.checkedSubBits z b
      else JuliaLean.base.checked.checkedAddBits z b) := by
  by_cases ha : (t.promote s).min ≤ a.val ∧ a.val ≤ (t.promote s).max
  · rw [chopX_eq sub t s a b ha, convert_of_fits ha]
    rfl
  · have hAbs := (Layer6.promote_absorption_proven t s).1
    simp [Layer6.castInteger, JuliaLean.base.checked.checkedAddMixedBits,
      JuliaLean.base.checked.checkedSubMixedBits, JuliaLean.base.checked.checkedAddPromoted,
      JuliaLean.base.checked.checkedSubPromoted, JuliaLean.base.checked.promoteBits,
      JInt.convert, hAbs, ha, Bind.bind, Except.bind]

private theorem mul_scalar_contract (t s : IntTy) (x : Rat t) (k : JInt s)
    (hx : Normalized x) :
    let p := IntegerParameters.bits (t.promote s)
    let cv := p.fits x.num.val ∧ p.fits x.den.val ∧ p.fits k.val
    let g : Int := Nat.gcd x.den.val.natAbs k.val.natAbs
    let n := x.num.val*k.val.tdiv g
    let d := x.den.val.tdiv g
    let run := mulRatIntSource (Layer6.nativePromotion t s) (dg p p) x k
    (¬ cv → JuliaLean.Statements.rational.Layer21.HasError run) ∧
    (cv → g = 0 → JuliaLean.Statements.rational.Layer21.HasError run) ∧
    (cv → g ≠ 0 →
      (FitsPair p n d → ExactResult p run (x.num.val*k.val) x.den.val) ∧
      (¬ FitsPair p n d → JuliaLean.Statements.rational.Layer21.HasError run)) := by
  intro p cv g n d run
  let m : PromotionParameters (.bits t) (.bits s) p := .bits t s
  have hprom := prom_promote_spec m x.den k
  refine ⟨?_,?_,?_⟩
  · intro hnot
    by_cases hpair : FitsPair p x.den.val k.val
    · obtain ⟨a,b,hp,_,_⟩ := hprom.1 hpair
      cases hgcall : dg p p a b with
      | error e => exact ⟨e,by simp [run,mulRatIntSource,show
          (Layer6.nativePromotion t s).promote x.den k = .ok (a,b) from hp,hgcall]⟩
      | ok ab =>
        have hn : ¬ p.fits x.num.val := fun h => hnot ⟨h,hpair.1,hpair.2⟩
        exact ⟨.inexactError (t.promote s).name,by
          simp [run,mulRatIntSource,show (Layer6.nativePromotion t s).promote x.den k = .ok (a,b) from hp,
            hgcall,native_mulXP_num_error t s x.num ab.2 hn]⟩
    · obtain ⟨msg,he⟩ := hprom.2 hpair
      exact ⟨.inexactError msg,by simp [run,mulRatIntSource,show
        (Layer6.nativePromotion t s).promote x.den k = .error (.inexactError msg) from he]⟩
  · intro hc hg0
    obtain ⟨a,b,hp,ha,hb⟩ := hprom.1 ⟨hc.2.1,hc.2.2⟩
    change a.val = x.den.val at ha
    change b.val = k.val at hb
    have hg : (Nat.gcd a.val.natAbs b.val.natAbs : Int) = 0 := by rw [ha,hb]; exact hg0
    exact ⟨.divideError,by simp [run,mulRatIntSource,show
      (Layer6.nativePromotion t s).promote x.den k = .ok (a,b) from hp,
      show dg p p = dgBits from rfl,(dgBits_spec a b).1 hg]⟩
  · intro hc hgnz
    obtain ⟨a,b,hp,ha,hb⟩ := hprom.1 ⟨hc.2.1,hc.2.2⟩
    change a.val = x.den.val at ha
    change b.val = k.val at hb
    have hg : (Nat.gcd a.val.natAbs b.val.natAbs : Int) = g := by dsimp [g]; rw [ha,hb]
    obtain ⟨ad,bn,hdg,had,hbn,hadabs,hbnabs,hcop,ham,hbm,_,_,_⟩ :=
      (dgBits_spec a b).2 (by rw [hg]; exact hgnz)
    rw [hg,ha] at had ham
    rw [hg,hb] at hbn hbm
    have hbase : run = (do
        let num ← m.prom.checkedMulXP x.num bn
        pure (unsafeRationalSameSource num ad)) := by
      simp [run,mulRatIntSource,show (Layer6.nativePromotion t s).promote x.den k = .ok (a,b) from hp,
        show dg p p = dgBits from rfl,hdg,native_mulXP_eq t s x.num bn hc.1,m]
    have hm := prom_checkedMulXP_spec m x.num bn hc.1
    change (p.fits (x.num.val*bn.val) → ∃ r,
      m.prom.checkedMulXP x.num bn = .ok r ∧ r.val = x.num.val*bn.val) ∧
      (¬ p.fits (x.num.val*bn.val) → _) at hm
    rw [hbn] at hm
    have hgpos : 0 < g := by dsimp [g]; omega
    have hadd : p.fits d := by
      change (t.promote s).min ≤ x.den.val.tdiv g ∧ x.den.val.tdiv g ≤ (t.promote s).max
      rw [← had]; exact ad.property
    constructor
    · intro hfit
      obtain ⟨num,hnum,hnval⟩ := hm.1 hfit.1
      refine ⟨⟨num,ad⟩,by simp [hbase,hnum,unsafeRationalSameSource_pair],?_⟩
      have hdnn : 0 ≤ ad.val := by rw [had]; exact ((tdiv_between x.den.val g hgpos).1 hx.1).1
      have hnorm : Canonical p (⟨num,ad⟩ : Rat (t.promote s)) := by
        change 0 ≤ ad.val ∧ Nat.gcd num.val.natAbs ad.val.natAbs = 1
        refine ⟨hdnn,?_⟩
        rw [hnval,← hbn,Int.natAbs_mul]
        exact Nat.Coprime.mul_left
          (Nat.Coprime.coprime_dvd_right (by
            rw [hadabs,ha]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) hx.2)
          (Nat.Coprime.symm hcop)
      have hrep : Represents p (⟨num,ad⟩ : Rat (t.promote s)) num.val ad.val :=
        ⟨hnorm,rfl,fun hn => by change 0 < ad.val; omega,fun hz => ⟨hz,rfl⟩⟩
      have hs := represents_scale_pos hgpos hrep
      have hnscale : num.val*g = x.num.val*k.val := by rw [hnval,← hbn,Int.mul_assoc,hbm]
      simpa only [hnscale,ham] using hs
    · intro hnot
      have hn : ¬ p.fits n := fun h => hnot ⟨h,hadd⟩
      obtain ⟨msg,he⟩ := hm.2 hn
      exact ⟨.overflowError msg,by simp [hbase,he]⟩

private theorem checkedDen_exact (t : IntTy) (ops : RatIntOps (JInt t))
    (hsign : ops.signbit = (jintOps t).signbit)
    (hneg : ops.checkedNeg = (jintOps t).checkedNeg) (n d : JInt t)
    (hcop : Nat.gcd n.val.natAbs d.val.natAbs = 1) :
    let safe := d.val < 0 → FitsPair (.bits t) (-n.val) (-d.val)
    (safe → ExactResult (.bits t) (checkedDenSameSource ops n d) n.val d.val) ∧
    (¬ safe → JuliaLean.Statements.rational.Layer21.HasError (checkedDenSameSource ops n d)) := by
  intro safe
  have h := checkedDenBits_spec ops hsign hneg n d
  by_cases hd : d.val < 0
  · refine ⟨fun hs => ?_,fun hn => ?_⟩
    · obtain ⟨q,hq,hqd,hqn,hqdv⟩ := h.2.1 hd (hs hd).2 (hs hd).1
      refine ⟨q,hq,?_,?_,fun _ => hqd,fun hz => by omega⟩
      · change 0 ≤ q.den.val ∧ Nat.gcd q.num.val.natAbs q.den.val.natAbs = 1
        refine ⟨by omega,?_⟩
        rw [hqn,hqdv,Int.natAbs_neg,Int.natAbs_neg]; exact hcop
      · change q.num.val*d.val = n.val*q.den.val
        rw [hqn,hqdv,Int.neg_mul,Int.mul_neg]
    · have hn' : ¬ FitsPair (.bits t) (-n.val) (-d.val) := fun hh => hn (fun _ => hh)
      have hb : (¬ (t.min ≤ -d.val ∧ -d.val ≤ t.max)) ∨ ¬ (t.min ≤ -n.val ∧ -n.val ≤ t.max) := by
        by_cases hd : t.min ≤ -d.val ∧ -d.val ≤ t.max
        · exact Or.inr (fun h => hn' ⟨h,hd⟩)
        · exact Or.inl hd
      obtain ⟨msg,he⟩ := h.2.2 hd hb
      exact ⟨.overflowError msg,he⟩
  · refine ⟨fun _ => ?_,fun hn => False.elim (hn (fun hh => False.elim (hd hh)))⟩
    have hnn : 0 ≤ d.val := by omega
    exact ⟨⟨n,d⟩,h.1 hnn,⟨hnn,hcop⟩,rfl,fun hz => by change d.val > 0; omega,
      fun hz => ⟨hz,rfl⟩⟩

private theorem div_scalar_contract (t s : IntTy) (x : Rat t) (k : JInt s) (hx : Normalized x) :
    let p := IntegerParameters.bits (t.promote s)
    let cv := p.fits x.num.val ∧ p.fits x.den.val ∧ p.fits k.val
    let g : Int := Nat.gcd x.num.val.natAbs k.val.natAbs
    let dn := x.num.val.tdiv g
    let dd := x.den.val*k.val.tdiv g
    let safe := p.fits dd ∧ (dd < 0 → FitsPair p (-dn) (-dd)) ∧
      (x.den.val = 0 ∧ k.val < 0 → p.fits (-dn))
    let num := if decide (x.den.val = 0 ∧ k.val < 0) then -x.num.val else x.num.val
    let run := divRatIntSource (Layer6.nativePromotion t s) (dg p p) x k
    (¬ cv → JuliaLean.Statements.rational.Layer21.HasError run) ∧
    (cv → g = 0 → JuliaLean.Statements.rational.Layer21.HasError run) ∧
    (cv → g ≠ 0 →
      (safe → ExactResult p run num (x.den.val*k.val)) ∧
      (¬ safe → JuliaLean.Statements.rational.Layer21.HasError run)) := by
  intro p cv g dn dd safe num run
  let m : PromotionParameters (.bits t) (.bits s) p := .bits t s
  have hd : p.fits x.den.val :=
    ⟨Int.le_trans (min_le_zero _) hx.1,Int.le_trans x.den.property.2 (max_le_promote_left t s)⟩
  have hp := prom_promote_spec m x.num k
  have hpr (a : JInt (t.promote s)) (b : JInt (t.promote s))
      (hh : m.prom.promote x.num k = .ok (a,b)) :
      (Layer6.nativePromotion t s).promote x.num k = .ok (a,b) := hh
  refine ⟨?_,?_,?_⟩
  · intro hn
    have hn' : ¬ FitsPair p x.num.val k.val := fun h => hn ⟨h.1,hd,h.2⟩
    obtain ⟨msg,he⟩ := hp.2 hn'
    exact ⟨.inexactError msg,by simp [run,divRatIntSource,show
      (Layer6.nativePromotion t s).promote x.num k = .error (.inexactError msg) from he]⟩
  · intro hc hg0
    obtain ⟨a,b,hp,ha,hb⟩ := hp.1 ⟨hc.1,hc.2.2⟩
    change a.val = x.num.val at ha
    change b.val = k.val at hb
    have hg : (Nat.gcd a.val.natAbs b.val.natAbs : Int) = 0 := by rw [ha,hb]; exact hg0
    exact ⟨.divideError,by simp [run,divRatIntSource,hpr a b hp,
      show dg p p = dgBits from rfl,(dgBits_spec a b).1 hg]⟩
  · intro hc hgnz
    obtain ⟨a,b,hp,ha,hb⟩ := hp.1 ⟨hc.1,hc.2.2⟩
    change a.val = x.num.val at ha
    change b.val = k.val at hb
    have hg : (Nat.gcd a.val.natAbs b.val.natAbs : Int) = g := by dsimp [g]; rw [ha,hb]
    obtain ⟨xn,yn,hdg,hxn,hyn,hxnabs,hynabs,hcop,hxm,hym,_,_,hsyn⟩ :=
      (dgBits_spec a b).2 (by rw [hg]; exact hgnz)
    rw [hg,ha] at hxn hxm
    rw [hg,hb] at hyn hym
    have hgpos : 0 < g := by dsimp [g]; omega
    have hneg : yn.val < 0 ↔ k.val < 0 := by
      rw [hb] at hsyn
      unfold intSign at hsyn
      split at hsyn <;> split at hsyn <;> omega
    let flip := x.den.val = 0 ∧ k.val < 0
    have hflip : ((Layer6.nativePromotion t s).opsX.iszero x.den &&
        (Layer6.nativePromotion t s).opsP.signbit yn) = decide flip := by
      change (decide (x.den.val = 0) && decide (yn.val < 0)) = decide flip
      simp only [Bool.and_eq_decide,hneg,decide_eq_true_eq]; rfl
    have hbase : run = (do
        let n ← (if decide flip then (jintOps (t.promote s)).checkedNeg xn else pure xn)
        let d ← m.prom.checkedMulXP x.den yn
        checkedDenSameSource (Layer6.nativePromotion t s).opsP n d) := by
      simp only [run,divRatIntSource,hpr a b hp,Bind.bind,Except.bind,
        show dg p p = dgBits from rfl,hdg,hflip]
      by_cases hf : flip <;> simp only [hf,decide_true,decide_false,
        ite_true,ite_false,native_mulXP_eq t s x.den yn hd]
      all_goals rfl
    have hdd := prom_checkedMulXP_spec m x.den yn hd
    change (p.fits (x.den.val*yn.val) → ∃ r, m.prom.checkedMulXP x.den yn = .ok r ∧ r.val = x.den.val*yn.val) ∧
      (¬ p.fits (x.den.val*yn.val) → _) at hdd
    rw [hyn] at hdd
    have hnstep : (flip → p.fits (-dn)) →
        ∃ n, (if decide flip then (jintOps (t.promote s)).checkedNeg xn else pure xn) = .ok n ∧
          n.val = if flip then -dn else dn := by
      intro hs
      by_cases hf : flip
      · have hh := JuliaLean.Proofs.base.checked.negExact (t.promote s) xn
        unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at hh
        have hfit : (t.promote s).min ≤ -x.num.val.tdiv g ∧ -x.num.val.tdiv g ≤ (t.promote s).max := hs hf
        rw [hxn,if_pos hfit] at hh
        obtain ⟨n,hn,hnv⟩ := hh
        exact ⟨n,by simpa [hf,jintOps,JuliaLean.base.rational.checkedNeg] using hn,by simpa [hf] using hnv⟩
      · exact ⟨xn,by simp [hf],by simpa [hf] using hxn⟩
    have hfinish (n d : JInt (t.promote s)) (hnv : n.val = if flip then -dn else dn)
        (hdv : d.val = dd) :
        let norm := dd < 0 → FitsPair p (-dn) (-dd)
        (norm → ExactResult p (checkedDenSameSource (Layer6.nativePromotion t s).opsP n d) num (x.den.val*k.val)) ∧
        (¬ norm → JuliaLean.Statements.rational.Layer21.HasError
          (checkedDenSameSource (Layer6.nativePromotion t s).opsP n d)) := by
      intro norm
      have hflipdd : flip → dd = 0 := by intro hf; dsimp [dd]; rw [hf.1,Int.zero_mul]
      have hcop' : Nat.gcd n.val.natAbs d.val.natAbs = 1 := by
        rw [hnv,hdv]
        have hna : (if flip then -dn else dn).natAbs = dn.natAbs := by split <;> simp [Int.natAbs_neg]
        rw [hna]
        change Nat.gcd (x.num.val.tdiv g).natAbs (x.den.val*k.val.tdiv g).natAbs = 1
        rw [← hxn,← hyn,Int.natAbs_mul]
        exact Nat.Coprime.mul_right
          (Nat.Coprime.coprime_dvd_left (by rw [hxnabs,ha]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) hx.2)
          hcop
      have hncond : (d.val < 0 → FitsPair p (-n.val) (-d.val)) ↔ norm := by
        rw [hdv]
        constructor <;> intro hh hlt
        · have hf : ¬ flip := fun hf => by have := hflipdd hf; omega
          simpa only [hnv,if_neg hf] using hh hlt
        · have hf : ¬ flip := fun hf => by have := hflipdd hf; omega
          simpa only [hnv,if_neg hf] using hh hlt
      have hcd := checkedDen_exact (t.promote s) (Layer6.nativePromotion t s).opsP rfl rfl n d hcop'
      refine ⟨fun hs => ?_,fun hn => hcd.2 (fun hh => hn (hncond.mp hh))⟩
      obtain ⟨q,hq,hr⟩ := hcd.1 (hncond.mpr hs)
      refine ⟨q,hq,?_⟩
      have hscaled := represents_scale_pos hgpos hr
      have hnscale : n.val*g = num := by
        change n.val*g = (if decide flip then -x.num.val else x.num.val)
        simp only [decide_eq_true_eq]
        have hdnmul : dn*g = x.num.val := by dsimp [dn]; rw [← hxn]; exact hxm
        rw [hnv]
        split <;> simp only [Int.neg_mul,hdnmul]
      have hdscale : d.val*g = x.den.val*k.val := by rw [hdv]; dsimp [dd]; rw [Int.mul_assoc,← hyn,hym]
      simpa only [hnscale,hdscale] using hscaled
    constructor
    · intro hs
      obtain ⟨n,hn,hnv⟩ := hnstep hs.2.2
      obtain ⟨d,hdcall,hdv⟩ := hdd.1 hs.1
      obtain ⟨q,hq,hr⟩ := (hfinish n d hnv hdv).1 hs.2.1
      exact ⟨q,by rw [hbase,hn]; simp [hdcall,hq],hr⟩
    · intro hnot
      by_cases hfirst : flip → p.fits (-dn)
      · obtain ⟨n,hn,hnv⟩ := hnstep hfirst
        by_cases hden : p.fits dd
        · obtain ⟨d,hdcall,hdv⟩ := hdd.1 hden
          have hnorm : ¬ (dd < 0 → FitsPair p (-dn) (-dd)) := fun h => hnot ⟨hden,h,hfirst⟩
          obtain ⟨e,he⟩ := (hfinish n d hnv hdv).2 hnorm
          exact ⟨e,by rw [hbase,hn]; simp [hdcall,he]⟩
        · obtain ⟨msg,he⟩ := hdd.2 hden
          exact ⟨.overflowError msg,by rw [hbase,hn]; simp [he]⟩
      · have hf : flip := Classical.byContradiction (fun hf => hfirst (fun h => False.elim (hf h)))
        have hn : ¬ p.fits (-dn) := fun h => hfirst (fun _ => h)
        have hh := JuliaLean.Proofs.base.checked.negExact (t.promote s) xn
        unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at hh
        have hn' : ¬ ((t.promote s).min ≤ -x.num.val.tdiv g ∧ -x.num.val.tdiv g ≤ (t.promote s).max) := hn
        rw [hxn,if_neg hn'] at hh
        cases hncall : JuliaLean.base.checked.checkedNegBits xn with
        | error e => exact ⟨e,by simp [hbase,hf,jintOps,JuliaLean.base.rational.checkedNeg,hncall]⟩
        | ok z => rw [hncall] at hh; contradiction

theorem public_scalar_arithmetic_proven : JuliaLean.Statements.rational.Layer21.public_scalar_arithmetic := by
  intro t s x k hx i j p cv prod ga gn mn md dn dd divNum addRun subRun mulRun divRun slashRun
  have ha := scalar_outcome false t s x k hx
  have hs := scalar_outcome true t s x k hx
  have hm := mul_scalar_contract t s x k hx
  have hd := div_scalar_contract t s x k hx
  refine ⟨⟨ha,hs⟩,?_,?_,?_,?_,?_⟩
  · intro hn
    exact ⟨hm.1 hn,(hd.1 hn),(hd.1 hn)⟩
  · exact hm.2.1
  · intro hc hg
    exact ⟨fun hn => False.elim (hn trivial),fun _ hf => ((hm.2.2 hc hg).1 hf),
      fun _ hn => ((hm.2.2 hc hg).2 hn)⟩
  · intro hc hg
    exact ⟨hd.2.1 hc hg,hd.2.1 hc hg⟩
  · intro hc hg
    exact ⟨fun hh => ⟨(hd.2.2 hc hg).1 hh,(hd.2.2 hc hg).1 hh⟩,
      fun hh => ⟨(hd.2.2 hc hg).2 hh,(hd.2.2 hc hg).2 hh⟩⟩

theorem scalar_arithmetic_bits (t s : IntTy) (x : Rat t) (k : JInt s) (hx : Normalized x) :
    let i := IntegerParameters.bits t
    let j := IntegerParameters.bits s
    let p := IntegerParameters.bits (t.promote s)
    let m : PromotionParameters i j p := .bits t s
    let cv := p.fits x.num.val ∧ p.fits x.den.val ∧ p.fits k.val
    let prod := x.den.val * k.val
    let ga : Int := Nat.gcd x.den.val.natAbs k.val.natAbs
    let gn : Int := Nat.gcd x.num.val.natAbs k.val.natAbs
    let mn := x.num.val * k.val.tdiv ga
    let md := x.den.val.tdiv ga
    let dn := x.num.val.tdiv gn
    let dd := x.den.val * k.val.tdiv gn
    let mulRun := mulRatIntSource m.prom (dg p p) x k
    let divRun := divRatIntSource m.prom (dg p p) x k
    let safe := p.fits dd ∧ (dd < 0 → FitsPair p (-dn) (-dd)) ∧
      (x.den.val = 0 ∧ k.val < 0 → p.fits (-dn))
    let divNum := if decide (x.den.val = 0 ∧ k.val < 0) then -x.num.val else x.num.val
    (JuliaLean.Statements.rational.Layer11.ScalarOutcome p
      (JuliaLean.Statements.rational.Layer11.scalarAdd m x k) x.num.val x.den.val k.val prod
      (x.num.val + prod) ∧
     JuliaLean.Statements.rational.Layer11.ScalarOutcome p
      (JuliaLean.Statements.rational.Layer11.scalarSub m x k) x.num.val x.den.val k.val prod
      (x.num.val - prod)) ∧
    (¬ cv → JuliaLean.Statements.rational.Layer11.HasError mulRun ∧
      JuliaLean.Statements.rational.Layer11.HasError divRun) ∧
    (cv → ga = 0 → JuliaLean.Statements.rational.Layer11.HasError mulRun) ∧
    (cv → ga ≠ 0 → JuliaLean.Statements.rational.Layer11.FiniteOutcome p mulRun
      (x.num.val * k.val) x.den.val True (FitsPair p mn md)) ∧
    (cv → gn = 0 → JuliaLean.Statements.rational.Layer11.HasError divRun) ∧
    (cv → gn ≠ 0 →
      (safe → ExactResult p divRun divNum (x.den.val * k.val)) ∧
      (¬ safe → JuliaLean.Statements.rational.Layer11.HasError divRun)) := by
  intro i j p m cv prod ga gn mn md dn dd mulRun divRun safe divNum
  have h := public_scalar_arithmetic_proven t s x k hx
  have ha : JuliaLean.Statements.rational.Layer21.publicPlusRI x k =
      JuliaLean.Statements.rational.Layer11.scalarAdd m x k := by
    unfold JuliaLean.Statements.rational.Layer21.publicPlusRI
      JuliaLean.Statements.rational.Layer21.scalarAddNative
      JuliaLean.Statements.rational.Layer11.scalarAdd
    have hh : (fun a b => Layer6.castInteger (Layer6.promote_absorption_proven t s).1
        (JuliaLean.base.checked.checkedAddMixedBits a b)) =
        (fun a b => do p.ops.checkedAdd (← m.prom.convertXP a) b) := by
      funext a b
      exact scalarChop_checked false t s a b
    rw [hh]
    rfl
  have hs : JuliaLean.Statements.rational.Layer21.publicMinusRI x k =
      JuliaLean.Statements.rational.Layer11.scalarSub m x k := by
    unfold JuliaLean.Statements.rational.Layer21.publicMinusRI
      JuliaLean.Statements.rational.Layer21.scalarSubNative
      JuliaLean.Statements.rational.Layer11.scalarSub
    have hh : (fun a b => Layer6.castInteger (Layer6.promote_absorption_proven t s).1
        (JuliaLean.base.checked.checkedSubMixedBits a b)) =
        (fun a b => do p.ops.checkedSub (← m.prom.convertXP a) b) := by
      funext a b
      exact scalarChop_checked true t s a b
    rw [hh]
    rfl
  have hm : JuliaLean.Statements.rational.Layer21.publicTimesRI x k = mulRun := by
    simp only [JuliaLean.Statements.rational.Layer21.publicTimesRI, mulRun, mulRatIntSource,
      native_mulXP_checked]
    rfl
  have hd : JuliaLean.Statements.rational.Layer21.publicExactDivideRI x k = divRun := by
    simp only [JuliaLean.Statements.rational.Layer21.publicExactDivideRI, divRun, divRatIntSource,
      native_mulXP_checked]
    rfl
  dsimp only [JuliaLean.Statements.rational.Layer21.public_scalar_arithmetic] at h
  rw [ha, hs, hm, hd] at h
  exact ⟨h.1, fun hn => ⟨(h.2.1 hn).1, (h.2.1 hn).2.1⟩, h.2.2.1, h.2.2.2.1,
    fun hc hg => (h.2.2.2.2.1 hc hg).1,
    fun hc hg => ⟨fun hf => ((h.2.2.2.2.2 hc hg).1 hf).1,
      fun hf => ((h.2.2.2.2.2 hc hg).2 hf).1⟩⟩

theorem mixed_arithmetic_proven : JuliaLean.Statements.rational.Layer21.mixed_arithmetic :=
  ⟨public_scalar_arithmetic_proven,public_integer_left_proven,public_integer_left_quotient_proven⟩

end JuliaLean.Proofs.base.rational.MixedProof

namespace JuliaLean.Proofs.base.rational.Layer3
open JuliaLean JuliaLean.Promotion JuliaLean.base.rational

/-- `Rational{Int8}(Int16(128), Int16(-1))`: the reduced value `-128//1` fits `Int8`, but the
constructor converts the numerator `128` to `Int8` before moving the sign, and throws. -/
theorem normalize_before_convert_refuted : ¬ normalize_before_convert := by
  intro h
  let q : Rational (JInt .i8) := ⟨JInt.lit .i8 (-128), JInt.lit .i8 1⟩
  have hq : Represents (.bits .i8) q (val (.bits .i16) (JInt.lit .i16 128))
      (val (.bits .i16) (JInt.lit .i16 (-1))) := by
    unfold Represents Canonical rn rd val IntegerParameters.ops q
    decide
  have bad := h (.bits .i8) (.bits .i16) (.bits .i16) (JInt.lit .i16 128) (JInt.lit .i16 (-1)) q hq
    (by decide)
  have actual : ctor (.bits .i8) (.bits .i16) (.bits .i16) (JInt.lit .i16 128)
      (JInt.lit .i16 (-1)) (inexactErrorCore "Rational") = .error (.inexactError "Int8") := by
    decide
  rw [actual] at bad
  cases bad

end JuliaLean.Proofs.base.rational.Layer3
