import JuliaLean.Proofs.base.rational.ExtendedMultiplication

namespace JuliaLean.Proofs.base.rational.FmaProof
open JuliaLean JuliaLean.base.rational Layer5
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
open JuliaLean.Proofs.base.int
open JuliaLean.Statements.rational.Layer12.Fma
private theorem promoteR_spec {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (x : Rational T) (y : Rational U) :
    (Converts i j p x y → ∃ xp yp, promoteR m x y = .ok (xp,yp) ∧
      rn p xp = rn i x ∧ rd p xp = rd i x ∧ rn p yp = rn j y ∧ rd p yp = rd j y) ∧
    (¬ Converts i j p x y → IsInexact (promoteR m x y)) := by
  cases m with
  | same i => cases i with | bits t => exact Layer4.promoteR_spec (.bits t) (.bits t) (.bits t) (.same _) x y
  | bits t s => exact Layer4.promoteR_spec (.bits t) (.bits s) (.bits (t.promote s)) (.bits t s) x y

private theorem prom_promote_spec {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} (m : PromotionParameters i j p) (a : T) (b : U) :
    (FitsPair p (val i a) (val j b) →
      ∃ pa pb, m.prom.promote a b = .ok (pa,pb) ∧ val p pa = val i a ∧ val p pb = val j b) ∧
    (¬ FitsPair p (val i a) (val j b) → IsInexact (m.prom.promote a b)) := by
  cases m with
  | same i => cases i with | bits t => exact Layer4.prom_promote_spec (.same (.bits t)) a b
  | bits t s => exact Layer4.prom_promote_spec (.bits t s) a b

private theorem prom_checkedMulXP_spec {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} (m : PromotionParameters i j p) (a : T) (v : P)
    (ha : p.fits (val i a)) :
    (p.fits (val i a*val p v) →
      ∃ r, m.prom.checkedMulXP a v = .ok r ∧ val p r = val i a*val p v) ∧
    (¬ p.fits (val i a*val p v) → IsOverflow (m.prom.checkedMulXP a v)) := by
  cases m with
  | same i => cases i with | bits t => exact Layer4.prom_checkedMulXP_spec (.same (.bits t)) a v ha
  | bits t s => exact Layer4.prom_checkedMulXP_spec (.bits t s) a v ha

private theorem prom_checkedMulYP_spec {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} (m : PromotionParameters i j p) (b : U) (v : P)
    (hb : p.fits (val j b)) :
    (p.fits (val j b*val p v) →
      ∃ r, m.prom.checkedMulYP b v = .ok r ∧ val p r = val j b*val p v) ∧
    (¬ p.fits (val j b*val p v) → IsOverflow (m.prom.checkedMulYP b v)) := by
  cases m with
  | same i => cases i with | bits t => exact Layer4.prom_checkedMulYP_spec (.same (.bits t)) b v hb
  | bits t s => exact Layer4.prom_checkedMulYP_spec (.bits t s) b v hb

private theorem opsP_checkedAdd_spec {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} (m : PromotionParameters i j p) (a b : P) :
    (p.fits (val p a+val p b) →
      ∃ r, m.prom.opsP.checkedAdd a b = .ok r ∧ val p r = val p a+val p b) ∧
    (¬ p.fits (val p a+val p b) → IsOverflow (m.prom.opsP.checkedAdd a b)) := by
  cases m with
  | same i => cases i with | bits t => exact Layer4.opsP_checkedAdd_spec (.same (.bits t)) a b
  | bits t s => exact Layer4.opsP_checkedAdd_spec (.bits t s) a b

private theorem rational_pos_den_exact {T : Type} (p : IntegerParameters T) (n d : T)
    (hd : val p d > 0) : ExactResult p (rational p n d) (val p n) (val p d) := by
  cases p with | bits t => exact Layer4.rational_pos_den_exact (.bits t) n d hd

private theorem represents_scale_pos {T : Type} {p : IntegerParameters T} {q : Rational T}
    {n d g : Int} (hg : 0 < g) (hrep : Represents p q n d) :
    Represents p q (n*g) (d*g) := by
  cases p with | bits t => exact Layer4.represents_scale_pos (p := .bits t) (q := q) hg hrep

private theorem eqR_true {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (x : Rational T) (y : Rational U) :
    eqR i j x y = true ↔ rd i x = rd j y ∧ rn i x = rn j y := by
  cases i with | bits t =>
  cases j with | bits s =>
  have hd : integerEq (.bits t) (.bits s) x.den y.den = decide (x.den.val = y.den.val) :=
    JuliaLean.Proofs.base.int.eq_eq x.den y.den
  have hn : integerEq (.bits t) (.bits s) x.num y.num = decide (x.num.val = y.num.val) :=
    JuliaLean.Proofs.base.int.eq_eq x.num y.num
  simp only [eqR,eqRatSource,hd,hn]
  change bwand (decide (x.den.val = y.den.val)) (decide (x.num.val = y.num.val)) = true ↔
    x.den.val = y.den.val ∧ x.num.val = y.num.val
  by_cases hd : x.den.val = y.den.val <;> by_cases hn : x.num.val = y.num.val <;> simp [hd,hn,bwand]
private theorem constructor_any {T : Type} (p : IntegerParameters T) (n d : T) :
    ConstructorOutcomeAny p (rational p n d) (val p n) (val p d) := by
  cases p with | bits pt =>
  have h : ConstructorContract (.bits pt) (rational (.bits pt) n d) n.val d.val :=
    Layer4.native_constructor_aux pt n d
  unfold ConstructorContract at h
  unfold ConstructorOutcomeAny
  refine ⟨?_,?_,?_,?_⟩
  · intro hg; obtain ⟨msg,he⟩ := h.1 hg; exact ⟨_,he⟩
  · intro hg hn; obtain ⟨msg,he⟩ := h.2.1 hg hn; exact ⟨_,he⟩
  · intro hg hn hc; obtain ⟨msg,he⟩ := h.2.2.1 hg hn hc; exact ⟨_,he⟩
  · intro hg hn hc
    refine ⟨(h.2.2.2 hg hn hc).1,?_⟩
    intro hh; obtain ⟨msg,he⟩ := (h.2.2.2 hg hn hc).2 hh; exact ⟨_,he⟩

set_option maxHeartbeats 2000000 in
private theorem add_execution {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (x : Rational T) (y : Rational U)
    (hcv : Converts i j p x y)
    (hg : (Nat.gcd (rd i x).natAbs (rd j y).natAbs : Int) ≠ 0) :
    let g : Int := Nat.gcd (rd i x).natAbs (rd j y).natAbs
    let a := rn i x*(rd j y).tdiv g
    let b := rn j y*(rd i x).tdiv g
    let d := rd i x*(rd j y).tdiv g
    let safe := p.fits a ∧ p.fits b ∧ p.fits (a+b) ∧ p.fits d
    (safe → ∃ n den, add m x y = rational p n den ∧ val p n = a+b ∧ val p den = d) ∧
    (¬ safe → JuliaLean.Statements.rational.Layer12.HasError (add m x y)) := by
  intro g a b d safe
  obtain ⟨xp,yp,hpr,_,_,_,_⟩ := (promoteR_spec i j p m x y).1 hcv
  obtain ⟨xdP,ydP,hp,hxdp,hydp⟩ := (prom_promote_spec m x.den y.den).1 ⟨hcv.2.1,hcv.2.2.2⟩
  have hshortcut : (decide (rd i x = 0) && eqR i j x y) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    have hh' : rd i x = 0 ∧ eqR i j x y = true := by simpa only [Bool.and_eq_true,decide_eq_true_eq] using hh
    obtain ⟨hx0,he⟩ := hh'
    have hy0 := (eqR_true i j x y).mp he |>.1
    apply hg
    simp [hx0,← hy0]
  cases p with | bits pt =>
  change xdP.val = rd i x at hxdp
  change ydP.val = rd j y at hydp
  have hgeq : (Nat.gcd xdP.val.natAbs ydP.val.natAbs : Int) = g := by dsimp [g]; rw [hxdp,hydp]
  obtain ⟨xd,yd,hdg,hxd,hyd,_,_,_,_,_,_,_,_⟩ := (dgBits_spec xdP ydP).2 (by rw [hgeq]; exact hg)
  rw [hgeq,hxdp] at hxd
  rw [hgeq,hydp] at hyd
  have hbase : add m x y = (do
      let av ← m.prom.checkedMulXP x.num yd
      let bv ← m.prom.checkedMulYP y.num xd
      let nv ← m.prom.opsP.checkedAdd av bv
      let dv ← m.prom.checkedMulXP x.den yd
      rational (.bits pt) nv dv) := by
    simp [add,addRatSource,hpr,hshortcut,hp,show dg (.bits pt) (.bits pt) = dgBits from rfl,hdg]
  have hma := prom_checkedMulXP_spec m x.num yd hcv.1
  have hmb := prom_checkedMulYP_spec m y.num xd hcv.2.2.1
  have hmd := prom_checkedMulXP_spec m x.den yd hcv.2.1
  change (((IntegerParameters.bits pt).fits (rn i x*yd.val) →
    ∃ r, m.prom.checkedMulXP x.num yd = .ok r ∧ val (.bits pt) r = rn i x*yd.val) ∧
    (¬ (IntegerParameters.bits pt).fits (rn i x*yd.val) → _)) at hma
  change (((IntegerParameters.bits pt).fits (rn j y*xd.val) →
    ∃ r, m.prom.checkedMulYP y.num xd = .ok r ∧ val (.bits pt) r = rn j y*xd.val) ∧
    (¬ (IntegerParameters.bits pt).fits (rn j y*xd.val) → _)) at hmb
  change (((IntegerParameters.bits pt).fits (rd i x*yd.val) →
    ∃ r, m.prom.checkedMulXP x.den yd = .ok r ∧ val (.bits pt) r = rd i x*yd.val) ∧
    (¬ (IntegerParameters.bits pt).fits (rd i x*yd.val) → _)) at hmd
  rw [hyd] at hma hmd
  rw [hxd] at hmb
  constructor
  · intro hs
    obtain ⟨av,ha,hav⟩ := hma.1 hs.1
    obtain ⟨bv,hb,hbv⟩ := hmb.1 hs.2.1
    have hsum := opsP_checkedAdd_spec m av bv
    rw [hav,hbv] at hsum
    obtain ⟨nv,hn,hnv⟩ := hsum.1 hs.2.2.1
    obtain ⟨dv,hd,hdv⟩ := hmd.1 hs.2.2.2
    exact ⟨nv,dv,by simp [hbase,ha,hb,hn,hd],hnv,hdv⟩
  · intro hnot
    by_cases hfa : (IntegerParameters.bits pt).fits a
    · obtain ⟨av,ha,hav⟩ := hma.1 hfa
      by_cases hfb : (IntegerParameters.bits pt).fits b
      · obtain ⟨bv,hb,hbv⟩ := hmb.1 hfb
        have hsum := opsP_checkedAdd_spec m av bv
        rw [hav,hbv] at hsum
        by_cases hfn : (IntegerParameters.bits pt).fits (a+b)
        · obtain ⟨nv,hn,_⟩ := hsum.1 hfn
          have hfd : ¬ (IntegerParameters.bits pt).fits d := fun h => hnot ⟨hfa,hfb,hfn,h⟩
          obtain ⟨msg,he⟩ := hmd.2 hfd
          exact ⟨.overflowError msg,by simp [hbase,ha,hb,hn,he]⟩
        · obtain ⟨msg,he⟩ := hsum.2 hfn
          exact ⟨.overflowError msg,by simp [hbase,ha,hb,he]⟩
      · obtain ⟨msg,he⟩ := hmb.2 hfb
        exact ⟨.overflowError msg,by simp [hbase,ha,he]⟩
    · obtain ⟨msg,he⟩ := hma.2 hfa
      exact ⟨.overflowError msg,by simp [hbase,he]⟩

private theorem add_outcome {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (x : Rational T) (y : Rational U)
    (hx : Canonical i x) (_hy : Canonical j y) :
    AddOutcomeAny i j p x y (add m x y) := by
  unfold AddOutcomeAny
  dsimp only
  constructor
  · intro hnot
    obtain ⟨msg,he⟩ := (promoteR_spec i j p m x y).2 hnot
    exact ⟨.inexactError msg,by simp [add,addRatSource,he]⟩
  constructor
  · intro hcv hg
    have hgNat : Nat.gcd (rd i x).natAbs (rd j y).natAbs = 0 := by omega
    have hzero := Nat.gcd_eq_zero_iff.mp hgNat
    have hx0 : rd i x = 0 := by have := hzero.1; omega
    have hy0 : rd j y = 0 := by have := hzero.2; omega
    obtain ⟨xp,yp,hpr,hxn,hxd,_,_⟩ := (promoteR_spec i j p m x y).1 hcv
    constructor
    · intro heq
      have heqb := (eqR_true i j x y).mpr ⟨hx0.trans hy0.symm,heq⟩
      refine ⟨xp,by simp [add,addRatSource,hpr,hx0,heqb],?_,?_,?_,?_⟩
      · unfold Canonical; rw [hxn,hxd]; exact hx
      · rw [hxd,hx0]; simp
      · intro hh; contradiction
      · intro _
        exact ⟨hxd.trans hx0,congrArg intSign hxn⟩
    · intro hne
      have heqb : eqR i j x y = false := Bool.eq_false_iff.mpr (fun h => hne ((eqR_true i j x y).mp h).2)
      obtain ⟨a,b,hp,ha,hb⟩ := (prom_promote_spec m x.den y.den).1 ⟨hcv.2.1,hcv.2.2.2⟩
      cases p with | bits pt =>
      have hga : (Nat.gcd a.val.natAbs b.val.natAbs : Int) = 0 := by
        change a.val = rd i x at ha
        change b.val = rd j y at hb
        rw [ha,hb,hx0,hy0]; decide
      exact ⟨.divideError,by simp [add,addRatSource,hpr,heqb,hp,
        show dg (.bits pt) (.bits pt) = dgBits from rfl,(dgBits_spec a b).1 hga]⟩
  · intro hcv hg
    have he := add_execution i j p m x y hcv hg
    constructor
    · intro hs
      obtain ⟨n,d,hr,hn,hd⟩ := he.1 hs
      rw [hr,← hn,← hd]
      exact constructor_any p n d
    · exact he.2

private theorem add_finite_success {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (x : Rational T) (y : Rational U)
    (hx : Canonical i x) (hy : Canonical j y)
    (hxp : rd i x > 0) (hyp : rd j y > 0)
    (q : Rational P) (hrun : add m x y = .ok q) :
    Represents p q (rn i x*rd j y+rn j y*rd i x) (rd i x*rd j y) := by
  have hcv : Converts i j p x y := by
    apply Classical.byContradiction; intro hn
    obtain ⟨e,he⟩ := (add_outcome i j p m x y hx hy).1 hn
    rw [hrun] at he; contradiction
  let gN := Nat.gcd (rd i x).natAbs (rd j y).natAbs
  let g : Int := gN
  have hgpos : 0 < g := by
    exact Int.natCast_pos.mpr (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (by omega)))
  have hg : g ≠ 0 := by omega
  have he := add_execution i j p m x y hcv hg
  have hs : p.fits (rn i x*(rd j y).tdiv g) ∧
      p.fits (rn j y*(rd i x).tdiv g) ∧
      p.fits (rn i x*(rd j y).tdiv g + rn j y*(rd i x).tdiv g) ∧
      p.fits (rd i x*(rd j y).tdiv g) := by
    apply Classical.byContradiction; intro hn
    obtain ⟨e,herr⟩ := he.2 hn
    rw [hrun] at herr; contradiction
  obtain ⟨n,d,hcall,hn,hd⟩ := he.1 hs
  have hxmul : (rd i x).tdiv g*g = rd i x := tdiv_mul_cancel_of_dvd _ _ (Nat.gcd_dvd_left _ _)
  have hymul : (rd j y).tdiv g*g = rd j y := tdiv_mul_cancel_of_dvd _ _ (Nat.gcd_dvd_right _ _)
  have hydiv : 0 < (rd j y).tdiv g := by
    have hnn := ((tdiv_between (rd j y) g hgpos).1 (by omega)).1
    have hnz : (rd j y).tdiv g ≠ 0 := by intro hz; rw [hz,Int.zero_mul] at hymul; omega
    omega
  have hdp : val p d > 0 := by rw [hd]; exact Int.mul_pos hxp hydiv
  obtain ⟨r,hr,hrep⟩ := rational_pos_den_exact p n d hdp
  have hrq : r = q := by rw [hcall,hr] at hrun; exact Except.ok.inj hrun
  subst r
  have hscaled := represents_scale_pos hgpos hrep
  have hnscale : val p n*g = rn i x*rd j y+rn j y*rd i x := by
    rw [hn,Int.add_mul,Int.mul_assoc,Int.mul_assoc,hymul,hxmul]
  have hdscale : val p d*g = rd i x*rd j y := by rw [hd,Int.mul_assoc,hymul]
  simpa only [hnscale,hdscale] using hscaled

private theorem multiplication_contract {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (x : Rational T) (y : Rational U)
    (hx : Canonical i x) (hy : Canonical j y) :
    let cv := Converts i j p x y
    let g1 : Int := Nat.gcd (rn i x).natAbs (rd j y).natAbs
    let g2 : Int := Nat.gcd (rd i x).natAbs (rn j y).natAbs
    let n := (rn i x).tdiv g1*(rn j y).tdiv g2
    let d := (rd i x).tdiv g2*(rd j y).tdiv g1
    let run := mulRatRatSource m.prom (dg p p) x y
    (¬ cv → JuliaLean.Statements.rational.Layer12.HasError run) ∧
    (cv → (g1 = 0 ∨ g2 = 0 → JuliaLean.Statements.rational.Layer12.HasError run) ∧
      (g1 ≠ 0 → g2 ≠ 0 →
        (FitsPair p n d → ExactResult p run (rn i x*rn j y) (rd i x*rd j y)) ∧
        (¬ FitsPair p n d → JuliaLean.Statements.rational.Layer12.HasError run))) := by
  cases m with
  | same i => cases i with | bits t =>
    exact Layer11.multiplication_exact_proven (.bits t) (.bits t) (.bits t) (.same _) x y hx hy
  | bits t s =>
    exact Layer11.multiplication_exact_proven (.bits t) (.bits s) (.bits (t.promote s)) (.bits t s) x y hx hy

private theorem multiplication_success {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (x : Rational T) (y : Rational U)
    (hx : Canonical i x) (hy : Canonical j y) (q : Rational P)
    (hrun : mulRatRatSource m.prom (dg p p) x y = .ok q) :
    Represents p q (rn i x*rn j y) (rd i x*rd j y) := by
  have h := multiplication_contract i j p m x y hx hy
  have cv : Converts i j p x y := by
    apply Classical.byContradiction; intro hn
    obtain ⟨e,he⟩ := h.1 hn
    rw [hrun] at he; contradiction
  have hg : (Nat.gcd (rn i x).natAbs (rd j y).natAbs : Int) ≠ 0 ∧
      (Nat.gcd (rd i x).natAbs (rn j y).natAbs : Int) ≠ 0 := by
    constructor
    · intro hn
      obtain ⟨e,he⟩ := (h.2 cv).1 (Or.inl hn)
      rw [hrun] at he; contradiction
    · intro hn
      obtain ⟨e,he⟩ := (h.2 cv).1 (Or.inr hn)
      rw [hrun] at he; contradiction
  have hfit : FitsPair p
      ((rn i x).tdiv (Nat.gcd (rn i x).natAbs (rd j y).natAbs : Int) *
       (rn j y).tdiv (Nat.gcd (rd i x).natAbs (rn j y).natAbs : Int))
      ((rd i x).tdiv (Nat.gcd (rd i x).natAbs (rn j y).natAbs : Int) *
       (rd j y).tdiv (Nat.gcd (rn i x).natAbs (rd j y).natAbs : Int)) := by
    apply Classical.byContradiction; intro hn
    obtain ⟨e,he⟩ := ((h.2 cv).2 hg.1 hg.2).2 hn
    rw [hrun] at he; contradiction
  obtain ⟨r,hr,hrep⟩ := ((h.2 cv).2 hg.1 hg.2).1 hfit
  rw [hrun] at hr
  cases Except.ok.inj hr
  exact hrep

private theorem fma_cross (an ad pn pd zn zd qn qd : Int) (hpd : pd ≠ 0)
    (hp : pn*ad = an*pd) (hq : qn*(pd*zd) = (pn*zd+zn*pd)*qd) :
    qn*(ad*zd) = (an*zd+zn*ad)*qd := by
  apply Int.eq_of_mul_eq_mul_right hpd
  calc
    qn*(ad*zd)*pd = (qn*(pd*zd))*ad := by ac_rfl
    _ = ((pn*zd+zn*pd)*qd)*ad := by rw [hq]
    _ = ((pn*ad)*zd+zn*ad*pd)*qd := by
      simp only [Int.add_mul,Int.mul_add]; ac_rfl
    _ = ((an*pd)*zd+zn*ad*pd)*qd := by rw [hp]
    _ = ((an*zd+zn*ad)*qd)*pd := by
      simp only [Int.add_mul,Int.mul_add]; ac_rfl

theorem rational_fma_value_proven : JuliaLean.Statements.rational.Layer12.rational_fma_value := by
  intro T U P V W i j p v w mp ma x y z hx hy hz cv g1 g2 n d mulRun addRun
  have hm := multiplication_contract i j p mp x y hx hy
  have herr : JuliaLean.Statements.rational.Layer12.HasError mulRun →
      JuliaLean.Statements.rational.Layer12.HasError addRun := by
    rintro ⟨e,he⟩
    exact ⟨e,by simp [addRun,fmaRatSource,show mulRatRatSource mp.prom (dg p p) x y = .error e from he]⟩
  refine ⟨fun hn => herr (hm.1 hn),?_,?_⟩
  · intro hcv
    refine ⟨fun hg => herr ((hm.2 hcv).1 hg),?_⟩
    intro h1 h2
    refine ⟨?_,fun hn => herr (((hm.2 hcv).2 h1 h2).2 hn)⟩
    intro hfit
    obtain ⟨product,hprod,hrep⟩ := ((hm.2 hcv).2 h1 h2).1 hfit
    exact ⟨product,hprod,hrep,add_outcome p v w ma product z hrep.1 hz⟩
  · intro hxp hyp hzp q hrun
    cases hprod : mulRun with
    | error e =>
      have he : addRun = .error e := by
        simp [addRun,fmaRatSource,show mulRatRatSource mp.prom (dg p p) x y = .error e from hprod]
      rw [he] at hrun; contradiction
    | ok product =>
      have hrep := multiplication_success i j p mp x y hx hy product hprod
      have hpd : rd p product > 0 := hrep.2.2.1 (by have := Int.mul_pos hxp hyp; omega)
      have hadd : add ma product z = .ok q := by
        simpa [addRun,fmaRatSource,show mulRatRatSource mp.prom (dg p p) x y = .ok product from hprod] using hrun
      have hsum := add_finite_success p v w ma product z hrep.1 hz hpd hzp q hadd
      refine ⟨hsum.1,?_,fun _ => hsum.2.2.1 (by have := Int.mul_pos hpd hzp; omega),?_⟩
      · simpa only [Int.mul_assoc] using fma_cross _ _ _ _ _ _ _ _ (by omega) hrep.2.1 hsum.2.1
      · intro he
        have := Int.mul_pos (Int.mul_pos hxp hyp) hzp
        omega

end JuliaLean.Proofs.base.rational.FmaProof
