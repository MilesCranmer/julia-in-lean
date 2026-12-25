import JuliaLean.Proofs.base.rational.IntegerLeftArithmetic

namespace JuliaLean.Proofs.base.rational.Layer11
open JuliaLean JuliaLean.base.rational Layer4
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
open JuliaLean.Proofs.base.int
private theorem opsP_mul_eq {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} (m : PromotionParameters i j p) :
    m.prom.opsP.checkedMul = p.ops.checkedMul := by cases m <;> rfl
set_option maxHeartbeats 2000000 in
 theorem multiplication_exact_proven : JuliaLean.Statements.rational.Layer11.multiplication_exact := by
  intro T U P i j p m x y hx hy
  unfold JuliaLean.Statements.rational.Layer11.multiplicationAt
  intro cv g1 g2 n d run
  have hden := den_fits_of_canonical i j p m x y hx hy
  have hp1 := prom_promote_spec m x.num y.den
  have hp2 := prom_promote_spec m x.den y.num
  constructor
  · intro hnot
    by_cases hpair : FitsPair p (rn i x) (rd j y)
    · obtain ⟨a,b,hp,ha,hb⟩ := hp1.1 hpair
      have hpair2 : ¬ FitsPair p (rd i x) (rn j y) := by
        intro h; exact hnot ⟨hpair.1,h.1,h.2,hpair.2⟩
      obtain ⟨msg,herr⟩ := hp2.2 hpair2
      cases hdg : dg p p a b with
      | error e => exact ⟨e,by simp [run,mulRatRatSource,hp,hdg]⟩
      | ok ab => exact ⟨.inexactError msg,by simp [run,mulRatRatSource,hp,hdg,herr]⟩
    · obtain ⟨msg,herr⟩ := hp1.2 hpair
      exact ⟨.inexactError msg,by simp [run,mulRatRatSource,herr]⟩
  · intro hcv
    obtain ⟨a,b,hp,ha,hb⟩ := hp1.1 ⟨hcv.1,hcv.2.2.2⟩
    obtain ⟨c,e,hp',hc,he⟩ := hp2.1 ⟨hcv.2.1,hcv.2.2.1⟩
    cases p with | bits pt =>
    change a.val = rn i x at ha
    change b.val = rd j y at hb
    change c.val = rd i x at hc
    change e.val = rn j y at he
    have hg1 : (Nat.gcd a.val.natAbs b.val.natAbs : Int) = g1 := by dsimp [g1]; rw [ha,hb]
    have hg2 : (Nat.gcd c.val.natAbs e.val.natAbs : Int) = g2 := by dsimp [g2]; rw [hc,he]
    have hdgeq : dg (.bits pt) (.bits pt) = dgBits := rfl
    constructor
    · intro hzero
      rcases hzero with h1 | h2
      · exact ⟨.divideError,by simp [run,mulRatRatSource,hp,hdgeq,(dgBits_spec a b).1 (hg1.trans h1)]⟩
      · by_cases h1 : g1 = 0
        · exact ⟨.divideError,by simp [run,mulRatRatSource,hp,hdgeq,(dgBits_spec a b).1 (hg1.trans h1)]⟩
        · obtain ⟨an,bd,hcall,_,_,_,_,_,_,_,_,_,_⟩ := (dgBits_spec a b).2 (by rw [hg1]; exact h1)
          exact ⟨.divideError,by simp [run,mulRatRatSource,hp,hp',hdgeq,hcall,(dgBits_spec c e).1 (hg2.trans h2)]⟩
    · intro h1 h2
      obtain ⟨an,bd,hcall,han,hbd,hana,hbda,hcop1,ham,hbm,_,_,_⟩ := (dgBits_spec a b).2 (by rw [hg1]; exact h1)
      obtain ⟨cd,en,hcall',hcd,hen,hcda,hena,hcop2,hcm,hem,_,_,_⟩ := (dgBits_spec c e).2 (by rw [hg2]; exact h2)
      rw [hg1,ha] at han ham
      rw [hg1,hb] at hbd hbm
      rw [hg2,hc] at hcd hcm
      rw [hg2,he] at hen hem
      have hn : an.val*en.val = n := by dsimp [n]; rw [han,hen]
      have hd : cd.val*bd.val = d := by dsimp [d]; rw [hcd,hbd]
      have hbase : run = (do
          let num ← JuliaLean.base.checked.checkedMulBits an en
          let den ← JuliaLean.base.checked.checkedMulBits cd bd
          pure (unsafeRationalSameSource num den)) := by
        simp [run,mulRatRatSource,hp,hp',hdgeq,hcall,hcall',opsP_mul_eq m,
          IntegerParameters.ops,jintOps,JuliaLean.base.rational.checkedMul]
      have hmn := JuliaLean.Proofs.base.checked.mulExact pt an en
      have hmd := JuliaLean.Proofs.base.checked.mulExact pt cd bd
      unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at hmn hmd
      rw [hn] at hmn
      rw [hd] at hmd
      constructor
      · intro hfit
        change (pt.min ≤ n ∧ n ≤ pt.max) ∧ (pt.min ≤ d ∧ d ≤ pt.max) at hfit
        rw [if_pos hfit.1] at hmn
        rw [if_pos hfit.2] at hmd
        obtain ⟨num,hnum,hnumval⟩ := hmn
        obtain ⟨den,hden,hdenval⟩ := hmd
        refine ⟨⟨num,den⟩,by simp [hbase,hnum,hden,unsafeRationalSameSource_pair],?_⟩
        have hg1pos : 0 < g1 := by dsimp [g1]; omega
        have hg2pos : 0 < g2 := by dsimp [g2]; omega
        have hcdnn : 0 ≤ cd.val := by
          rw [hcd]; exact ((tdiv_between (rd i x) g2 hg2pos).1 hx.1).1
        have hbdnn : 0 ≤ bd.val := by
          rw [hbd]; exact ((tdiv_between (rd j y) g1 hg1pos).1 hy.1).1
        have hdn : 0 ≤ den.val := by rw [hdenval,← hd]; exact Int.mul_nonneg hcdnn hbdnn
        have hcopx : Nat.Coprime an.val.natAbs cd.val.natAbs :=
          (Nat.Coprime.coprime_dvd_left (by rw [hana,ha]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) hx.2).coprime_dvd_right
            (by rw [hcda,hc]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
        have hcopy : Nat.Coprime en.val.natAbs bd.val.natAbs :=
          (Nat.Coprime.coprime_dvd_left (by rw [hena,he]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)) hy.2).coprime_dvd_right
            (by rw [hbda,hb]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
        have hnorm : Canonical (.bits pt) (⟨num,den⟩ : Rat pt) := by
          change 0 ≤ den.val ∧ Nat.gcd num.val.natAbs den.val.natAbs = 1
          refine ⟨hdn,?_⟩
          rw [hnumval,hdenval,← hn,← hd,Int.natAbs_mul,Int.natAbs_mul]
          exact Nat.Coprime.mul_left (Nat.Coprime.mul_right hcopx hcop1)
            (Nat.Coprime.mul_right (Nat.Coprime.symm hcop2) hcopy)
        have hrep : Represents (.bits pt) (⟨num,den⟩ : Rat pt) num.val den.val :=
          ⟨hnorm,rfl,fun hz => by change 0 < den.val; omega,fun hz => ⟨hz,rfl⟩⟩
        have hs := represents_scale_pos (Int.mul_pos hg1pos hg2pos) hrep
        have hnscale : num.val*(g1*g2) = rn i x*rn j y := by
          rw [hnumval,← hn,← ham,← hem]; ac_rfl
        have hdscale : den.val*(g1*g2) = rd i x*rd j y := by
          rw [hdenval,← hd,← hcm,← hbm]; ac_rfl
        simpa only [hnscale,hdscale] using hs
      · intro hnot
        by_cases hfn : pt.min ≤ n ∧ n ≤ pt.max
        · rw [if_pos hfn] at hmn
          obtain ⟨num,hnum,_⟩ := hmn
          have hfd : ¬ (IntegerParameters.bits pt).fits d := fun h => hnot ⟨hfn,h⟩
          change ¬ (pt.min ≤ d ∧ d ≤ pt.max) at hfd
          rw [if_neg hfd] at hmd
          cases hden : JuliaLean.base.checked.checkedMulBits cd bd with
          | error e => exact ⟨e,by simp [hbase,hnum,hden]⟩
          | ok den => rw [hden] at hmd; contradiction
        · rw [if_neg hfn] at hmn
          cases hnum : JuliaLean.base.checked.checkedMulBits an en with
          | error e => exact ⟨e,by simp [hbase,hnum]⟩
          | ok num => rw [hnum] at hmn; contradiction
end JuliaLean.Proofs.base.rational.Layer11
