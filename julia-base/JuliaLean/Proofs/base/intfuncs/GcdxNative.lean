import JuliaLean.Proofs.base.intfuncs

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean JuliaLean.Reasonable
open JuliaLean.base.intfuncs.Models2Group16

private theorem batch_gcdx_zero (t : IntTy) :
    gcdxBitsZero t = .ok (JuliaLean.base.int.lit t 0) := by
  cases t <;> rfl

theorem batch_gcdx_one (t : IntTy) :
    gcdxBitsOne t = .ok (JuliaLean.base.int.lit t 1) := by
  cases t <;> rfl

private theorem batch_gcdx_oneunit (t : IntTy) :
    gcdxBitsOneunit t = .ok (JuliaLean.base.int.lit t 1) := by
  cases t <;> rfl

private theorem batch_gcdx_iszero {W : Type} {t : IntTy} (x : JInt t) :
    (gcdxIntegerBitsOps (World := W) t).iszero x = pure (.inl (decide (x.val = 0))) := by
  funext w
  have hz : (JuliaLean.base.int.zero x).val = 0 := by cases t <;> rfl
  simp [gcdxIntegerBitsOps, JuliaLean.base.number.iszero,
    JuliaLean.Proofs.base.int.eq_eq, hz, Pure.pure, Except.pure, Bind.bind, Except.bind]

private theorem batch_gcdx_isone {W : Type} {t : IntTy} (x : JInt t) :
    (gcdxIntegerBitsOps (World := W) t).isone x = pure (.inl (decide (x.val = 1))) := by
  funext w
  have h1 : (JuliaLean.base.int.lit t 1).val = 1 := by cases t <;> rfl
  simp [gcdxIntegerBitsOps, JuliaLean.base.number.isone,
    JuliaLean.base.number.oneValue, batch_gcdx_one,
    JuliaLean.Proofs.base.int.eq_eq, h1, Functor.map, Except.map, Pure.pure, Except.pure, Bind.bind, Except.bind]

private theorem batch_gcdx_isnegative {W : Type} {t : IntTy} (x : JInt t) :
    (gcdxIntegerBitsOps (World := W) t).isnegative x =
      pure (.inl (decide (x.val < 0))) := by
  funext w
  have hz : (JuliaLean.base.int.lit .i64 0).val = 0 := rfl
  cases ht : t.signed with
  | false =>
    have hx := JuliaLean.Proofs.base.int.nonneg_of_unsigned ht x
    simp [gcdxIntegerBitsOps, ht, JuliaLean.base.int.Generic.isnegative_Unsigned,
      show ¬ x.val < 0 by omega, Pure.pure, Except.pure, JuliaLean.base.int.isnegative_Unsigned]
  | true =>
    simp [gcdxIntegerBitsOps, ht, JuliaLean.base.number.isnegative,
      JuliaLean.Proofs.base.int.lt_eq, hz, Pure.pure, Except.pure]

private theorem batch_gcdx_abs {W : Type} {t : IntTy} (x : JInt t) :
    (gcdxIntegerBitsOps (World := W) t).abs x = pure (JuliaLean.base.int.abs x) := rfl

private theorem batch_gcdx_neg {W : Type} {t : IntTy} (x : JInt t) :
    (gcdxIntegerBitsOps (World := W) t).neg x = pure (JuliaLean.base.int.neg x) := rfl

private theorem batch_gcdx_zeroType {W : Type} (t : IntTy) :
    (gcdxIntegerBitsOps (World := W) t).zeroType = pure (JuliaLean.base.int.lit t 0) := by
  change JuliaLean.base.io.liftJl (gcdxBitsZero t) = _
  rw [batch_gcdx_zero]
  rfl

private theorem batch_gcdx_oneType {W : Type} (t : IntTy) :
    (gcdxIntegerBitsOps (World := W) t).oneType = pure (JuliaLean.base.int.lit t 1) := by
  change JuliaLean.base.io.liftJl (gcdxBitsOne t) = _
  rw [batch_gcdx_one]
  rfl

private theorem batch_gcdx_oneunitType {W : Type} (t : IntTy) :
    (gcdxIntegerBitsOps (World := W) t).oneunitType = pure (JuliaLean.base.int.lit t 1) := by
  change JuliaLean.base.io.liftJl (gcdxBitsOneunit t) = _
  rw [batch_gcdx_oneunit]
  rfl

private theorem batch_gcdx_update {W : Type} (t : IntTy) (a q b : JInt t) :
    gcdxUpdateSelected (gcdxUpdateBitsOps (World := W) t) a q b =
      pure (JuliaLean.base.int.sub a (JuliaLean.base.int.mul q b)) := by
  funext w
  cases t <;> rfl

private theorem batch_gcdx_tuple_first {W : Type} {t : IntTy} (q r : JInt t) :
    gcdxIndexedTuple (World := W) (q, r) (JuliaLean.base.int.lit .i64 1) none =
      pure (q, JuliaLean.base.int.lit .i64 2) := by
  funext w
  rfl

private theorem batch_gcdx_tuple_second {W : Type} {t : IntTy} (q r : JInt t) :
    gcdxIndexedTuple (World := W) (q, r) (JuliaLean.base.int.lit .i64 2)
      (some (JuliaLean.base.int.lit .i64 2)) =
      pure (r, JuliaLean.base.int.lit .i64 3) := by
  funext w
  rfl

private def batchGcdxStep {W : Type} {t : IntTy} (s : GcdxState (JInt t)) :
    JuliaLean.base.io.M W (Sum (GcdxState (JInt t)) (GcdxState (JInt t))) := do
  if s.b.val = 0 then pure (.inl s) else
    let (q, r) ← JuliaLean.base.io.liftJl (JuliaLean.base.intfuncs.divremBits s.a s.b)
    pure (.inr {
      a := s.b, b := r, s0 := s.s1,
      s1 := JuliaLean.base.int.sub s.s0 (JuliaLean.base.int.mul q s.s1),
      t0 := s.t1,
      t1 := JuliaLean.base.int.sub s.t0 (JuliaLean.base.int.mul q s.t1) })

private def batchGcdxFinish {t : IntTy} (s : GcdxState (JInt t)) :
    Jl (JInt t × JInt t × JInt t) :=
  JuliaLean.Proofs.base.intfuncs.opusGcdx.finish
    (JuliaLean.base.intfuncs.bitsOps t) s.a s.s0 s.t0

private def batchGcdxTail {W : Type} {t : IntTy} (s : GcdxState (JInt t)) :
    JuliaLean.base.io.M W (JInt t × JInt t × JInt t) := do
  let final ← JuliaLean.base.io.whileLoop batchGcdxStep s
  JuliaLean.base.io.liftJl (batchGcdxFinish final)

private theorem batch_gcdx_step_eq {W : Type} (t : IntTy) :
    (fun (state : GcdxState (JInt t)) => do
      let isZero ← (gcdxIntegerBitsOps (World := W) t).iszero state.b
      let notZero ← gcdxLogicalNot (gcdxIntegerBitsOps (World := W) t).notOther isZero
      if ← gcdxAssertBool notZero then
        let divremResult ← (gcdxIntegerBitsOps (World := W) t).divrem state.a state.b
        let (q, iterateState) ← (gcdxIntegerBitsOps (World := W) t).indexedIterateFirst
          divremResult (JuliaLean.base.int.lit .i64 1)
        let r ← (gcdxIntegerBitsOps (World := W) t).indexedIterateNext
          divremResult (JuliaLean.base.int.lit .i64 2) iterateState
        let s1 ← gcdxUpdateSelected (gcdxIntegerBitsOps (World := W) t).update state.s0 q state.s1
        let t1 ← gcdxUpdateSelected (gcdxIntegerBitsOps (World := W) t).update state.t0 q state.t1
        pure (.inr (GcdxState.mk state.b r state.s1 s1 state.t1 t1))
      else pure (.inl state)) = (batchGcdxStep (W := W) (t := t)) := by
  funext state w
  rw [batch_gcdx_iszero]
  by_cases hz : state.b.val = 0
  · simp [hz, gcdxLogicalNot, batchGcdxStep,
      show JuliaLean.base.essentials.ArchiveSectionAPrimitiveNot.notBool true = false from rfl]
  · simp only [hz, decide_false, gcdxLogicalNot, io_bind, io_pure,
      gcdxAssertBool_apply, show JuliaLean.base.essentials.ArchiveSectionAPrimitiveNot.notBool false = true from rfl,
      ↓reduceIte, batchGcdxStep]
    cases hd : JuliaLean.base.intfuncs.divremBits state.a state.b with
    | error e => simp [gcdxIntegerBitsOps, hd]
    | ok qr =>
      rcases qr with ⟨q, r⟩
      simp only [gcdxIntegerBitsOps, hd, io_bind, io_liftJl, io_pure,
        batch_gcdx_tuple_first, batch_gcdx_tuple_second, batch_gcdx_update]

private theorem batch_gcdx_finish_eq {W : Type} (t : IntTy) :
    (fun (final : GcdxState (JInt t)) => do
      let unrepresentable ← do
        if ← gcdxAssertBool (← (gcdxIntegerBitsOps (World := W) t).isnegative final.a) then
          let absolute ← (gcdxIntegerBitsOps (World := W) t).abs final.a
          gcdxAssertBool (← (gcdxIntegerBitsOps (World := W) t).isnegative absolute)
        else pure false
      if unrepresentable then throw (.jl (.domainError ""))
      else if ← gcdxAssertBool (← (gcdxIntegerBitsOps (World := W) t).isnegative final.a) then
        let d ← (gcdxIntegerBitsOps (World := W) t).abs final.a
        let u ← (gcdxIntegerBitsOps (World := W) t).neg final.s0
        let v ← (gcdxIntegerBitsOps (World := W) t).neg final.t0
        pure (d, u, v)
      else pure (final.a, final.s0, final.t0)) =
    (fun final => JuliaLean.base.io.liftJl (batchGcdxFinish final) :
      GcdxState (JInt t) → JuliaLean.base.io.M W (JInt t × JInt t × JInt t)) := by
  funext final w
  rw [batch_gcdx_isnegative]
  by_cases ha : final.a.val < 0
  · simp only [ha, decide_true, io_bind, io_pure, gcdxAssertBool_apply, ↓reduceIte]
    change _ = JuliaLean.base.io.liftJl (batchGcdxFinish final) w
    simp only [batch_gcdx_abs, batch_gcdx_neg, io_bind, io_pure]
    rw [batch_gcdx_isnegative]
    by_cases hb : (JuliaLean.base.int.abs final.a).val < 0
    · simp [ha, hb, batchGcdxFinish, JuliaLean.Proofs.base.intfuncs.opusGcdx.finish,
        JuliaLean.base.intfuncs.bitsOps, JuliaLean.base.intfuncs.bitOps]
    · simp [ha, hb, batch_gcdx_abs, batch_gcdx_neg, batch_gcdx_isnegative, batchGcdxFinish,
        JuliaLean.Proofs.base.intfuncs.opusGcdx.finish,
        JuliaLean.base.intfuncs.bitsOps, JuliaLean.base.intfuncs.bitOps]
  · simp [ha, batch_gcdx_abs, batch_gcdx_neg, batch_gcdx_isnegative, batchGcdxFinish,
      JuliaLean.Proofs.base.intfuncs.opusGcdx.finish,
      JuliaLean.base.intfuncs.bitsOps, JuliaLean.base.intfuncs.bitOps]

private theorem batch_gcdx_tail_step {W : Type} {t : IntTy}
    (s : GcdxState (JInt t)) (w : W) :
    batchGcdxTail s w =
      if s.b.val = 0 then JuliaLean.base.io.liftJl (batchGcdxFinish s) w
      else (do
        let (q, r) ← JuliaLean.base.io.liftJl (JuliaLean.base.intfuncs.divremBits s.a s.b)
        batchGcdxTail {
          a := s.b, b := r, s0 := s.s1,
          s1 := JuliaLean.base.int.sub s.s0 (JuliaLean.base.int.mul q s.s1),
          t0 := s.t1,
          t1 := JuliaLean.base.int.sub s.t0 (JuliaLean.base.int.mul q s.t1) }) w := by
  unfold batchGcdxTail
  simp only [io_bind]
  rw [JuliaLean.base.io.whileLoop.eq_def]
  by_cases hb : s.b.val = 0
  · simp [batchGcdxStep, hb]
  · simp only [batchGcdxStep, hb, ↓reduceIte, io_bind, io_liftJl]
    cases hd : JuliaLean.base.intfuncs.divremBits s.a s.b with
    | error e => simp [hd]
    | ok qr => simp [hd, batchGcdxTail]

private theorem batch_gcdx_tail_bridge {W : Type} (t : IntTy) (w : W) (fuel : Nat) :
    ∀ (s : GcdxState (JInt t)), s.b.val.natAbs < fuel →
      batchGcdxTail s w =
        JuliaLean.base.io.liftJl
          (JuliaLean.base.intfuncs.gcdxLoop (JuliaLean.base.intfuncs.bitsOps t)
            fuel s.a s.b s.s0 s.s1 s.t0 s.t1) w := by
  induction fuel with
  | zero => intro s h; omega
  | succ fuel ih =>
    intro s hf
    rw [batch_gcdx_tail_step]
    by_cases hb : s.b.val = 0
    · simp [hb, JuliaLean.base.intfuncs.gcdxLoop, batchGcdxFinish,
        JuliaLean.Proofs.base.intfuncs.opusGcdx.finish,
        JuliaLean.base.intfuncs.bitsOps, JuliaLean.base.intfuncs.bitOps, Pure.pure, Except.pure]
    · rw [if_neg hb]
      have hloop :
          JuliaLean.base.intfuncs.gcdxLoop (JuliaLean.base.intfuncs.bitsOps t)
            (fuel + 1) s.a s.b s.s0 s.s1 s.t0 s.t1 =
          (do let (q, r) ← JuliaLean.base.intfuncs.divremBits s.a s.b
              JuliaLean.base.intfuncs.gcdxLoop (JuliaLean.base.intfuncs.bitsOps t) fuel
                s.b r s.s1 (JuliaLean.base.int.sub s.s0 (JuliaLean.base.int.mul q s.s1))
                s.t1 (JuliaLean.base.int.sub s.t0 (JuliaLean.base.int.mul q s.t1))) := by
        have hup (u q v : JInt t) :
            (if (JuliaLean.base.intfuncs.bitsOps t).unsigned then
              JuliaLean.base.intfuncs.gcdxUpdate_Unsigned (JuliaLean.base.intfuncs.bitsOps t).sub (JuliaLean.base.intfuncs.bitsOps t).mul
            else JuliaLean.base.intfuncs.gcdxUpdate (JuliaLean.base.intfuncs.bitsOps t).sub (JuliaLean.base.intfuncs.bitsOps t).mul)
              u q v = JuliaLean.base.int.sub u (JuliaLean.base.int.mul q v) := by
          split <;> rfl
        simp only [JuliaLean.base.intfuncs.gcdxLoop, show (JuliaLean.base.intfuncs.bitsOps t).value s.b = s.b.val from rfl,
          hb, ↓reduceIte, hup]
        rfl
      rw [hloop]
      cases hd : JuliaLean.base.intfuncs.divremBits s.a s.b with
      | error e => simp [hd, Bind.bind, Except.bind]
      | ok qr =>
        rcases qr with ⟨q, r⟩
        have hr : r.val = s.a.val.tmod s.b.val := by
          unfold JuliaLean.base.intfuncs.divremBits at hd
          cases hq : JuliaLean.base.int.divSame s.a s.b with
          | error e => simp [hq, Bind.bind, Except.bind] at hd
          | ok quotient =>
            rw [JuliaLean.Proofs.base.int.remSame_eq, if_neg hb] at hd
            simp only [hq, Bind.bind, Except.bind, Pure.pure, Except.pure] at hd
            have hp := congrArg (fun pair : JInt t × JInt t => pair.2.val) (Except.ok.inj hd)
            change (JuliaLean.base.int.lit t (s.a.val.tmod s.b.val)).val = r.val at hp
            exact hp.symm.trans (JuliaLean.Proofs.base.int.lit_of_fits (JuliaLean.Proofs.base.int.tmod_fits s.a s.b))
        have hrlt : r.val.natAbs < s.b.val.natAbs := by
          rw [hr, Int.natAbs_tmod]
          exact Nat.mod_lt _ (by omega)
        simpa only [hd, io_bind, io_liftJl, Bind.bind, Except.bind, Option.bind] using
          ih (GcdxState.mk s.b r s.s1 (JuliaLean.base.int.sub s.s0 (JuliaLean.base.int.mul q s.s1))
            s.t1 (JuliaLean.base.int.sub s.t0 (JuliaLean.base.int.mul q s.t1))) (show r.val.natAbs < fuel by omega)


private theorem batch_gcdx_native_bridge {W : Type} (t : IntTy) (a b : JInt t) (w : W) :
    gcdxIntegerBits (World := W) a b w =
      JuliaLean.base.io.liftJl (JuliaLean.base.intfuncs.gcdxBits a b) w := by
  unfold gcdxIntegerBits gcdxInteger
  rw [batch_gcdx_step_eq, batch_gcdx_finish_eq]
  have htail := batch_gcdx_tail_bridge t w (b.val.natAbs + 1)
    (GcdxState.mk a b (JuliaLean.base.int.lit t 1) (JuliaLean.base.int.lit t 0)
      (JuliaLean.base.int.lit t 0) (JuliaLean.base.int.lit t 1))
    (Nat.lt_succ_self b.val.natAbs)
  by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
    by_cases hba : (JuliaLean.base.int.abs b).val = 1 <;>
    by_cases haa : (JuliaLean.base.int.abs a).val = 1 <;>
    simp only [batch_gcdx_iszero, batch_gcdx_isone, batch_gcdx_abs,
      batch_gcdx_zeroType, batch_gcdx_oneType, batch_gcdx_oneunitType,
      io_bind, io_pure, gcdxAssertBool_apply, ha, hb, hba, haa,
      decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
      JuliaLean.base.intfuncs.gcdxBits, JuliaLean.base.intfuncs.gcdx_Integer,
      JuliaLean.base.intfuncs.bitsOps, JuliaLean.base.intfuncs.bitOps,
      JuliaLean.base.intfuncs.magnitude, and_self, false_and, true_and,
      io_liftJl]
  all_goals first
    | rfl
    | simpa only [batchGcdxTail, JuliaLean.base.intfuncs.bitsOps,
        JuliaLean.base.intfuncs.bitOps, io_bind, io_liftJl, hb] using htail

private theorem batch_gcdx_spec {W : Type} (world : W) (t : IntTy) (a b : JInt t) :
    let expected : Int := Nat.gcd a.val.natAbs b.val.natAbs
    let observed := gcdxIntegerBits (World := W) a b world
    if expected ≤ t.max then
      ∃ d u v, observed = some (.ok ((d, u, v), world)) ∧
        d.val = expected ∧
        (a.val * u.val + b.val * v.val - d.val) % (2 ^ t.bits : Int) = 0 ∧
        (a.val = 0 ∧ b.val = 0 → u.val = 0 ∧ v.val = 0)
    else
      ∃ message, observed = some (.error (.jl (.domainError message), world)) := by
  have h := JuliaLean.Proofs.base.intfuncs.opusGcdx.gcdxBezout_bits t a b
  dsimp only
  rw [batch_gcdx_native_bridge]
  have hmin : t.min ≤ (Nat.gcd a.val.natAbs b.val.natAbs : Int) := by
    have hm : t.min ≤ 0 := by cases t <;> decide
    omega
  by_cases hmax : (Nat.gcd a.val.natAbs b.val.natAbs : Int) ≤ t.max
  · have hfit : JuliaLean.Proofs.base.intfuncs.fits t
        (JuliaLean.Proofs.base.intfuncs.gcdMath a.val b.val) := ⟨hmin, hmax⟩
    rw [if_pos hfit] at h
    rw [if_pos hmax]
    obtain ⟨d, u, v, hcall, hd, hbez, hzero⟩ := h
    refine ⟨d, u, v, ?_, hd, hbez, ?_⟩
    · rw [hcall]
      rfl
    · intro hz
      exact (hzero hz).2
  · have hfit : ¬ JuliaLean.Proofs.base.intfuncs.fits t
        (JuliaLean.Proofs.base.intfuncs.gcdMath a.val b.val) := fun hf => hmax hf.2
    rw [if_neg hfit] at h
    rw [if_neg hmax]
    cases hcall : JuliaLean.base.intfuncs.gcdxBits a b with
    | ok result => rw [hcall] at h; cases h
    | error err =>
      rw [hcall] at h
      cases err with
      | domainError message => exact ⟨message, rfl⟩
      | _ => cases h

end JuliaLean.Proofs.base.intfuncs.Models2Group16

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean JuliaLean.Reasonable JuliaLean.base.intfuncs
open JuliaLean.base.intfuncs.Models2Group16

def GcdxIntegerBitsBezoutReasonable : Prop :=
  ∀ (W : Type) (world : W) (t : IntTy) (a b : JInt t),
    ReasonableJInt a → ReasonableJInt b →
    let expected : Int := Nat.gcd a.val.natAbs b.val.natAbs
    let observed := gcdxIntegerBits (World := W) a b world
    if expected ≤ t.max then
      ∃ d u v, observed = some (.ok ((d, u, v), world)) ∧
        d.val = expected ∧
        (a.val * u.val + b.val * v.val - d.val) % (2 ^ t.bits : Int) = 0 ∧
        (a.val = 0 ∧ b.val = 0 → u.val = 0 ∧ v.val = 0)
    else
      ∃ message, observed = some (.error (.jl (.domainError message), world))

theorem GcdxIntegerBitsBezoutReasonable_weaken :
    GcdxIntegerBitsBezout → GcdxIntegerBitsBezoutReasonable := by
  intro h W world t a b _ _
  apply h

theorem GcdxIntegerBitsBezoutReasonable_proven : GcdxIntegerBitsBezoutReasonable := by
  intro W world t a b _ _
  exact batch_gcdx_spec world t a b

theorem GcdxIntegerBitsBezout_proven : GcdxIntegerBitsBezout := by
  intro W world t a b
  exact batch_gcdx_spec world t a b

end JuliaLean.Proofs.base.intfuncs.Models2Group16

namespace JuliaLean.Proofs.base.intfuncs.GcdxNative

open JuliaLean.Registry
open JuliaLean.Proofs.base.intfuncs.Models2Group16

def entries : List Entry := [
  { id := "intfuncs-gcdx-integer-native-bezout",
    juliaFile := "base/intfuncs.jl",
    juliaFns := ["gcdx(a::T, b::T) where {T<:Integer}",
      "_gcdx_update(s0::T, q::T, s1::T) where {T<:Unsigned}", "_gcdx_update(s0, q, s1)"],
    statement := "For every native integer width and input pair, gcdx terminates with the mathematical nonnegative gcd and modular Bezout coefficients, with zero coefficients for both-zero input; an unrepresentable gcd raises DomainError, and the world is unchanged.",
    source := "base/intfuncs.jl:189-190,192-204,224-260",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.intfuncs.Models2Group16.GcdxIntegerBitsBezout,
    thm := some ``GcdxIntegerBitsBezout_proven,
    rprop := some ``GcdxIntegerBitsBezoutReasonable,
    rweaken := some ``GcdxIntegerBitsBezoutReasonable_weaken,
    rstatus := .proven, rthm := some ``GcdxIntegerBitsBezoutReasonable_proven,
    notes := "No native input or intermediate-range premise is excluded. gcdxIntegerBits actually invokes gcdxInteger, gcdxUpdateSelected, gcdxUpdateUnsigned/gcdxUpdateGeneric, and the installed tuple indexed-iterate model. The source's distinct zero calls, repeated predicates/abs, custom update dispatch, non-Bool errors and unbounded loop are preserved in the model. This property is a concrete Base instantiation; no callee correctness laws are assumed." }
]

end JuliaLean.Proofs.base.intfuncs.GcdxNative
