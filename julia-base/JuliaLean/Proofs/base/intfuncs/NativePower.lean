import JuliaLean.Proofs.base.intfuncs.NativePowerCommon

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean JuliaLean.base.intfuncs
open JuliaLean.base.intfuncs.Models2Group16

private def batchPowerSquares {t : IntTy} : Nat → JInt t → JInt t
  | 0, x => x
  | n + 1, x => batchPowerSquares n (JuliaLean.base.int.mul x x)

private theorem batch_power_squares {t : IntTy} (n : Nat) (x : JInt t) :
    powerSquares (fun a b => pure (JuliaLean.base.int.mul a b)) n x =
      .ok (batchPowerSquares n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [powerSquares, JuliaLean.Proofs.base.intfuncs.repeatM_succ]
    change powerSquares (fun a b => pure (JuliaLean.base.int.mul a b)) n
      (JuliaLean.base.int.mul x x) = _
    exact ih _

private theorem batch_power_squares_ok {t : IntTy} (n : Nat) (x : JInt t) :
    powerSquares (fun a b => Except.ok (JuliaLean.base.int.mul a b)) n x =
      .ok (batchPowerSquares n x) :=
  batch_power_squares n x

private def batchPowerGtStep {W : Type} {t : IntTy} (s : JInt t × JInt64) :
    JuliaLean.base.io.M W (Sum (JInt t × JInt64) (JInt t × JInt64)) := do
  let count := JuliaLean.base.int.sub s.2 (JuliaLean.base.int.lit .i64 1)
  if 0 < count.val then
    pure (.inr (JuliaLean.base.int.mul s.1 s.1, count))
  else pure (.inl (s.1, count))

private def batchPowerGeStep {W : Type} {t : IntTy} (s : JInt t × JInt64) :
    JuliaLean.base.io.M W (Sum (JInt t × JInt64) (JInt t × JInt64)) := do
  let count := JuliaLean.base.int.sub s.2 (JuliaLean.base.int.lit .i64 1)
  if 0 ≤ count.val then
    pure (.inr (JuliaLean.base.int.mul s.1 s.1, count))
  else pure (.inl (s.1, count))

private theorem batch_while_done {W S A : Type} (step : S → JuliaLean.base.io.M W (Sum A S))
    (s : S) (w w' : W) (a : A) (h : step s w = some (.ok (.inl a, w'))) :
    JuliaLean.base.io.whileLoop step s w = some (.ok (a, w')) := by
  rw [JuliaLean.base.io.whileLoop.eq_def, h]

private theorem batch_while_next {W S A : Type} (step : S → JuliaLean.base.io.M W (Sum A S))
    (s s' : S) (w w' : W) (h : step s w = some (.ok (.inr s', w'))) :
    JuliaLean.base.io.whileLoop step s w = JuliaLean.base.io.whileLoop step s' w' := by
  conv => lhs; rw [JuliaLean.base.io.whileLoop.eq_def]
  rw [h]

private theorem batch_power_counter_pred (n : Nat) (hn : n ≤ 128) :
    JuliaLean.base.int.sub (JuliaLean.base.int.lit .i64 (n : Int))
        (JuliaLean.base.int.lit .i64 1) = JuliaLean.base.int.lit .i64 ((n : Int) - 1) :=
  batch_power_sub_one _ (by omega)

private theorem batch_power_counter_succ (n : Nat) (hn : n + 1 ≤ 128) :
    JuliaLean.base.int.sub (JuliaLean.base.int.lit .i64 ((n + 1 : Nat) : Int))
        (JuliaLean.base.int.lit .i64 1) = JuliaLean.base.int.lit .i64 (n : Int) := by
  rw [batch_power_counter_pred _ hn, Int.natCast_add, Int.natCast_one, Int.add_sub_cancel]

private theorem batch_power_gt_loop {W : Type} {t : IntTy} (w : W) :
    ∀ (n : Nat) (x : JInt t), n ≤ 128 →
      JuliaLean.base.io.whileLoop batchPowerGtStep
        (x, JuliaLean.base.int.lit .i64 (n : Int)) w =
      some (.ok ((batchPowerSquares (n - 1) x,
        JuliaLean.base.int.lit .i64 (if n = 0 then -1 else 0)), w)) := by
  intro n
  induction n with
  | zero =>
    intro x _
    apply batch_while_done
    have hlt : ¬ (0 : Int) < -1 := by decide
    have subZero : JuliaLean.base.int.sub (JuliaLean.base.int.lit .i64 0)
        (JuliaLean.base.int.lit .i64 1) = JuliaLean.base.int.lit .i64 (-1) :=
      batch_power_sub_one 0 (by decide)
    simp only [batchPowerGtStep, Int.natCast_zero, subZero, batch_power_lit (-1) (by decide),
      hlt, if_neg, io_pure, Nat.zero_sub, batchPowerSquares, ↓reduceIte]
  | succ n ih =>
    intro x hn
    cases n with
    | zero =>
      apply batch_while_done
      simp only [batchPowerGtStep, batch_power_counter_succ 0 (by decide),
        Int.natCast_zero, batch_power_lit 0 (by decide), Int.lt_irrefl,
        if_neg, io_pure, batchPowerSquares, Nat.succ_sub_one, Nat.succ_ne_zero, ↓reduceIte]
    | succ n =>
      have hstep : batchPowerGtStep
          (x, JuliaLean.base.int.lit .i64 ((n.succ.succ : Nat) : Int)) w =
          some (.ok (.inr (JuliaLean.base.int.mul x x,
            JuliaLean.base.int.lit .i64 (n.succ : Int)), w)) := by
        have ht : (0 : Int) < (n.succ : Int) := by omega
        simp only [batchPowerGtStep, batch_power_counter_succ n.succ hn,
          batch_power_lit (n.succ : Int) (by omega), if_pos ht, io_pure]
      rw [batch_while_next _ _ _ _ _ hstep]
      simpa only [Nat.succ_sub_one, Nat.succ_ne_zero, ↓reduceIte, batchPowerSquares] using
        ih (JuliaLean.base.int.mul x x) (by omega)

private theorem batch_power_ge_loop {W : Type} {t : IntTy} (w : W) :
    ∀ (n : Nat) (x : JInt t), n ≤ 128 →
      JuliaLean.base.io.whileLoop batchPowerGeStep
        (x, JuliaLean.base.int.lit .i64 (n : Int)) w =
      some (.ok ((batchPowerSquares n x, JuliaLean.base.int.lit .i64 (-1)), w)) := by
  intro n
  induction n with
  | zero =>
    intro x _
    apply batch_while_done
    have hle : ¬ (0 : Int) ≤ -1 := by decide
    have subZero : JuliaLean.base.int.sub (JuliaLean.base.int.lit .i64 0)
        (JuliaLean.base.int.lit .i64 1) = JuliaLean.base.int.lit .i64 (-1) :=
      batch_power_sub_one 0 (by decide)
    simp only [batchPowerGeStep, Int.natCast_zero, subZero, batch_power_lit (-1) (by decide),
      hle, if_neg, io_pure, batchPowerSquares, ↓reduceIte]
  | succ n ih =>
    intro x hn
    have hstep : batchPowerGeStep (x, JuliaLean.base.int.lit .i64 (n.succ : Int)) w =
        some (.ok (.inr (JuliaLean.base.int.mul x x,
          JuliaLean.base.int.lit .i64 (n : Int)), w)) := by
      simp only [batchPowerGeStep, batch_power_counter_succ n hn,
        batch_power_lit (n : Int) (by omega), if_pos (Int.natCast_nonneg n), io_pure]
    rw [batch_while_next _ _ _ _ _ hstep]
    simpa only [batchPowerSquares] using ih (JuliaLean.base.int.mul x x) (by omega)

private def batchPowerOuterStep {W : Type} {t e : IntTy}
    (s : JInt t × JInt t × JInt e) :
    JuliaLean.base.io.M W (Sum (JInt t) (JInt t × JInt t × JInt e)) := do
  let (x, y, p) := s
  if 0 < p.val then
    let count := JuliaLean.base.int.add (JuliaLean.base.int.trailing_zeros p)
      (JuliaLean.base.int.lit .i64 1)
    let p := JuliaLean.base.int.shr_Int p count
    let (x, _) ← JuliaLean.base.io.whileLoop batchPowerGeStep (x, count)
    pure (.inr (x, JuliaLean.base.int.mul y x, p))
  else pure (.inl y)

private theorem batch_power_outer_done {W : Type} (w : W) {t e : IntTy}
    (x y : JInt t) (p : JInt e) (nonpositive : p.val ≤ 0) :
    JuliaLean.base.io.whileLoop batchPowerOuterStep (x, y, p) w = some (.ok (y, w)) := by
  apply batch_while_done
  unfold batchPowerOuterStep
  dsimp only
  rw [if_neg (Int.not_lt_of_ge nonpositive), io_pure]

private theorem batch_power_outer_next {W : Type} (w : W) {t e : IntTy}
    (x y : JInt t) (p : JInt e) (positive : 0 < p.val)
    (z : Nat) (count : JuliaLean.base.int.add (JuliaLean.base.int.trailing_zeros p)
      (JuliaLean.base.int.lit .i64 1) = JuliaLean.base.int.lit .i64 (z : Int))
    (small : z ≤ 128) :
    JuliaLean.base.io.whileLoop batchPowerOuterStep (x, y, p) w =
      JuliaLean.base.io.whileLoop batchPowerOuterStep
        (batchPowerSquares z x, JuliaLean.base.int.mul y (batchPowerSquares z x),
          JuliaLean.base.int.shr_Int p (JuliaLean.base.int.lit .i64 (z : Int))) w := by
  apply batch_while_next
  unfold batchPowerOuterStep
  dsimp only
  rw [if_pos positive, count, io_bind, batch_power_ge_loop w z x small]
  simp only [io_pure, Prod.fst, Prod.snd]

private theorem batch_power_loop_next {A E : Type} (eo : IntegerOps E) (mul : A → A → A)
    (squares : Nat → A → A)
    (hsquares : ∀ n x, powerSquares (fun a b => pure (mul a b)) n x = .ok (squares n x))
    (fuel : Nat) (x y : A) (p : E) (positive : 0 < eo.value p) :
    let z := eo.trailingZeros p + 1
    let newX := squares z x
    let newP := eo.shiftRight p z
    powerLoop eo (fun a b => pure (mul a b)) (fuel + 1) x y p =
      powerLoop eo (fun a b => pure (mul a b)) fuel newX (mul y newX) newP := by
  dsimp only
  simp only [Pure.pure, Except.pure] at hsquares
  simp only [powerLoop, if_neg (Int.not_le_of_gt positive), hsquares, Bind.bind,
    Except.bind, Pure.pure, Except.pure]

private theorem batch_power_rank_simulation {S R : Type}
    (rank : S → Nat) (run : S → R) (loop : Nat → S → R)
    (stop : ∀ fuel s, rank s = 0 → run s = loop fuel s)
    (step : ∀ fuel s, 0 < rank s → ∃ next,
      rank next < rank s ∧ run s = run next ∧ loop (fuel + 1) s = loop fuel next) :
    ∀ fuel s, rank s ≤ fuel → run s = loop fuel s := by
  intro fuel
  induction fuel with
  | zero =>
    intro s hs
    exact stop 0 s (Nat.le_antisymm hs (Nat.zero_le _))
  | succ fuel ih =>
    intro s hs
    by_cases hz : rank s = 0
    · exact stop _ s hz
    · obtain ⟨next, hlt, hrun, hloop⟩ := step fuel s (by omega)
      exact hrun.trans ((ih next (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hs))).trans hloop.symm)

private def batchPowerLoop {W : Type} (w : W) (t e : IntTy)
    (fuel : Nat) (s : JInt t × JInt t × JInt e) :=
  JuliaLean.base.io.liftJl
    (powerLoop (bitsOps e) (fun a b => pure (JuliaLean.base.int.mul a b)) fuel s.1 s.2.1 s.2.2) w

private def batchPowerNext {t e : IntTy} (x y : JInt t) (p : JInt e) :
    JInt t × JInt t × JInt e :=
  let z := (bitsOps e).trailingZeros p + 1
  let a := batchPowerSquares z x
  (a, JuliaLean.base.int.mul y a, (bitsOps e).shiftRight p z)

private theorem batch_power_shift {e : IntTy} (p : JInt e) (hp : 0 < p.val) :
    let z := (bitsOps e).trailingZeros p
    let q := (bitsOps e).shiftRight p (z + 1)
    0 ≤ q.val ∧ p.val.toNat = 2 ^ z * (1 + 2 * q.val.toNat) := by
  have h := JuliaLean.Proofs.base.intfuncs.bitsOps_trailing_shift e p
    (show 0 < (bitsOps e).value p from hp)
  dsimp only at h ⊢
  rw [bitsOps_value_eq, bitsOps_value_eq] at h
  exact h

private theorem batch_power_shift_rank (z p q : Nat)
    (h : p = 2 ^ z * (1 + 2 * q)) : q < p := by
  rw [h]
  exact Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

private theorem batch_power_rank_decreases {e : IntTy} (p : JInt e) (hp : 0 < p.val) :
    ((bitsOps e).shiftRight p ((bitsOps e).trailingZeros p + 1)).val.toNat < p.val.toNat :=
  batch_power_shift_rank _ _ _ (batch_power_shift p hp).2

private theorem batch_power_next_io {W : Type} (w : W) {t e : IntTy}
    (x y : JInt t) (p : JInt e) (hp : 0 < p.val) :
    JuliaLean.base.io.whileLoop batchPowerOuterStep (x, y, p) w =
      JuliaLean.base.io.whileLoop batchPowerOuterStep (batchPowerNext x y p) w := by
  let z := (bitsOps e).trailingZeros p
  have hz : z < 128 := batch_power_count_lt p hp
  have hc : JuliaLean.base.int.add (JuliaLean.base.int.trailing_zeros p)
      (JuliaLean.base.int.lit .i64 1) = JuliaLean.base.int.lit .i64 ((z + 1 : Nat) : Int) := by
    have countBounds : (0 : Int) ≤ z ∧ (z : Int) ≤ 128 :=
      ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.le_of_lt hz)⟩
    rw [(batch_power_trailing p).1, batch_power_add_one _ countBounds,
      Int.natCast_add, Int.natCast_one]
  let a := batchPowerSquares (z + 1) x
  let b := JuliaLean.base.int.mul y a
  have hs := (JuliaLean.Proofs.base.intfuncs.bitsOps_shiftRight_eq e p (z + 1)).symm
  have hstate := congrArg (fun p' => (a, b, p')) hs
  exact (batch_power_outer_next w x y p hp (z + 1) hc (Nat.succ_le_of_lt hz)).trans
    (congrArg (fun s => JuliaLean.base.io.whileLoop batchPowerOuterStep s w) hstate)

private theorem batch_power_next_pure {W : Type} (w : W) {t e : IntTy}
    (fuel : Nat) (x y : JInt t) (p : JInt e) (hp : 0 < p.val) :
    batchPowerLoop w t e (fuel + 1) (x, y, p) =
      batchPowerLoop w t e fuel (batchPowerNext x y p) := by
  dsimp only [batchPowerLoop, batchPowerNext, Prod.fst, Prod.snd]
  have valuePositive : 0 < (bitsOps e).value p := by simpa only [bitsOps_value_eq] using hp
  have h := batch_power_loop_next (bitsOps e) (@JuliaLean.base.int.mul t)
    (@batchPowerSquares t) (@batch_power_squares_ok t) fuel x y p valuePositive
  exact congrArg (fun r : Jl (JInt t) => JuliaLean.base.io.liftJl r w) h

private theorem batch_power_outer_bridge {W : Type} (w : W) (t e : IntTy) :
    ∀ fuel (x y : JInt t) (p : JInt e), 0 ≤ p.val → p.val.toNat ≤ fuel →
      JuliaLean.base.io.whileLoop batchPowerOuterStep (x, y, p) w =
        batchPowerLoop w t e fuel (x, y, p) := by
  let rank (s : JInt t × JInt t × JInt e) := s.2.2.val.toNat
  let run (s : JInt t × JInt t × JInt e) :=
    JuliaLean.base.io.whileLoop batchPowerOuterStep s w
  intro fuel x y p _ hf
  refine batch_power_rank_simulation rank run (batchPowerLoop w t e) ?_ ?_ fuel (x, y, p) hf
  · intro n s hz
    rcases s with ⟨a, b, p⟩
    have h : p.val ≤ 0 := Int.toNat_eq_zero.mp hz
    change JuliaLean.base.io.whileLoop batchPowerOuterStep (a, b, p) w = _
    rw [batch_power_outer_done w a b p h]
    cases n <;> simp only [batchPowerLoop, powerLoop, bitsOps_value_eq, h,
      if_true, Pure.pure, Except.pure, io_liftJl]
  · intro n s positive
    rcases s with ⟨a, b, p⟩
    have hp : 0 < p.val := by
      change 0 < p.val.toNat at positive
      omega
    exact ⟨batchPowerNext a b p, batch_power_rank_decreases p hp,
      batch_power_next_io w a b p hp, batch_power_next_pure w n a b p hp⟩

private theorem batch_power_gt_step_eq {W : Type} (t e : IntTy) :
    (fun (state : JInt t × JInt64) => do
      let count ← (powerBitsOps (World := W) t e).subCounter state.2
        (JuliaLean.base.int.lit .i64 1)
      if ← (powerBitsOps (World := W) t e).counterGreater count
          (JuliaLean.base.int.lit .i64 0) then
        let x ← powerMultiply (powerBitsOps (World := W) t e) .baseStar state.1 state.1
        pure (.inr (x, count))
      else pure (.inl (state.1, count))) = (batchPowerGtStep (W := W) (t := t)) := by
  funext state world
  simp [powerBitsOps, powerMultiply, batch_power_mul, batchPowerGtStep,
    JuliaLean.base.operators.greaterThan, JuliaLean.Proofs.base.int.lt_eq,
    show (JuliaLean.base.int.lit .i64 0).val = 0 from rfl]
  split <;> rfl

private theorem batch_power_ge_step_eq {W : Type} (t e : IntTy) :
    (fun (state : JInt t × JInt64) => do
      let count ← (powerBitsOps (World := W) t e).subCounter state.2
        (JuliaLean.base.int.lit .i64 1)
      if ← (powerBitsOps (World := W) t e).counterGreaterEqual count
          (JuliaLean.base.int.lit .i64 0) then
        let x ← powerMultiply (powerBitsOps (World := W) t e) .baseStar state.1 state.1
        pure (.inr (x, count))
      else pure (.inl (state.1, count))) = (batchPowerGeStep (W := W) (t := t)) := by
  funext state world
  simp [powerBitsOps, powerMultiply, batch_power_mul, batchPowerGeStep,
    JuliaLean.base.operators.greaterEqual, JuliaLean.Proofs.base.int.le_eq,
    show (JuliaLean.base.int.lit .i64 0).val = 0 from rfl]
  split <;> rfl

private theorem batch_power_outer_step_eq {W : Type} (t e : IntTy) :
    (fun (state : JInt t × JInt t × JInt e) => do
      let (x, y, p) := state
      if ← (powerBitsOps (World := W) t e).exponentGreater p
          (JuliaLean.base.int.lit .i64 0) then
        let count ← (powerBitsOps (World := W) t e).trailingZeros p
        let count ← (powerBitsOps (World := W) t e).addCounter count
          (JuliaLean.base.int.lit .i64 1)
        let p ← (powerBitsOps (World := W) t e).shiftRight p count
        let (x, _) ← JuliaLean.base.io.whileLoop batchPowerGeStep (x, count)
        let y ← powerMultiply (powerBitsOps (World := W) t e) .baseStar y x
        pure (.inr (x, y, p))
      else pure (.inl y)) = (batchPowerOuterStep (W := W) (t := t) (e := e)) := by
  funext state world
  rcases state with ⟨x, y, p⟩
  simp only [powerBitsOps, powerMultiply, batch_power_mul, batchPowerOuterStep,
    JuliaLean.base.operators.greaterThan, JuliaLean.Proofs.base.int.lt_eq,
    show (JuliaLean.base.int.lit .i64 0).val = 0 from rfl,
    io_bind, io_pure, decide_eq_true_eq]
  split <;> rfl

private theorem batch_power_entry {A E : Type} (eo : IntegerOps E) (mul : A → A → A)
    (squares : Nat → A → A)
    (hsquares : ∀ n x, powerSquares (fun a b => pure (mul a b)) n x = .ok (squares n x))
    (one : A → A) (neg : A → Jl A) (isone : A → Bool)
    (x : A) (p : E) (hp0 : eo.value p ≠ 0) (hp1 : eo.value p ≠ 1)
    (hp2 : eo.value p ≠ 2) (hneg : ¬ eo.value p < 0) :
    let z := eo.trailingZeros p
    let q := eo.shiftRight p (z + 1)
    let a := squares (z - 1) (if 0 < z then mul x x else x)
    powerLoop eo (fun u v => pure (mul u v)) (eo.value q).natAbs a a q =
      JuliaLean.base.intfuncs.powerBySquaring eo (fun u v => pure (mul u v))
        true pure pure pure id one neg isone (fun u v => pure (mul u v)) true
        x p throwPowerDomain_Integer := by
  dsimp only
  have positiveCount : ∀ n : Nat, n + 1 > 1 ↔ 0 < n := by intro n; omega
  simp only [Pure.pure, Except.pure] at hsquares
  by_cases hz : 0 < eo.trailingZeros p <;>
    simp only [JuliaLean.base.intfuncs.powerBySquaring, Bind.bind, Except.bind, Pure.pure,
      Except.pure, hp0, hp1, hp2, hneg, ↓reduceIte, positiveCount, hz, Nat.add_sub_cancel,
      hsquares]

private theorem batch_power_pure_entry {t e : IntTy} (x : JInt t) (p : JInt e)
    (hp0 : p.val ≠ 0) (hp1 : p.val ≠ 1) (hp2 : p.val ≠ 2) (hneg : ¬ p.val < 0) :
    let z := (bitsOps e).trailingZeros p
    let q := (bitsOps e).shiftRight p (z + 1)
    let initial := if 0 < z then JuliaLean.base.int.mul x x else x
    let a := batchPowerSquares (z - 1) initial
    powerLoop (bitsOps e) (fun u v => pure (JuliaLean.base.int.mul u v))
      q.val.natAbs a a q = powerBits x p := by
  have h := batch_power_entry (bitsOps e) JuliaLean.base.int.mul batchPowerSquares
    batch_power_squares_ok (fun _ => JuliaLean.base.int.lit t 1)
    (fun a => pure (JuliaLean.base.int.neg a)) (fun a => decide (a.val = 1))
    x p hp0 hp1 hp2 hneg
  dsimp only at h ⊢
  rw [bitsOps_value_eq] at h
  unfold powerBits
  exact h

set_option maxRecDepth 32768 in
private theorem batch_power_positive_bridge {W : Type} (w : W)
    (t e : IntTy) (x : JInt t) (p : JInt e) (hp1pos : 0 < p.val)
    (hp1 : p.val ≠ 1) (hp2 : p.val ≠ 2) :
    JuliaLean.base.intfuncs.Models2Group16.powerBySquaring
      (powerBitsOps (World := W) t e) x p .baseStar w =
    JuliaLean.base.io.liftJl (powerBits x p) w := by
  have h1 : (JuliaLean.base.int.lit .i64 1).val = 1 := rfl
  have h0 : (JuliaLean.base.int.lit .i64 0).val = 0 := rfl
  have h2 : (JuliaLean.base.int.lit .i64 2).val = 2 := rfl
  have hp0 := Int.ne_of_gt hp1pos
  have hneg : ¬ p.val < 0 := Int.not_lt_of_ge (Int.le_of_lt hp1pos)
  let z := (bitsOps e).trailingZeros p
  let q := (bitsOps e).shiftRight p (z + 1)
  have hz : z < 128 := batch_power_count_lt p hp1pos
  have htr := (batch_power_trailing p).1
  have hcount : JuliaLean.base.int.add (JuliaLean.base.int.trailing_zeros p)
      (JuliaLean.base.int.lit .i64 1) = JuliaLean.base.int.lit .i64 ((z + 1 : Nat) : Int) := by
    have countBounds : (0 : Int) ≤ z ∧ (z : Int) ≤ 128 :=
      ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.le_of_lt hz)⟩
    rw [htr, batch_power_add_one _ countBounds, Int.natCast_add, Int.natCast_one]
  have hdec : JuliaLean.base.int.sub (JuliaLean.base.int.lit .i64 ((z + 1 : Nat) : Int))
      (JuliaLean.base.int.lit .i64 1) = JuliaLean.base.int.lit .i64 (z : Int) := by
    exact batch_power_counter_succ z (Nat.succ_le_of_lt hz)
  have hq0 : 0 ≤ q.val := (batch_power_shift p hp1pos).1
  let initial := if 0 < z then JuliaLean.base.int.mul x x else x
  have hfirst := batch_power_gt_loop w z initial (Nat.le_of_lt hz)
  have houter := batch_power_outer_bridge w t e q.val.natAbs
    (batchPowerSquares (z - 1) initial) (batchPowerSquares (z - 1) initial) q
    hq0 ((show ∀ n : Int, n.toNat ≤ n.natAbs by intro n; cases n <;> simp) _)
  have hcz : (0 < (z : Int)) ↔ 0 < z := by omega
  have zBounds : (-2 : Int) ≤ z ∧ (z : Int) ≤ 130 :=
    ⟨Int.le_trans (by decide) (Int.natCast_nonneg _),
      Int.ofNat_le.mpr (Nat.le_trans (Nat.le_of_lt hz) (by decide))⟩
  let run := JuliaLean.base.io.whileLoop batchPowerOuterStep
    (batchPowerSquares (z - 1) initial, batchPowerSquares (z - 1) initial, q) w
  calc
    _ = run := by
      as_aux_lemma =>
        unfold JuliaLean.base.intfuncs.Models2Group16.powerBySquaring
        rw [batch_power_gt_step_eq, batch_power_ge_step_eq, batch_power_outer_step_eq]
        simp only [powerBitsOps, batch_power_mul, JuliaLean.base.promotion.promoteTypeSame,
          JuliaLean.base.number.convertSame, JuliaLean.base.number.copy,
          JuliaLean.Proofs.base.int.eq_eq, JuliaLean.Proofs.base.int.lt_eq,
          JuliaLean.base.operators.greaterThan, h0, h1, h2, hp0, hp1, hp2, hneg,
          decide_false, Bool.false_eq_true, ↓reduceIte, io_bind, io_pure,
          hcount, hdec, batch_power_lit (z : Int) zBounds, decide_eq_true_eq, hcz]
        have shift : JuliaLean.base.int.shr_Int p
            (JuliaLean.base.int.lit .i64 ((z + 1 : Nat) : Int)) = q :=
          (JuliaLean.Proofs.base.intfuncs.bitsOps_shiftRight_eq e p (z + 1)).symm
        rw [shift]
        by_cases hz0 : 0 < z
        all_goals
          simp only [initial, hz0, ↓reduceIte] at hfirst
          simp only [run, initial, hz0, ↓reduceIte, io_bind, io_pure, hfirst]
    _ = batchPowerLoop w t e q.val.natAbs
        (batchPowerSquares (z - 1) initial, batchPowerSquares (z - 1) initial, q) := houter
    _ = _ := by
      dsimp only [batchPowerLoop, Prod.fst, Prod.snd]
      exact congrArg (fun r : Jl (JInt t) => JuliaLean.base.io.liftJl r w)
        (batch_power_pure_entry x p hp0 hp1 hp2 hneg)

set_option maxRecDepth 32768 in
private theorem batch_power_nonnegative_bridge {W : Type} (w : W)
    (t e : IntTy) (x : JInt t) (p : JInt e) (hp : 0 ≤ p.val) :
    JuliaLean.base.intfuncs.Models2Group16.powerBySquaring
      (powerBitsOps (World := W) t e) x p .baseStar w =
    JuliaLean.base.io.liftJl (powerBits x p) w := by
  have h1 : (JuliaLean.base.int.lit .i64 1).val = 1 := rfl
  have h0 : (JuliaLean.base.int.lit .i64 0).val = 0 := rfl
  have h2 : (JuliaLean.base.int.lit .i64 2).val = 2 := rfl
  by_cases hp1 : p.val = 1
  · as_aux_lemma =>
      unfold JuliaLean.base.intfuncs.Models2Group16.powerBySquaring
      simp [powerBitsOps, batch_power_mul, JuliaLean.base.promotion.promoteTypeSame,
        JuliaLean.base.number.convertSame, JuliaLean.base.number.copy,
        JuliaLean.Proofs.base.int.eq_eq, h1, hp1, powerBits,
        JuliaLean.base.intfuncs.powerBySquaring, bitsOps, bitOps, Pure.pure, Except.pure, Bind.bind, Except.bind]
  by_cases hp0 : p.val = 0
  · as_aux_lemma =>
      unfold JuliaLean.base.intfuncs.Models2Group16.powerBySquaring
      simp [powerBitsOps, batch_power_mul, JuliaLean.base.promotion.promoteTypeSame,
        JuliaLean.base.number.convertSame, JuliaLean.base.number.copy,
        JuliaLean.Proofs.base.int.eq_eq, h1, h0, hp1, hp0,
        JuliaLean.base.number.oneValue, batch_gcdx_one,
        powerBits, JuliaLean.base.intfuncs.powerBySquaring, bitsOps, bitOps, Pure.pure, Except.pure, Bind.bind, Except.bind]
  by_cases hp2 : p.val = 2
  · as_aux_lemma =>
      unfold JuliaLean.base.intfuncs.Models2Group16.powerBySquaring
      simp [powerBitsOps, batch_power_mul, JuliaLean.base.promotion.promoteTypeSame,
        JuliaLean.base.number.convertSame, JuliaLean.base.number.copy,
        JuliaLean.Proofs.base.int.eq_eq, h1, h0, h2, hp1, hp0, hp2,
        powerBits, JuliaLean.base.intfuncs.powerBySquaring, bitsOps, bitOps, Pure.pure, Except.pure, Bind.bind, Except.bind]
  have hp1pos : 0 < p.val :=
    Int.lt_of_not_ge (fun nonpositive => hp0 (Int.le_antisymm nonpositive hp))
  exact batch_power_positive_bridge w t e x p hp1pos hp1 hp2

private theorem batch_power_unit_one (t : IntTy) (x : JInt t) :
    (x.val - 1) % (2 ^ t.bits : Int) = 0 ↔ x.val = 1 := by
  constructor
  · intro h
    have hm : x.val % ((2 ^ t.bits : Nat) : Int) = 1 % ((2 ^ t.bits : Nat) : Int) := by
      simpa only [Int.natCast_pow, Int.ofNat_two] using
        (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h)
    have hw := JuliaLean.Proofs.base.int.wrapInt_congr t hm
    rw [wrapInt_of_inRange t x.val x.property,
      wrapInt_of_inRange t 1 (opusGcdx.fits01 t).2] at hw
    exact hw
  · intro h
    simp [h]

private theorem batch_power_unit_neg_one (t : IntTy) (x : JInt t) :
    (x.val + 1) % (2 ^ t.bits : Int) = 0 ↔ (JuliaLean.base.int.neg x).val = 1 := by
  have hn : (JuliaLean.base.int.neg x).val = wrapInt t (-x.val) := by
    change (JuliaLean.base.int.neg_int x).val = _
    rw [JuliaLean.Proofs.base.int.neg_int_val]
  constructor
  · intro h
    have hd : (2 ^ t.bits : Int) ∣ -x.val - 1 := by
      have hh := Int.dvd_neg.mpr (Int.dvd_of_emod_eq_zero h)
      have heq : -(x.val + 1) = -x.val - 1 := by omega
      simpa only [heq] using hh
    have hm : (-x.val) % ((2 ^ t.bits : Nat) : Int) = 1 % ((2 ^ t.bits : Nat) : Int) := by
      simpa only [Int.natCast_pow, Int.ofNat_two] using
        (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd))
    have hw := JuliaLean.Proofs.base.int.wrapInt_congr t hm
    rw [← hn, wrapInt_of_inRange t 1 (opusGcdx.fits01 t).2] at hw
    exact hw
  · intro h
    have hd := opusGcdx.wrap_dvd t (-x.val)
    rw [← hn, h] at hd
    apply Int.emod_eq_zero_of_dvd
    have heq : (1 : Int) - -x.val = x.val + 1 := by omega
    simpa only [heq] using hd

private theorem batch_power_negative_inverse (t e : IntTy) (x : JInt t) (p : JInt e)
    (hp : p.val < 0) (unit : (x.val - 1) % (2 ^ t.bits : Int) = 0 ∨
      (x.val + 1) % (2 ^ t.bits : Int) = 0)
    (r : JInt t) (hr : r.val = if p.val % 2 = 0 then 1 else x.val) :
    (r.val * x.val ^ p.val.natAbs - 1) % (2 ^ t.bits : Int) = 0 := by
  rcases unit with hunit | hunit
  · have hx : x.val = 1 := (batch_power_unit_one t x).mp hunit
    simp [hr, hx, Int.one_pow]
  · have hd : (2 ^ t.bits : Int) ∣ x.val - (-1) := by
      have heq : x.val - (-1) = x.val + 1 := by omega
      rw [heq]
      exact Int.dvd_of_emod_eq_zero hunit
    have hpow := Int.dvd_trans hd (opusPowmod.pow_sub_dvd x.val (-1) p.val.natAbs)
    have hnegpow := JuliaLean.Derived.Topic4.Group12.binomial_neg_one_pow
      (p.val.natAbs : Int) (Int.natCast_nonneg _)
    rw [Int.toNat_natCast] at hnegpow
    have hpar : ((p.val.natAbs : Int) % 2 = 0) ↔ p.val % 2 = 0 := by omega
    by_cases heven : p.val % 2 = 0
    · have heven' : (p.val.natAbs : Int) % 2 = 0 := hpar.mpr heven
      simp only [heven', ne_eq, not_true_eq_false, ↓reduceIte] at hnegpow
      rw [hnegpow] at hpow
      rw [hr, if_pos heven, Int.one_mul]
      exact Int.emod_eq_zero_of_dvd hpow
    · have heven' : (p.val.natAbs : Int) % 2 ≠ 0 := fun h => heven (hpar.mp h)
      simp only [heven', ne_eq, not_false_eq_true, ↓reduceIte] at hnegpow
      rw [hnegpow] at hpow
      rw [hr, if_neg heven]
      apply Int.emod_eq_zero_of_dvd
      have hprod := Int.dvd_sub (Int.dvd_trans hpow (Int.dvd_mul_left x.val _)) hd
      have heq : x.val * (x.val ^ p.val.natAbs - (-1)) - (x.val - (-1)) =
          x.val * x.val ^ p.val.natAbs - 1 := by
        rw [Int.mul_sub, Int.mul_neg, Int.mul_one]
        omega
      simpa only [heq] using hprod

private theorem batch_power_spec {W : Type} (world : W) (t e : IntTy)
    (x : JInt t) (p : JInt e) :
    let modulus : Int := 2 ^ t.bits
    let observed := JuliaLean.base.intfuncs.Models2Group16.powerBySquaring
      (powerBitsOps (World := W) t e) x p .baseStar world
    if 0 ≤ p.val then
      ∃ result, observed = some (.ok (result, world)) ∧
        (result.val - x.val ^ p.val.toNat) % modulus = 0
    else if (x.val - 1) % modulus = 0 ∨ (x.val + 1) % modulus = 0 then
      ∃ result, observed = some (.ok (result, world)) ∧
        (result.val * x.val ^ p.val.natAbs - 1) % modulus = 0
    else
      ∃ message, observed = some (.error (.jl (.domainError message), world)) := by
  dsimp only
  by_cases hp : 0 ≤ p.val
  · rw [if_pos hp, batch_power_nonnegative_bridge world t e x p hp]
    obtain ⟨result, hrun, hval⟩ := integerPowerExact_proven t e x p hp
    refine ⟨result, ?_, ?_⟩
    · rw [hrun]
      rfl
    · rw [hval]
      exact Int.emod_eq_zero_of_dvd (opusGcdx.wrap_dvd t _)
  · have hp' : p.val < 0 := by omega
    rw [if_neg hp, batch_power_negative_bridge world t e x p hp']
    have h := integerPowerNegative_proven.1 t e x p hp'
    by_cases hunit : (x.val - 1) % (2 ^ t.bits : Int) = 0 ∨
        (x.val + 1) % (2 ^ t.bits : Int) = 0
    · rw [if_pos hunit]
      have hbranch : x.val = 1 ∨ (JuliaLean.base.int.neg x).val = 1 := by
        exact hunit.elim (fun h => Or.inl ((batch_power_unit_one t x).mp h))
          (fun h => Or.inr ((batch_power_unit_neg_one t x).mp h))
      rw [if_pos hbranch] at h
      obtain ⟨result, hrun, hval⟩ := h
      refine ⟨result, ?_, batch_power_negative_inverse t e x p hp' hunit result hval⟩
      rw [hrun]
      rfl
    · rw [if_neg hunit]
      have hbranch : ¬ (x.val = 1 ∨ (JuliaLean.base.int.neg x).val = 1) := by
        intro hb
        apply hunit
        exact hb.elim (fun h => Or.inl ((batch_power_unit_one t x).mpr h))
          (fun h => Or.inr ((batch_power_unit_neg_one t x).mpr h))
      rw [if_neg hbranch] at h
      cases hrun : powerBits x p with
      | ok result => rw [hrun] at h; cases h
      | error err =>
        rw [hrun] at h
        cases err with
        | domainError message => exact ⟨message, rfl⟩
        | _ => cases h

theorem PowerNativeRingSpecification_proven : PowerNativeRingSpecification := by
  intro W world t e x p
  exact batch_power_spec world t e x p

end JuliaLean.Proofs.base.intfuncs.Models2Group16
