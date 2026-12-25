import JuliaLean.Proofs.base.intfuncs.CausalChain
import JuliaLean.Proofs.base.intfuncs
import JuliaLean.Proofs.base.intfuncs.NativePowerCommon

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean JuliaLean.Reasonable JuliaLean.base.intfuncs
open JuliaLean.base.intfuncs.Models2Group16

private theorem batchPC_filter_count {A : Type} (predicate : A → Bool) (values : List A) :
    (values.filter predicate).length = values.countP predicate := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
      simp only [List.filter_cons, List.countP_cons]
      cases hp : predicate value <;> simp [hp, ih]

private theorem batchPC_filter_range (width value : Nat) :
    ((List.range (width + 1)).filter value.testBit).length =
      (if value % 2 = 1 then 1 else 0) +
        ((List.range width).filter (value / 2).testBit).length := by
  rw [batchPC_filter_count, JuliaLean.Proofs.base.intfuncs.countP_range_succ_testBit,
    ← batchPC_filter_count]

private theorem batchPC_ones_positive (value : Nat) (positive : 0 < value) :
    0 < ((List.range (value.log2 + 1)).filter value.testBit).length := by
  rw [batchPC_filter_count]
  have hz := JuliaLean.Proofs.base.intfuncs.countP_range_testBit_eq_zero
    (value.log2 + 1) value Nat.lt_log2_self
  have hne : (List.range (value.log2 + 1)).countP value.testBit ≠ 0 := by
    intro he
    have := hz.mp he
    omega
  omega

private theorem batchPC_log_double (value bit : Nat) (positive : 0 < value) (small : bit ≤ 1) :
    (2 * value + bit).log2 = value.log2 + 1 := by
  apply JuliaLean.Derived.Topic4.Group12.numberPow2_Log2Eq
  · have hl := Nat.log2_self_le (show value ≠ 0 by omega)
    rw [Nat.pow_succ]
    omega
  · have hu := Nat.lt_log2_self (n := value)
    rw [Nat.pow_succ] at hu
    rw [Nat.pow_succ, Nat.pow_succ]
    omega

private theorem batchPC_budget_double (value bit : Nat) (positive : 0 < value) (small : bit ≤ 1) :
    powerCustomCallBudget (2 * value + bit) = powerCustomCallBudget value + bit + 1 := by
  have hp := batchPC_ones_positive value positive
  have hdiv : (2 * value + bit) / 2 = value := by omega
  have hmod : (2 * value + bit) % 2 = bit := by omega
  unfold powerCustomCallBudget
  simp only [batchPC_log_double value bit positive small]
  rw [batchPC_filter_range, hdiv, hmod]
  have hb : bit = 0 ∨ bit = 1 := by omega
  rcases hb with rfl | rfl <;> simp only [Nat.zero_ne_one, ↓reduceIte] <;> omega

private theorem batchPC_budget_shift (zeros quotient : Nat) :
    powerCustomCallBudget (2 ^ zeros * (1 + 2 * quotient)) =
      zeros + (if quotient = 0 then 0 else powerCustomCallBudget quotient + 2) := by
  induction zeros with
  | zero =>
      by_cases hq : quotient = 0
      · subst quotient
        rfl
      · have hb := batchPC_budget_double quotient 1 (by omega) (by omega)
        rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add, if_neg hq, Nat.add_comm 1, hb]
  | succ zeros ih =>
      have hp : 0 < 2 ^ zeros * (1 + 2 * quotient) :=
        Nat.mul_pos (Nat.two_pow_pos _) (by omega)
      have he : 2 ^ (zeros + 1) * (1 + 2 * quotient) =
          2 * (2 ^ zeros * (1 + 2 * quotient)) + 0 := by
        simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [he, batchPC_budget_double _ 0 hp (by omega), ih]
      omega

private def BatchPCRemaining (value : Nat) : Nat :=
  if value = 0 then 0 else powerCustomCallBudget value + 2

private theorem batchPC_remaining_shift (zeros quotient : Nat) :
    BatchPCRemaining (2 ^ zeros * (1 + 2 * quotient)) =
      zeros + 2 + BatchPCRemaining quotient := by
  have hp : 0 < 2 ^ zeros * (1 + 2 * quotient) :=
    Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  simp only [BatchPCRemaining, if_neg (by omega : 2 ^ zeros * (1 + 2 * quotient) ≠ 0),
    batchPC_budget_shift]
  omega

private theorem batchPCCausal_index {A : Type} (condition : List A → A → Prop) :
    ∀ (trace prior : List A) (index : Nat) (event : A),
      BatchCausalChain condition prior trace → getElem? trace index = some event →
        condition (prior ++ trace.take index) event := by
  intro trace
  induction trace with
  | nil =>
      intro prior index event hc he
      simp at he
  | cons first rest ih =>
      intro prior index event hc he
      cases index with
      | zero =>
          change some first = some event at he
          cases he
          simpa using hc.1
      | succ index =>
          change rest[index]? = some event at he
          have ht := ih (prior ++ [first]) index event hc.2 he
          simpa [List.take, List.append_assoc] using ht

private def BatchPCWorlds {W : Type} {t : IntTy} (initial final : W)
    (trace : List (PowerCustomEvent W t)) : Prop :=
  trace.map (fun event => event.observation.before) ++ [final] =
    initial :: trace.map (fun event => event.observation.after)

private theorem batchPCWorlds_append {W : Type} {t : IntTy}
    (initial current next : W) (trace : List (PowerCustomEvent W t))
    (left right : JInt t) (outcome : Except JuliaLean.base.io.Error (JInt t))
    (hw : BatchPCWorlds initial current trace) :
    BatchPCWorlds initial next (trace ++ [⟨left, right, ⟨current, outcome, next⟩⟩]) := by
  simpa [BatchPCWorlds, List.append_assoc] using congrArg (fun xs => xs ++ [next]) hw

private theorem batchPCWorlds_adj {W : Type} {t : IntTy} :
    ∀ (trace : List (PowerCustomEvent W t)) (initial final : W),
      BatchPCWorlds initial final trace →
      ∀ left right, (left, right) ∈ trace.zip (trace.drop 1) →
        left.observation.after = right.observation.before := by
  intro trace
  induction trace with
  | nil => intro initial final hw left right hm; simp at hm
  | cons first rest ih =>
      intro initial final hw left right hm
      cases rest with
      | nil => simp at hm
      | cons second rest =>
          change (left, right) ∈ (first, second) :: (second :: rest).zip rest at hm
          rcases List.mem_cons.mp hm with he | ht
          · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
            exact ((List.cons.inj (List.cons.inj hw).2).1).symm
          · exact ih first.observation.after final (List.cons.inj hw).2 left right ht

private theorem batchPCWorlds_last {W : Type} {t : IntTy} :
    ∀ (first : PowerCustomEvent W t) (rest : List (PowerCustomEvent W t))
      (initial final : W), BatchPCWorlds initial final (first :: rest) →
      (first :: rest).getLast?.map (fun event => event.observation.after) = some final
  | first, [], initial, final, hw => by
      have hv : final = first.observation.after := (List.cons.inj (List.cons.inj hw).2).1
      change some first.observation.after = some final
      exact congrArg some hv.symm
  | first, second :: rest, initial, final, hw => by
      exact batchPCWorlds_last second rest first.observation.after final (List.cons.inj hw).2

private def BatchPCSupport {W : Type} {t : IntTy} (input : JInt t)
    (trace : List (PowerCustomEvent W t)) (value : JInt t) : Prop :=
  value ∈ input :: powerCustomOutputs trace

private def BatchPCCausal {W : Type} {t : IntTy} (input : JInt t)
    (before : List (PowerCustomEvent W t)) (event : PowerCustomEvent W t) : Prop :=
  BatchPCSupport input before event.left ∧ BatchPCSupport input before event.right

private def BatchPCStable {W : Type} {t : IntTy} (input : JInt t)
    (initial final : W) (trace : List (PowerCustomEvent W t)) : Prop :=
  BatchCausalChain (BatchPCCausal input) [] trace ∧
    BatchPCWorlds initial final trace ∧ powerCustomErrors trace = []

private theorem batchPCCausal_public {W : Type} {t : IntTy} (input : JInt t)
    (initial final : W) (trace : List (PowerCustomEvent W t))
    (hc : BatchCausalChain (BatchPCCausal input) [] trace)
    (hw : BatchPCWorlds initial final trace) : PowerCustomCausality input initial final trace := by
  refine ⟨?_, ?_, batchPCWorlds_adj trace initial final hw, ?_⟩
  · intro index event he
    simpa only [List.nil_append, BatchPCCausal, BatchPCSupport] using
      batchPCCausal_index (BatchPCCausal input) trace [] index event hc he
  · cases trace with
    | nil => exact (List.cons.inj hw).1
    | cons first rest => exact (List.cons.inj hw).1
  · intro last he
    cases trace with
    | nil => simp at he
    | cons first rest =>
        have hlast := batchPCWorlds_last first rest initial final hw
        rw [he] at hlast
        exact Option.some.inj hlast

private theorem batchPCOutputs_append {W : Type} {t : IntTy}
    (left right : List (PowerCustomEvent W t)) :
    powerCustomOutputs (left ++ right) = powerCustomOutputs left ++ powerCustomOutputs right := by
  exact List.filterMap_append

private theorem batchPCErrors_append {W : Type} {t : IntTy}
    (left right : List (PowerCustomEvent W t)) :
    powerCustomErrors (left ++ right) = powerCustomErrors left ++ powerCustomErrors right := by
  exact List.filterMap_append

private theorem batchPCSupport_append {W : Type} {t : IntTy} (input value : JInt t)
    (left right : List (PowerCustomEvent W t)) (h : BatchPCSupport input left value) :
    BatchPCSupport input (left ++ right) value := by
  rcases List.mem_cons.mp h with he | hm
  · exact List.mem_cons.mpr (Or.inl he)
  · apply List.mem_cons.mpr
    right
    rw [batchPCOutputs_append]
    exact List.mem_append.mpr (Or.inl hm)

private def BatchPCOrigin {W : Type} {t : IntTy} (input : JInt t)
    (value : JInt t) (trace : List (PowerCustomEvent W t)) : Prop :=
  BatchPCSupport input trace value ∧
    (trace ≠ [] → ∃ last, trace.getLast? = some last ∧ last.observation.outcome = .ok value)

private def BatchPCResult {W : Type} {t : IntTy} {A : Type}
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t))
    (input : JInt t) (initial : W) (before : List (PowerCustomEvent W t)) (count : Nat)
    (post : A → List (PowerCustomEvent W t) → Prop) :
    Option (Except (JuliaLean.base.io.Error × (W × List (PowerCustomEvent W t)))
      (A × (W × List (PowerCustomEvent W t)))) → Prop
  | none => ∃ left right current, custom left right current = none
  | some (.error (error, (final, trace))) =>
      PowerCustomCausality input initial final trace ∧ trace.length ≤ before.length + count ∧
      powerCustomErrors trace = [error] ∧
      ∃ last, trace.getLast? = some last ∧ last.observation.outcome = .error error
  | some (.ok (value, (final, trace))) =>
      BatchPCStable input initial final trace ∧ trace.length = before.length + count ∧ post value trace

private theorem batchPCResult_bind {W A B : Type} {t : IntTy}
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t))
    (input : JInt t) (initial current : W) (trace : List (PowerCustomEvent W t))
    (firstCount nextCount : Nat)
    (action : JuliaLean.base.io.M (W × List (PowerCustomEvent W t)) A)
    (next : A → JuliaLean.base.io.M (W × List (PowerCustomEvent W t)) B)
    (middle : A → List (PowerCustomEvent W t) → Prop)
    (post : B → List (PowerCustomEvent W t) → Prop)
    (hfirst : BatchPCResult custom input initial trace firstCount middle (action (current, trace)))
    (hnext : ∀ value world events, BatchPCStable input initial world events →
      events.length = trace.length + firstCount → middle value events →
      BatchPCResult custom input initial events nextCount post (next value (world, events))) :
    BatchPCResult custom input initial trace (firstCount + nextCount) post
      ((action >>= next) (current, trace)) := by
  rw [io_bind]
  cases ha : action (current, trace) with
  | none => simpa only [BatchPCResult, ha] using hfirst
  | some result =>
      simp only [ha, BatchPCResult] at hfirst
      cases result with
      | error pair =>
          rcases pair with ⟨error, final, events⟩
          have hbound := hfirst.2.1
          exact ⟨hfirst.1, by omega, hfirst.2.2⟩
      | ok pair =>
          rcases pair with ⟨value, world, events⟩
          have hfirstLength := hfirst.2.1
          have hn := hnext value world events hfirst.1 hfirst.2.1 hfirst.2.2
          cases hb : next value (world, events) with
          | none => simpa only [BatchPCResult, hb] using hn
          | some result =>
              simp only [hb, BatchPCResult] at hn
              cases result with
              | error pair =>
                  rcases pair with ⟨error, final, out⟩
                  have hbound := hn.2.1
                  simp only [hb, BatchPCResult]
                  exact ⟨hn.1, by omega, hn.2.2⟩
              | ok pair =>
                  rcases pair with ⟨result, final, out⟩
                  have hlength := hn.2.1
                  simp only [hb, BatchPCResult]
                  exact ⟨hn.1, by omega, hn.2.2⟩

private theorem batchPCResult_pure {W A : Type} {t : IntTy}
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t))
    (input : JInt t) (initial current : W) (trace : List (PowerCustomEvent W t))
    (post : A → List (PowerCustomEvent W t) → Prop) (value : A)
    (hs : BatchPCStable input initial current trace) (hp : post value trace) :
    BatchPCResult custom input initial trace 0 post
      ((pure value : JuliaLean.base.io.M _ A) (current, trace)) :=
  ⟨hs, by omega, hp⟩

private def BatchPCUpdate {W : Type} {t : IntTy} (input : JInt t)
    (before : List (PowerCustomEvent W t)) (value : JInt t)
    (after : List (PowerCustomEvent W t)) : Prop :=
  BatchPCOrigin input value after ∧
    ∀ old, BatchPCSupport input before old → BatchPCSupport input after old

private def batchPCCall {W : Type} {t : IntTy}
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t))
    (left right : JInt t) : JuliaLean.base.io.M (W × List (PowerCustomEvent W t)) (JInt t) :=
  observeArrayCall (PowerCustomEvent.mk left right) (custom left right)

private theorem batchPCResult_call {W : Type} {t : IntTy}
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t))
    (input : JInt t) (initial current : W) (trace : List (PowerCustomEvent W t))
    (left right : JInt t) (hs : BatchPCStable input initial current trace)
    (hl : BatchPCSupport input trace left) (hr : BatchPCSupport input trace right) :
    BatchPCResult custom input initial trace 1 (BatchPCUpdate input trace)
      (batchPCCall custom left right (current, trace)) := by
  unfold batchPCCall
  rw [arrayCall_run]
  cases hc : custom left right current with
  | none => exact ⟨left, right, current, hc⟩
  | some result =>
      cases result with
      | error pair =>
          rcases pair with ⟨error, final⟩
          let event : PowerCustomEvent W t := ⟨left, right, ⟨current, .error error, final⟩⟩
          have hchain : BatchCausalChain (BatchPCCausal input) [] (trace ++ [event]) := by
            apply batchCausal_append_one (BatchPCCausal input) [] trace event hs.1
            exact ⟨hl, hr⟩
          refine ⟨batchPCCausal_public input initial final _ hchain
            (batchPCWorlds_append initial current final trace left right (.error error) hs.2.1),
            by simp, ?_, event, by simp [event], rfl⟩
          rw [batchPCErrors_append, hs.2.2]
          rfl
      | ok pair =>
          rcases pair with ⟨value, final⟩
          let event : PowerCustomEvent W t := ⟨left, right, ⟨current, .ok value, final⟩⟩
          have hchain : BatchCausalChain (BatchPCCausal input) [] (trace ++ [event]) := by
            apply batchCausal_append_one (BatchPCCausal input) [] trace event hs.1
            exact ⟨hl, hr⟩
          refine ⟨⟨hchain, batchPCWorlds_append initial current final trace left right (.ok value) hs.2.1,
            ?_⟩, by simp, ⟨?_, ?_⟩, ?_⟩
          · rw [batchPCErrors_append, hs.2.2]
            rfl
          · apply List.mem_cons.mpr
            right
            rw [batchPCOutputs_append]
            apply List.mem_append.mpr
            exact Or.inr (by simp [powerCustomOutputs, event, Except.toOption])
          · intro hn
            exact ⟨event, by simp [event], rfl⟩
          · intro old ho
            exact batchPCSupport_append input old trace [event] ho

private theorem batchPCResult_weaken {W A : Type} {t : IntTy}
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t))
    (input : JInt t) (initial : W) (before : List (PowerCustomEvent W t)) (count : Nat)
    (post next : A → List (PowerCustomEvent W t) → Prop)
    (result : Option (Except (JuliaLean.base.io.Error × (W × List (PowerCustomEvent W t)))
      (A × (W × List (PowerCustomEvent W t)))))
    (h : BatchPCResult custom input initial before count post result)
    (hp : ∀ value trace, post value trace → next value trace) :
    BatchPCResult custom input initial before count next result := by
  cases result with
  | none => exact h
  | some result =>
      cases result with
      | error pair => exact h
      | ok pair =>
          rcases pair with ⟨value, final, trace⟩
          exact ⟨h.1, h.2.1, hp value trace h.2.2⟩

private def batchPCSquares {W : Type} {t : IntTy}
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t)) :
    Nat → JInt t → JuliaLean.base.io.M (W × List (PowerCustomEvent W t)) (JInt t)
  | 0, value => pure value
  | count + 1, value => do
      let next ← batchPCCall custom value value
      batchPCSquares custom count next

private def BatchPCSquaresPost {W : Type} {t : IntTy} (input : JInt t)
    (before : List (PowerCustomEvent W t)) (count : Nat) (original value : JInt t)
    (after : List (PowerCustomEvent W t)) : Prop :=
  BatchPCSupport input after value ∧
    (∀ old, BatchPCSupport input before old → BatchPCSupport input after old) ∧
    (count = 0 → value = original ∧ after = before) ∧
    (0 < count → ∃ last, after.getLast? = some last ∧ last.observation.outcome = .ok value)

private theorem batchPC_squares {W : Type} {t : IntTy}
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t))
    (input : JInt t) (initial : W) :
    ∀ (count : Nat) (value : JInt t) (current : W) (trace : List (PowerCustomEvent W t)),
      BatchPCStable input initial current trace → BatchPCSupport input trace value →
      BatchPCResult custom input initial trace count (BatchPCSquaresPost input trace count value)
        (batchPCSquares custom count value (current, trace)) := by
  intro count
  induction count with
  | zero =>
      intro value current trace hs hv
      exact batchPCResult_pure custom input initial current trace _ value hs
        ⟨hv, fun _ h => h, fun _ => ⟨rfl, rfl⟩, by intro impossible; omega⟩
  | succ count ih =>
      intro value current trace hs hv
      have hstep : BatchPCResult custom input initial trace (1 + count)
          (BatchPCSquaresPost input trace (count + 1) value)
          ((batchPCCall custom value value >>= batchPCSquares custom count) (current, trace)) := by
        refine batchPCResult_bind custom input initial current trace 1 count _ _ _ _
          (batchPCResult_call custom input initial current trace value value hs hv hv) ?_
        intro next world events hstable hlength hnext
        refine batchPCResult_weaken _ _ _ _ _ _ _ _
          (ih next world events hstable hnext.1.1) ?_
        intro result out hout
        refine ⟨hout.1, ?_, by intro impossible; omega, ?_⟩
        · intro old ho
          exact hout.2.1 old (hnext.2 old ho)
        · intro positive
          by_cases hc : count = 0
          · obtain ⟨hr, he⟩ := hout.2.2.1 hc
            subst result
            subst out
            exact hnext.1.2 (by intro h; simp [h] at hlength)
          · exact hout.2.2.2 (by omega)
      simpa only [batchPCSquares, Nat.add_comm] using hstep

private def batchPCGtStep {W : Type} {t : IntTy}
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t))
    (state : JInt t × JInt64) :
    JuliaLean.base.io.M (W × List (PowerCustomEvent W t))
      (Sum (JInt t × JInt64) (JInt t × JInt64)) := do
  let count := JuliaLean.base.int.sub state.2 (JuliaLean.base.int.lit .i64 1)
  if 0 < count.val then
    let value ← batchPCCall custom state.1 state.1
    pure (.inr (value, count))
  else pure (.inl (state.1, count))

private def batchPCGeStep {W : Type} {t : IntTy}
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t))
    (state : JInt t × JInt64) :
    JuliaLean.base.io.M (W × List (PowerCustomEvent W t))
      (Sum (JInt t × JInt64) (JInt t × JInt64)) := do
  let count := JuliaLean.base.int.sub state.2 (JuliaLean.base.int.lit .i64 1)
  if 0 ≤ count.val then
    let value ← batchPCCall custom state.1 state.1
    pure (.inr (value, count))
  else pure (.inl (state.1, count))

private theorem batchPC_counter_succ (n : Nat) (hn : n + 1 ≤ 128) :
    JuliaLean.base.int.sub (JuliaLean.base.int.lit .i64 ((n + 1 : Nat) : Int))
        (JuliaLean.base.int.lit .i64 1) = JuliaLean.base.int.lit .i64 (n : Int) := by
  rw [batch_power_sub_one _ (by omega), Int.natCast_add, Int.natCast_one, Int.add_sub_cancel]

private theorem batchPC_while_call {W S A B : Type} (step : S → JuliaLean.base.io.M W (Sum A S))
    (s : S) (w : W) (call : JuliaLean.base.io.M W B) (next : B → S)
    (h : step s w = ((do let value ← call; pure (Sum.inr (next value) : Sum A S)) w)) :
    JuliaLean.base.io.whileLoop step s w = ((call >>= fun value =>
      JuliaLean.base.io.whileLoop step (next value)) w) := by
  conv => lhs; rw [JuliaLean.base.io.whileLoop.eq_def, h]
  simp only [io_bind, io_pure]
  cases call w with
  | none => rfl
  | some r => cases r <;> rfl

private theorem batchPC_gt_loop {W : Type} {t : IntTy}
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t)) :
    ∀ (count : Nat) (value : JInt t) (world : W × List (PowerCustomEvent W t)), count ≤ 128 →
      JuliaLean.base.io.whileLoop (batchPCGtStep custom)
        (value, JuliaLean.base.int.lit .i64 (count : Int)) world =
      ((do let result ← batchPCSquares custom (count - 1) value
           pure (result, JuliaLean.base.int.lit .i64 (if count = 0 then -1 else 0))) world) := by
  intro count
  induction count with
  | zero =>
      intro value world hn
      rw [JuliaLean.base.io.whileLoop.eq_def]
      simp only [batchPCGtStep, Int.natCast_zero, batch_power_sub_one 0 (by decide), Int.zero_sub,
        batch_power_lit (-1) (by decide), show ¬ (0 : Int) < -1 by decide,
        if_neg, batchPCSquares, Nat.zero_sub, ↓reduceIte, io_bind, io_pure]
  | succ count ih =>
      intro value world hn
      have hcast : (-2 : Int) ≤ count ∧ (count : Int) ≤ 130 :=
        ⟨Int.le_trans (by decide) (Int.natCast_nonneg _),
          Int.ofNat_le.mpr (show count ≤ (130 : Nat) by omega)⟩
      cases count with
      | zero =>
          rw [JuliaLean.base.io.whileLoop.eq_def]
          simp only [batchPCGtStep, batchPC_counter_succ 0 hn, Int.natCast_zero,
            batch_power_lit 0 (by decide), Int.lt_irrefl, ite_false, Nat.succ_sub_one,
            Nat.succ_ne_zero, ↓reduceIte, batchPCSquares, io_bind, io_pure]
      | succ count =>
          have hstep : batchPCGtStep custom
              (value, JuliaLean.base.int.lit .i64 ((count.succ.succ : Nat) : Int)) world =
              ((do let result ← batchPCCall custom value value
                   pure (Sum.inr (result, JuliaLean.base.int.lit .i64 (count.succ : Int)) :
                     Sum (JInt t × JInt64) (JInt t × JInt64))) world) := by
            simp only [batchPCGtStep, batchPC_counter_succ count.succ hn,
              batch_power_lit (count.succ : Int) hcast,
              if_pos (show (0 : Int) < (count.succ : Int) by omega)]
          rw [batchPC_while_call _ _ _ _ _ hstep]
          simp only [Nat.succ_sub_one, Nat.succ_ne_zero, ite_false, batchPCSquares, io_bind]
          cases batchPCCall custom value value world with
          | none => rfl
          | some out =>
              cases out with
              | error pair => rfl
              | ok pair =>
                  rcases pair with ⟨result, next⟩
                  simpa only [Nat.succ_sub_one, Nat.succ_ne_zero, ite_false, io_bind] using
                    ih result next (by omega)

private theorem batchPC_ge_loop {W : Type} {t : IntTy}
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t)) :
    ∀ (count : Nat) (value : JInt t) (world : W × List (PowerCustomEvent W t)), count ≤ 128 →
      JuliaLean.base.io.whileLoop (batchPCGeStep custom)
        (value, JuliaLean.base.int.lit .i64 (count : Int)) world =
      ((do let result ← batchPCSquares custom count value
           pure (result, JuliaLean.base.int.lit .i64 (-1))) world) := by
  intro count
  induction count with
  | zero =>
      intro value world hn
      rw [JuliaLean.base.io.whileLoop.eq_def]
      simp only [batchPCGeStep, Int.natCast_zero, batch_power_sub_one 0 (by decide), Int.zero_sub,
        batch_power_lit (-1) (by decide), show ¬ (0 : Int) ≤ -1 by decide,
        if_neg, ite_false, batchPCSquares, io_bind, io_pure]
  | succ count ih =>
      intro value world hn
      have hcast : (-2 : Int) ≤ count ∧ (count : Int) ≤ 130 :=
        ⟨Int.le_trans (by decide) (Int.natCast_nonneg _),
          Int.ofNat_le.mpr (show count ≤ (130 : Nat) by omega)⟩
      have hstep : batchPCGeStep custom
          (value, JuliaLean.base.int.lit .i64 ((count.succ : Nat) : Int)) world =
          ((do let result ← batchPCCall custom value value
               pure (Sum.inr (result, JuliaLean.base.int.lit .i64 (count : Int)) :
                 Sum (JInt t × JInt64) (JInt t × JInt64))) world) := by
        simp only [batchPCGeStep, batchPC_counter_succ count hn,
          batch_power_lit (count : Int) hcast, if_pos (Int.natCast_nonneg count)]
      rw [batchPC_while_call _ _ _ _ _ hstep]
      simp only [batchPCSquares, io_bind]
      cases ha : batchPCCall custom value value world with
      | none => rfl
      | some out =>
          cases out with
          | error pair => rfl
          | ok pair =>
              rcases pair with ⟨result, next⟩
              simpa only [io_bind] using ih result next (by omega)

private def batchPCOuterStep {W : Type} {t e : IntTy}
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t))
    (state : JInt t × JInt t × JInt e) :
    JuliaLean.base.io.M (W × List (PowerCustomEvent W t))
      (Sum (JInt t) (JInt t × JInt t × JInt e)) := do
  let (x, y, p) := state
  if 0 < p.val then
    let count := JuliaLean.base.int.add (JuliaLean.base.int.trailing_zeros p)
      (JuliaLean.base.int.lit .i64 1)
    let p := JuliaLean.base.int.shr_Int p count
    let (x, _) ← JuliaLean.base.io.whileLoop (batchPCGeStep custom) (x, count)
    let y ← batchPCCall custom y x
    pure (.inr (x, y, p))
  else pure (.inl y)

private theorem batchPC_outer_unroll {W : Type} {t e : IntTy}
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t))
    (x y : JInt t) (p : JInt e) (world : W × List (PowerCustomEvent W t))
    (hp : 0 < p.val) :
    let zeros := (JuliaLean.base.intfuncs.bitsOps e).trailingZeros p
    let quotient := (JuliaLean.base.intfuncs.bitsOps e).shiftRight p (zeros + 1)
    JuliaLean.base.io.whileLoop (batchPCOuterStep custom) (x, y, p) world =
      ((do let square ← batchPCSquares custom (zeros + 1) x
           let product ← batchPCCall custom y square
           JuliaLean.base.io.whileLoop (batchPCOuterStep custom) (square, product, quotient)) world) := by
  dsimp only
  let zeros := (JuliaLean.base.intfuncs.bitsOps e).trailingZeros p
  let quotient := (JuliaLean.base.intfuncs.bitsOps e).shiftRight p (zeros + 1)
  have hz : zeros < 128 := batch_power_count_lt p hp
  have hc : JuliaLean.base.int.add (JuliaLean.base.int.trailing_zeros p)
      (JuliaLean.base.int.lit .i64 1) =
      JuliaLean.base.int.lit .i64 ((zeros + 1 : Nat) : Int) := by
    rw [(batch_power_trailing p).1, batch_power_add_one _ (by omega), Int.natCast_add, Int.natCast_one]
  have hq : JuliaLean.base.int.shr_Int p
      (JuliaLean.base.int.lit .i64 ((zeros + 1 : Nat) : Int)) = quotient :=
    (JuliaLean.Proofs.base.intfuncs.bitsOps_shiftRight_eq e p (zeros + 1)).symm
  conv => lhs; rw [JuliaLean.base.io.whileLoop.eq_def]
  simp only [batchPCOuterStep, if_pos hp, hc, hq, io_bind, io_pure]
  rw [batchPC_ge_loop custom (zeros + 1) x world (by omega)]
  simp only [io_bind, io_pure]
  cases hs : batchPCSquares custom (zeros + 1) x world with
  | none => rfl
  | some out =>
      cases out with
      | error pair => rfl
      | ok pair =>
          rcases pair with ⟨square, next⟩
          simp only [io_bind, io_pure]
          cases hm : batchPCCall custom y square next with
          | none => rfl
          | some out => cases out <;> rfl

private theorem batchPC_shift {e : IntTy} (p : JInt e) (hp : 0 < p.val) :
    let z := (bitsOps e).trailingZeros p
    let q := (bitsOps e).shiftRight p (z + 1)
    0 ≤ q.val ∧ p.val.toNat = 2 ^ z * (1 + 2 * q.val.toNat) := by
  have h := JuliaLean.Proofs.base.intfuncs.bitsOps_trailing_shift e p
    (show 0 < (bitsOps e).value p from hp)
  dsimp only at h ⊢
  rw [bitsOps_value_eq, bitsOps_value_eq] at h
  exact h

private theorem batchPC_shift_rank (z p q : Nat)
    (h : p = 2 ^ z * (1 + 2 * q)) : q < p := by
  rw [h]
  exact Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

set_option maxRecDepth 32768 in
private theorem batchPC_outer {W : Type} {t e : IntTy}
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t))
    (input : JInt t) (initial : W) :
    ∀ (fuel : Nat) (x y : JInt t) (p : JInt e) (current : W)
      (trace : List (PowerCustomEvent W t)),
      0 ≤ p.val → p.val.toNat ≤ fuel →
      BatchPCStable input initial current trace → BatchPCSupport input trace x →
      BatchPCOrigin input y trace →
      BatchPCResult custom input initial trace (BatchPCRemaining p.val.toNat) (BatchPCOrigin input)
        (JuliaLean.base.io.whileLoop (batchPCOuterStep custom) (x, y, p) (current, trace)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro x y p current trace hp hf hs hx hy
      have hp0 : p.val = 0 := by omega
      rw [JuliaLean.base.io.whileLoop.eq_def]
      simp only [batchPCOuterStep, hp0, Int.toNat_zero, BatchPCRemaining, ite_true,
        show ¬ (0 : Int) < 0 from by omega, ite_false, io_pure]
      exact ⟨hs, by omega, hy⟩
  | succ fuel ih =>
      intro x y p current trace hp hf hs hx hy
      by_cases positive : 0 < p.val
      · let zeros := (JuliaLean.base.intfuncs.bitsOps e).trailingZeros p
        let quotient := (JuliaLean.base.intfuncs.bitsOps e).shiftRight p (zeros + 1)
        have hq := batchPC_shift p positive
        have hq0 : 0 ≤ quotient.val := hq.1
        have hdecomp : p.val.toNat = 2 ^ zeros * (1 + 2 * quotient.val.toNat) := hq.2
        have hqlt : quotient.val.toNat < p.val.toNat := batchPC_shift_rank _ _ _ hdecomp
        have hf' : quotient.val.toNat ≤ fuel := Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le hqlt hf)
        have hbudget : BatchPCRemaining p.val.toNat =
            (zeros + 1) + (1 + BatchPCRemaining quotient.val.toNat) := by
          rw [hdecomp, batchPC_remaining_shift]
          omega
        rw [batchPC_outer_unroll custom x y p (current, trace) positive, hbudget]
        refine batchPCResult_bind custom input initial current trace
          (zeros + 1) (1 + BatchPCRemaining quotient.val.toNat) _ _ _ _
          (batchPC_squares custom input initial (zeros + 1) x current trace hs hx) ?_
        intro square w1 tr1 hs1 hl1 hsq
        refine batchPCResult_bind custom input initial w1 tr1 1
          (BatchPCRemaining quotient.val.toNat) _ _ _ _
          (batchPCResult_call custom input initial w1 tr1 y square hs1
            (hsq.2.1 y hy.1) hsq.1) ?_
        intro product w2 tr2 hs2 hl2 hm
        exact ih square product quotient w2 tr2 hq0 hf' hs2
          (hm.2 square hsq.1) hm.1
      · have hp0 : p.val = 0 := by omega
        rw [JuliaLean.base.io.whileLoop.eq_def]
        simp only [batchPCOuterStep, if_neg positive, hp0, Int.toNat_zero,
          BatchPCRemaining, ite_true, io_pure]
        exact ⟨hs, by omega, hy⟩

private theorem batchPC_gt_step_eq {W : Type} (t e : IntTy)
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t)) :
    (fun (state : JInt t × JInt64) => do
      let count ← (powerBitsOps (World := W × List (PowerCustomEvent W t)) t e).subCounter state.2
        (JuliaLean.base.int.lit .i64 1)
      if ← (powerBitsOps (World := W × List (PowerCustomEvent W t)) t e).counterGreater count
          (JuliaLean.base.int.lit .i64 0) then
        let value ← powerMultiply (powerBitsOps t e) (.custom (batchPCCall custom)) state.1 state.1
        pure (.inr (value, count))
      else pure (.inl (state.1, count))) = batchPCGtStep custom := by
  funext state world
  simp [powerBitsOps, powerMultiply, batchPCGtStep,
    JuliaLean.base.operators.greaterThan, JuliaLean.Proofs.base.int.lt_eq,
    show (JuliaLean.base.int.lit .i64 0).val = 0 from rfl]

private theorem batchPC_ge_step_eq {W : Type} (t e : IntTy)
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t)) :
    (fun (state : JInt t × JInt64) => do
      let count ← (powerBitsOps (World := W × List (PowerCustomEvent W t)) t e).subCounter state.2
        (JuliaLean.base.int.lit .i64 1)
      if ← (powerBitsOps (World := W × List (PowerCustomEvent W t)) t e).counterGreaterEqual count
          (JuliaLean.base.int.lit .i64 0) then
        let value ← powerMultiply (powerBitsOps t e) (.custom (batchPCCall custom)) state.1 state.1
        pure (.inr (value, count))
      else pure (.inl (state.1, count))) = batchPCGeStep custom := by
  funext state world
  simp [powerBitsOps, powerMultiply, batchPCGeStep,
    JuliaLean.base.operators.greaterEqual, JuliaLean.Proofs.base.int.le_eq,
    show (JuliaLean.base.int.lit .i64 0).val = 0 from rfl]

private theorem batchPC_outer_step_eq {W : Type} (t e : IntTy)
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t)) :
    (fun (state : JInt t × JInt t × JInt e) => do
      let (x, y, p) := state
      if ← (powerBitsOps (World := W × List (PowerCustomEvent W t)) t e).exponentGreater p
          (JuliaLean.base.int.lit .i64 0) then
        let count ← (powerBitsOps (World := W × List (PowerCustomEvent W t)) t e).trailingZeros p
        let count ← (powerBitsOps (World := W × List (PowerCustomEvent W t)) t e).addCounter count
          (JuliaLean.base.int.lit .i64 1)
        let p ← (powerBitsOps (World := W × List (PowerCustomEvent W t)) t e).shiftRight p count
        let (x, _) ← JuliaLean.base.io.whileLoop (batchPCGeStep custom) (x, count)
        let y ← powerMultiply (powerBitsOps t e) (.custom (batchPCCall custom)) y x
        pure (.inr (x, y, p))
      else pure (.inl y)) = batchPCOuterStep (e := e) custom := by
  funext state world
  rcases state with ⟨x, y, p⟩
  simp only [powerBitsOps, powerMultiply, batchPCOuterStep,
    JuliaLean.base.operators.greaterThan, JuliaLean.Proofs.base.int.lt_eq,
    show (JuliaLean.base.int.lit .i64 0).val = 0 from rfl,
    io_bind, io_pure, decide_eq_true_eq]
  split <;> rfl

set_option maxRecDepth 32768 in
private theorem batchPC_positive_bridge {W : Type} (t e : IntTy)
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t))
    (x : JInt t) (p : JInt e) (world : W × List (PowerCustomEvent W t))
    (positive : 0 < p.val) (notOne : p.val ≠ 1) (notTwo : p.val ≠ 2) :
    let zeros := (JuliaLean.base.intfuncs.bitsOps e).trailingZeros p
    let quotient := (JuliaLean.base.intfuncs.bitsOps e).shiftRight p (zeros + 1)
    JuliaLean.base.intfuncs.Models2Group16.powerBySquaring (powerBitsOps t e)
      x p (.custom (batchPCCall custom)) world =
      ((do let value ← batchPCSquares custom zeros x
           JuliaLean.base.io.whileLoop (batchPCOuterStep custom) (value, value, quotient)) world) := by
  dsimp only
  let zeros := (JuliaLean.base.intfuncs.bitsOps e).trailingZeros p
  let quotient := (JuliaLean.base.intfuncs.bitsOps e).shiftRight p (zeros + 1)
  have hz : zeros < 128 := batch_power_count_lt p positive
  have hc : JuliaLean.base.int.add (JuliaLean.base.int.trailing_zeros p)
      (JuliaLean.base.int.lit .i64 1) = JuliaLean.base.int.lit .i64 ((zeros + 1 : Nat) : Int) := by
    rw [(batch_power_trailing p).1, batch_power_add_one _ (by omega), Int.natCast_add, Int.natCast_one]
  have hq : JuliaLean.base.int.shr_Int p
      (JuliaLean.base.int.lit .i64 ((zeros + 1 : Nat) : Int)) = quotient :=
    (JuliaLean.Proofs.base.intfuncs.bitsOps_shiftRight_eq e p (zeros + 1)).symm
  have hfirst := batchPC_gt_loop custom (zeros + 1) x world (by omega)
  simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte] at hfirst
  unfold JuliaLean.base.intfuncs.Models2Group16.powerBySquaring
  rw [batchPC_gt_step_eq, batchPC_ge_step_eq, batchPC_outer_step_eq]
  simp only [powerBitsOps, JuliaLean.base.promotion.promoteTypeSame,
    JuliaLean.base.number.convertSame, JuliaLean.base.number.copy,
    JuliaLean.Proofs.base.int.eq_eq, JuliaLean.Proofs.base.int.lt_eq,
    show (JuliaLean.base.int.lit .i64 0).val = 0 from rfl,
    show (JuliaLean.base.int.lit .i64 1).val = 1 from rfl,
    show (JuliaLean.base.int.lit .i64 2).val = 2 from rfl,
    notOne, notTwo, Int.ne_of_gt positive, Int.not_lt_of_ge (Int.le_of_lt positive),
    decide_false, Bool.false_eq_true, ↓reduceIte, io_bind, io_pure, hc]
  rw [hq, hfirst]
  simp only [io_bind, io_pure]
  cases batchPCSquares custom zeros x world with
  | none => rfl
  | some out => cases out <;> rfl

private theorem batchPC_negative_bridge {W : Type} (t e : IntTy)
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t))
    (x : JInt t) (p : JInt e) (world : W × List (PowerCustomEvent W t)) (hp : p.val < 0) :
    JuliaLean.base.intfuncs.Models2Group16.powerBySquaring (powerBitsOps t e)
      x p (.custom (batchPCCall custom)) world =
    JuliaLean.base.io.liftJl (JuliaLean.base.intfuncs.powerBits x p) world := by
  calc
    _ = JuliaLean.base.intfuncs.Models2Group16.powerBySquaring
        (powerBitsOps t e) x p .baseStar world := by
      unfold JuliaLean.base.intfuncs.Models2Group16.powerBySquaring
      simp only [batch_power_one, batch_power_isone, batch_power_throw]
      by_cases hx : x.val = 1 <;> by_cases hn : (JuliaLean.base.int.neg x).val = 1 <;>
        simp [powerBitsOps, JuliaLean.base.promotion.promoteTypeSame,
          JuliaLean.base.number.convertSame, JuliaLean.base.number.copy,
          JuliaLean.Proofs.base.int.eq_eq, JuliaLean.Proofs.base.int.lt_eq,
          show (JuliaLean.base.int.lit .i64 0).val = 0 from rfl,
          show (JuliaLean.base.int.lit .i64 1).val = 1 from rfl,
          show (JuliaLean.base.int.lit .i64 2).val = 2 from rfl,
          show p.val ≠ 0 by omega, show p.val ≠ 1 by omega,
          show p.val ≠ 2 by omega, hp, hx, hn]
    _ = _ := batch_power_negative_bridge world t e x p hp

private def BatchPCFinal {W : Type} {t : IntTy}
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t))
    (input : JInt t) (exponent : Int) (initial : W) :
    Option (Except (JuliaLean.base.io.Error × (W × List (PowerCustomEvent W t)))
      (JInt t × (W × List (PowerCustomEvent W t)))) → Prop
  | none => ∃ left right current, custom left right current = none
  | some (.ok (result, (final, trace))) =>
      PowerCustomCausality input initial final trace ∧
      trace.length = powerCustomCallBudget exponent.toNat ∧ powerCustomErrors trace = [] ∧
      (trace ≠ [] → ∃ last, trace.getLast? = some last ∧ last.observation.outcome = .ok result) ∧
      (trace = [] → result = input ∨ result.val = 1)
  | some (.error (error, (final, trace))) =>
      PowerCustomCausality input initial final trace ∧ trace.length ≤ powerCustomCallBudget exponent.toNat ∧
      ((trace = [] ∧ exponent < 0 ∧ ∃ message, error = .jl (.domainError message)) ∨
       (powerCustomErrors trace = [error] ∧
        ∃ last, trace.getLast? = some last ∧ last.observation.outcome = .error error))

private theorem batchPCResult_final {W : Type} {t : IntTy}
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t))
    (input : JInt t) (exponent : Int) (initial : W)
    (result : Option (Except (JuliaLean.base.io.Error × (W × List (PowerCustomEvent W t)))
      (JInt t × (W × List (PowerCustomEvent W t)))))
    (h : BatchPCResult custom input initial [] (powerCustomCallBudget exponent.toNat)
      (BatchPCOrigin input) result) : BatchPCFinal custom input exponent initial result := by
  cases result with
  | none => exact h
  | some result =>
      cases result with
      | error pair =>
          rcases pair with ⟨error, final, trace⟩
          exact ⟨h.1, by simpa using h.2.1, Or.inr h.2.2⟩
      | ok pair =>
          rcases pair with ⟨value, final, trace⟩
          refine ⟨batchPCCausal_public input initial final trace h.1.1 h.1.2.1,
            by simpa using h.2.1, h.1.2.2, h.2.2.2, ?_⟩
          intro empty
          left
          have hv := h.2.2.1
          simpa [BatchPCSupport, powerCustomOutputs, empty] using hv

private theorem batchPCFinal_pure {W : Type} {t : IntTy}
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t))
    (input value : JInt t) (exponent : Int) (initial : W)
    (hc : powerCustomCallBudget exponent.toNat = 0)
    (hv : value = input ∨ value.val = 1) :
    BatchPCFinal custom input exponent initial (some (.ok (value, (initial, [])))) := by
  simpa [BatchPCFinal, PowerCustomCausality, powerCustomOutputs, powerCustomErrors, hc] using hv

private theorem batchPCFinal_domain {W : Type} {t : IntTy}
    (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t))
    (input : JInt t) (exponent : Int) (initial : W) (message : String) (hp : exponent < 0) :
    BatchPCFinal custom input exponent initial
      (some (.error (.jl (.domainError message), (initial, [])))) := by
  simp [BatchPCFinal, PowerCustomCausality, powerCustomOutputs, powerCustomErrors, hp]

private theorem batchPowerCustom_accounting : PowerCustomNativeAccounting := by
  intro W world t e x p custom
  change BatchPCFinal custom x p.val world
    (JuliaLean.base.intfuncs.Models2Group16.powerBySquaring (powerBitsOps t e)
      x p (.custom (batchPCCall custom)) (world, []))
  have hs : BatchPCStable x world world [] := ⟨trivial, rfl, rfl⟩
  have hx : BatchPCSupport x ([] : List (PowerCustomEvent W t)) x := by
    simp [BatchPCSupport]
  by_cases hp1 : p.val = 1
  · have hr : JuliaLean.base.intfuncs.Models2Group16.powerBySquaring (powerBitsOps t e)
        x p (.custom (batchPCCall custom)) (world, []) = some (.ok (x, (world, []))) := by
      unfold JuliaLean.base.intfuncs.Models2Group16.powerBySquaring
      simp [powerBitsOps, JuliaLean.base.promotion.promoteTypeSame,
        JuliaLean.base.number.convertSame, JuliaLean.base.number.copy,
        JuliaLean.Proofs.base.int.eq_eq,
        show (JuliaLean.base.int.lit .i64 1).val = 1 from rfl, hp1]
    rw [hr]
    apply batchPCFinal_pure custom x x p.val world
    · rw [hp1]
      rfl
    · exact Or.inl rfl
  by_cases hp0 : p.val = 0
  · have hr : JuliaLean.base.intfuncs.Models2Group16.powerBySquaring (powerBitsOps t e)
        x p (.custom (batchPCCall custom)) (world, []) =
        some (.ok (JuliaLean.base.int.lit t 1, (world, []))) := by
      unfold JuliaLean.base.intfuncs.Models2Group16.powerBySquaring
      simp only [batch_power_one]
      simp [powerBitsOps, JuliaLean.base.promotion.promoteTypeSame,
        JuliaLean.base.number.convertSame, JuliaLean.base.number.copy,
        JuliaLean.Proofs.base.int.eq_eq,
        show (JuliaLean.base.int.lit .i64 0).val = 0 from rfl,
        show (JuliaLean.base.int.lit .i64 1).val = 1 from rfl, hp0, hp1]
    rw [hr]
    apply batchPCFinal_pure custom x _ p.val world
    · rw [hp0]
      rfl
    · right
      cases t <;> rfl
  by_cases hp2 : p.val = 2
  · have hr : JuliaLean.base.intfuncs.Models2Group16.powerBySquaring (powerBitsOps t e)
        x p (.custom (batchPCCall custom)) (world, []) =
        batchPCCall custom x x (world, []) := by
      unfold JuliaLean.base.intfuncs.Models2Group16.powerBySquaring
      simp [powerBitsOps, powerMultiply, JuliaLean.base.promotion.promoteTypeSame,
        JuliaLean.base.number.convertSame, JuliaLean.base.number.copy,
        JuliaLean.Proofs.base.int.eq_eq,
        show (JuliaLean.base.int.lit .i64 0).val = 0 from rfl,
        show (JuliaLean.base.int.lit .i64 1).val = 1 from rfl,
        show (JuliaLean.base.int.lit .i64 2).val = 2 from rfl, hp0, hp1, hp2]
    rw [hr]
    apply batchPCResult_final
    have hc := batchPCResult_weaken custom x world [] 1 _ _ _
      (batchPCResult_call custom x world world [] x x hs hx hx)
      (fun _ _ h => h.1)
    simpa only [hp2, show powerCustomCallBudget (2 : Int).toNat = 1 from rfl] using hc
  by_cases negative : p.val < 0
  · rw [batchPC_negative_bridge t e custom x p (world, []) negative]
    have h := JuliaLean.Proofs.base.intfuncs.integerPowerNegative_proven.1 t e x p negative
    by_cases unit : x.val = 1 ∨ (JuliaLean.base.int.neg x).val = 1
    · rw [if_pos unit] at h
      obtain ⟨value, hr, hv⟩ := h
      rw [hr]
      apply batchPCFinal_pure custom x value p.val world
      · have hp : p.val.toNat = 0 := by omega
        rw [hp]
        rfl
      · by_cases even : p.val % 2 = 0
        · right
          simpa [even] using hv
        · left
          apply Subtype.ext
          simpa [even] using hv
    · rw [if_neg unit] at h
      cases hr : JuliaLean.base.intfuncs.powerBits x p with
      | ok value => rw [hr] at h; cases h
      | error error =>
          rw [hr] at h
          cases error with
          | domainError message => exact batchPCFinal_domain custom x p.val world message negative
          | _ => cases h
  · have positive : 0 < p.val := by omega
    let zeros := (JuliaLean.base.intfuncs.bitsOps e).trailingZeros p
    let quotient := (JuliaLean.base.intfuncs.bitsOps e).shiftRight p (zeros + 1)
    have hq := batchPC_shift p positive
    have hq0 : 0 ≤ quotient.val := hq.1
    have hdecomp : p.val.toNat = 2 ^ zeros * (1 + 2 * quotient.val.toNat) := hq.2
    have hbudget : powerCustomCallBudget p.val.toNat = zeros + BatchPCRemaining quotient.val.toNat := by
      rw [hdecomp, batchPC_budget_shift]
      rfl
    rw [batchPC_positive_bridge t e custom x p (world, []) positive hp1 hp2]
    apply batchPCResult_final
    rw [hbudget]
    refine batchPCResult_bind custom x world world [] zeros (BatchPCRemaining quotient.val.toNat)
      _ _ _ _ (batchPC_squares custom x world zeros x world [] hs hx) ?_
    intro value current trace hstable hlength hsq
    apply batchPC_outer custom x world quotient.val.toNat value value quotient current trace
      hq0 (Nat.le_refl _) hstable hsq.1
    refine ⟨hsq.1, ?_⟩
    intro nonempty
    by_cases hz : zeros = 0
    · have he := (hsq.2.2.1 hz).2
      exact False.elim (nonempty he)
    · exact hsq.2.2.2 (by omega)




theorem powerCustomNativeAccounting_proven : PowerCustomNativeAccounting := by
  apply batchPowerCustom_accounting

end JuliaLean.Proofs.base.intfuncs.Models2Group16
