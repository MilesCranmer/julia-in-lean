import JuliaLean.Proofs.base.intfuncs

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean

theorem batchAppendBind_assoc {World A B R : Type}
    (action : JuliaLean.base.io.M World A)
    (middle : A → JuliaLean.base.io.M World B)
    (next : B → JuliaLean.base.io.M World R) :
    ((action >>= middle) >>= next) =
      (action >>= fun value => middle value >>= next) := by
  funext world
  simp only [io_bind]
  cases action world with
  | none => rfl
  | some result =>
      cases result with
      | error failure => rcases failure with ⟨error, after⟩; rfl
      | ok success => rcases success with ⟨value, after⟩; rfl

theorem batchAppendPure_bind {World A R : Type}
    (value : A) (next : A → JuliaLean.base.io.M World R) :
    ((pure value : JuliaLean.base.io.M World A) >>= next) = next value := by
  funext world
  rfl

theorem batchAppendSmallLit (value : Int) (lower : 0 ≤ value) (upper : value ≤ 128) :
    (JuliaLean.base.int.lit .i64 value).val = value := by
  exact wrapInt_of_inRange .i64 value ⟨by change -9223372036854775808 ≤ value; omega,
    by change value ≤ 9223372036854775807; omega⟩

open JuliaLean.base.intfuncs.Models2Group16
open JuliaLean.base.range

section BatchSmallNativeRange

local instance : JEltype (UnitRange JInt64) JInt64 := ⟨⟩
local instance : JFieldStart (UnitRange JInt64) JInt64 := ⟨fun r => r.start⟩
local instance : JFieldStop (UnitRange JInt64) JInt64 := ⟨fun r => r.stop⟩
local instance : JFirst (UnitRange JInt64) JInt64 := ⟨first_OrdinalRange⟩
local instance : JLast (UnitRange JInt64) JInt64 := ⟨last_OrdinalRange⟩
local instance : JLt JInt64 JInt64 := ⟨JuliaLean.base.int.lt⟩
local instance : JIsempty (UnitRange JInt64) := ⟨isempty_AbstractUnitRange⟩
local instance : JZero JInt64 := ⟨JuliaLean.base.int.lit .i64 0⟩
local instance : HSub JInt64 JInt64 JInt64 := ⟨JuliaLean.base.int.sub⟩
local instance : HAdd JInt64 JInt64 JInt64 := ⟨JuliaLean.base.int.add⟩
local instance : JEq JInt64 JInt64 := ⟨JuliaLean.base.int.eq⟩
local instance : JStep (UnitRange JInt64) JInt64 :=
  ⟨fun r => pure (step_AbstractUnitRange r)⟩

private theorem batchSmallRange_litVal (n : Nat) (hn : n ≤ 10) :
    (JuliaLean.base.int.lit .i64 (n : Int)).val = (n : Int) := by
  apply JuliaLean.Proofs.base.int.lit_of_fits
  change -9223372036854775808 ≤ (n : Int) ∧ (n : Int) ≤ 9223372036854775807
  omega

private theorem batchSmallRange_convert (x : JInt64) :
    (JConvert.convert x : JlX JInt64) = .ok x := by
  change JuliaLean.base.range.liftJl (JInt.convert "convert" .i64 x.val) = .ok x
  simp only [JInt.convert, dif_pos x.property, JuliaLean.base.range.liftJl]

private theorem batchSmallRange_oneSubZero :
    JuliaLean.base.int.sub (JuliaLean.base.int.lit .i64 1)
      (JuliaLean.base.int.lit .i64 0) = JuliaLean.base.int.lit .i64 1 := by
  apply Subtype.ext
  change (JuliaLean.base.int.sub_int _ _).val = _
  rw [JuliaLean.Proofs.base.int.sub_int_val]
  change wrapInt .i64
    ((JuliaLean.base.int.lit .i64 1).val - (JuliaLean.base.int.lit .i64 0).val) =
    wrapInt .i64 1
  rw [show (JuliaLean.base.int.lit .i64 1).val = (1 : Int) from rfl,
    show (JuliaLean.base.int.lit .i64 0).val = (0 : Int) from rfl]
  rfl

private theorem batchSmallRange_addOne (n : Nat) (hn : n ≤ 9) :
    JuliaLean.base.int.add (JuliaLean.base.int.lit .i64 (n : Int))
      (JuliaLean.base.int.lit .i64 1) =
      JuliaLean.base.int.lit .i64 ((n + 1 : Nat) : Int) := by
  apply Subtype.ext
  change (JuliaLean.base.int.add_int _ _).val = _
  rw [JuliaLean.Proofs.base.int.add_int_val,
    batchSmallRange_litVal n (by omega),
    show (JuliaLean.base.int.lit .i64 1).val = (1 : Int) from rfl]
  change wrapInt .i64 ((n : Int) + 1) = wrapInt .i64 (((n + 1 : Nat) : Int))
  congr 1

private theorem batchSmallRange_colon (first last : JInt64)
    (ordered : first.val ≤ last.val) :
    colon_T_T_Real first last = .ok ⟨first, last⟩ := by
  simp only [colon_T_T_Real, JUnitRangeT.unitRangeT, UnitRange_T_new,
    JUnitrangeLast.unitrangeLast, unitrange_last_Integer]
  have le : JLe.le first last = true := by
    change JuliaLean.base.int.le first last = true
    rw [JuliaLean.Proofs.base.int.le_eq]
    simp [ordered]
  simp only [le, ite_true]
  rfl

private theorem batchSmallRange_first (r : UnitRange JInt64) :
    JFirst.first r = .ok r.start := by
  simp only [JFirst.first, first_OrdinalRange, JFieldStart.start,
    batchSmallRange_convert]

private theorem batchSmallRange_last (r : UnitRange JInt64) :
    JLast.last r = .ok r.stop := by
  simp only [JLast.last, last_OrdinalRange, JFieldStop.stop,
    batchSmallRange_convert]

private theorem batchSmallRange_empty (r : UnitRange JInt64) :
    JIsempty.isempty r = .ok (decide (r.stop.val < r.start.val)) := by
  simp only [JIsempty.isempty, isempty_AbstractUnitRange,
    batchSmallRange_first, batchSmallRange_last, bind, Except.bind, pure, Except.pure]
  change Except.ok (JuliaLean.base.int.lt r.stop r.start) = _
  rw [JuliaLean.Proofs.base.int.lt_eq]

private theorem batchSmallRange_stepValue (r : UnitRange JInt64) :
    JStep.step r = .ok (JuliaLean.base.int.lit .i64 1) := by
  change Except.ok (JuliaLean.base.int.sub (JuliaLean.base.int.lit .i64 1)
    (JuliaLean.base.int.lit .i64 0)) = _
  rw [batchSmallRange_oneSubZero]

private theorem batchSmallRange_firstIter (r : UnitRange JInt64) :
    iterate_OrdinalRange r =
      .ok (if r.stop.val < r.start.val then none else some (r.start, r.start)) := by
  simp only [iterate_OrdinalRange, batchSmallRange_empty, batchSmallRange_first]
  by_cases empty : r.stop.val < r.start.val <;>
    simp [empty, bind, Except.bind, pure, Except.pure]

private theorem batchSmallRange_nextIter (r : UnitRange JInt64) (i : JInt64) :
    iterate_OrdinalRange_state r i =
      .ok (if i.val = r.stop.val then none else
        let next := JuliaLean.base.int.add i (JuliaLean.base.int.lit .i64 1)
        some (next, next)) := by
  simp only [iterate_OrdinalRange_state, batchSmallRange_last,
    bind, Except.bind, batchSmallRange_stepValue]
  change (do
    if JuliaLean.base.int.eq i r.stop then return none
    let next ← JConvert.convert
      (JuliaLean.base.int.add i (JuliaLean.base.int.lit .i64 1))
    pure (some (next, next))) = _
  rw [JuliaLean.Proofs.base.int.eq_eq]
  by_cases final : i.val = r.stop.val <;>
    simp [final, batchSmallRange_convert, bind, Except.bind, pure, Except.pure]

private def batchSmallRange_loopStep {W S : Type} (last : JInt64)
    (body : S → JInt64 → JuliaLean.base.io.M W S) :
    S × Option (JInt64 × JInt64) →
      JuliaLean.base.io.M W (Sum S (S × Option (JInt64 × JInt64)))
  | (state, none) => pure (.inl state)
  | (state, some (value, iteratorState)) => do
      let state ← body state value
      let next := if iteratorState.val = last.val then none else
        let value := JuliaLean.base.int.add iteratorState (JuliaLean.base.int.lit .i64 1)
        some (value, value)
      pure (.inr (state, next))

private theorem batchSmallRange_reduce {W S : Type} (first last : JInt64)
    (ordered : first.val ≤ last.val)
    (body : S → JInt64 → JuliaLean.base.io.M W S) (initial : S) :
    formattingForNativeRange first last body initial =
      JuliaLean.base.io.whileLoop (batchSmallRange_loopStep last body)
        (initial, some (first, first)) := by
  funext world
  simp only [formattingForNativeRange, batchSmallRange_colon first last ordered,
    formattingLiftRange, io_bind, io_pure, batchSmallRange_firstIter,
    batchSmallRange_nextIter,
    show ¬ last.val < first.val by omega, if_false]
  congr 1
  funext state w
  rcases state with ⟨state, _ | ⟨value, iteratorState⟩⟩
  · rfl
  · simp only [batchSmallRange_loopStep, io_bind, io_pure]

private theorem batchSmallRange_done {W S : Type} (last : JInt64)
    (body : S → JInt64 → JuliaLean.base.io.M W S) (state : S) :
    JuliaLean.base.io.whileLoop (batchSmallRange_loopStep last body) (state, none) =
      (pure state : JuliaLean.base.io.M W S) := by
  funext world
  rw [JuliaLean.base.io.whileLoop.eq_def]
  rfl

private theorem batchSmallRange_more {W S : Type} (last : JInt64)
    (body : S → JInt64 → JuliaLean.base.io.M W S)
    (state : S) (value iteratorState : JInt64) :
    JuliaLean.base.io.whileLoop (batchSmallRange_loopStep last body)
        (state, some (value, iteratorState)) =
      (body state value >>= fun state =>
        JuliaLean.base.io.whileLoop (batchSmallRange_loopStep last body)
          (state, if iteratorState.val = last.val then none else
            let next := JuliaLean.base.int.add iteratorState (JuliaLean.base.int.lit .i64 1)
            some (next, next))) := by
  funext world
  conv => lhs; rw [JuliaLean.base.io.whileLoop.eq_def]
  simp only [batchSmallRange_loopStep, io_bind, io_pure]
  cases run : body state value world with
  | none => rfl
  | some result =>
    cases result with
    | error error => rfl
    | ok result =>
      rcases result with ⟨state, world⟩
      rfl

def batchSmallRange_fold {W S : Type}
    (body : S → JInt64 → JuliaLean.base.io.M W S) : Nat → Nat → S → JuliaLean.base.io.M W S
  | 0, _, state => pure state
  | count + 1, first, state =>
      body state (JuliaLean.base.int.lit .i64 (first : Int)) >>= fun state =>
        batchSmallRange_fold body count (first + 1) state

private theorem batchSmallRange_segment {W S : Type}
    (body : S → JInt64 → JuliaLean.base.io.M W S) (count : Nat) :
    ∀ (first : Nat) (initial : S), first + count ≤ 9 →
      JuliaLean.base.io.whileLoop
        (batchSmallRange_loopStep (JuliaLean.base.int.lit .i64 ((first + count : Nat) : Int)) body)
        (initial, some (JuliaLean.base.int.lit .i64 (first : Int),
          JuliaLean.base.int.lit .i64 (first : Int))) =
        batchSmallRange_fold body (count + 1) first initial := by
  induction count with
  | zero =>
    intro first initial bounded
    simp only [Nat.add_zero]
    rw [batchSmallRange_more, if_pos rfl]
    simp only [batchSmallRange_done]
    rfl
  | succ count ih =>
    intro first initial bounded
    rw [batchSmallRange_more]
    have different :
        (JuliaLean.base.int.lit .i64 (first : Int)).val ≠
          (JuliaLean.base.int.lit .i64 ((first + (count + 1) : Nat) : Int)).val := by
      rw [batchSmallRange_litVal first (by omega),
        batchSmallRange_litVal (first + (count + 1)) (by omega)]
      omega
    simp only [different, ite_false, batchSmallRange_addOne first (by omega)]
    rw [batchSmallRange_fold]
    apply congrArg (fun next : S → JuliaLean.base.io.M W S =>
      body initial (JuliaLean.base.int.lit .i64 (first : Int)) >>= next)
    funext state
    have sum : first + (count + 1) = (first + 1) + count := by omega
    simpa only [sum] using ih (first + 1) state (by omega)

private theorem batchSmallRange_interval {W S : Type}
    (body : S → JInt64 → JuliaLean.base.io.M W S) (initial : S)
    (first count : Nat) (bounded : first + count ≤ 9) :
    formattingForNativeRange (JuliaLean.base.int.lit .i64 (first : Int))
      (JuliaLean.base.int.lit .i64 ((first + count : Nat) : Int)) body initial =
      batchSmallRange_fold body (count + 1) first initial := by
  have ordered : (JuliaLean.base.int.lit .i64 (first : Int)).val ≤
      (JuliaLean.base.int.lit .i64 ((first + count : Nat) : Int)).val := by
    rw [batchSmallRange_litVal first (by omega),
      batchSmallRange_litVal (first + count) (by omega)]
    omega
  rw [batchSmallRange_reduce _ _ ordered]
  exact batchSmallRange_segment body count first initial bounded

theorem batchSmallRange_zeroToThree {W S : Type}
    (body : S → JInt64 → JuliaLean.base.io.M W S) (initial : S) :
    formattingForNativeRange (JuliaLean.base.int.lit .i64 0)
      (JuliaLean.base.int.lit .i64 3) body initial =
      batchSmallRange_fold body 4 0 initial := by
  exact batchSmallRange_interval body initial 0 3 (by omega)

private theorem batchSmallRange_count {W S : Type}
    (body : S → JInt64 → JuliaLean.base.io.M W S) (initial : S)
    (count : Nat) (positive : 0 < count) (bounded : count ≤ 9) :
    formattingForNativeRange (JuliaLean.base.int.lit .i64 1)
      (JuliaLean.base.int.lit .i64 (count : Int)) body initial =
      batchSmallRange_fold body count 1 initial := by
  have ordered : (JuliaLean.base.int.lit .i64 1).val ≤
      (JuliaLean.base.int.lit .i64 (count : Int)).val := by
    rw [show (JuliaLean.base.int.lit .i64 1).val = (1 : Int) from rfl,
      batchSmallRange_litVal count (by omega)]
    omega
  rw [batchSmallRange_reduce _ _ ordered]
  cases count with
  | zero => omega
  | succ count =>
      have sum : 1 + count = count + 1 := by omega
      simpa only [sum, show ((1 : Nat) : Int) = (1 : Int) from rfl] using
        batchSmallRange_segment body count 1 initial (by omega)

theorem batchSmallRange_nine_fold {W S : Type}
    (body : S → JInt64 → JuliaLean.base.io.M W S) (initial : S) :
    formattingForNativeRange (JuliaLean.base.int.lit .i64 1)
      (JuliaLean.base.int.lit .i64 9) body initial =
      batchSmallRange_fold body 9 1 initial := by
  simpa only [show ((9 : Nat) : Int) = (9 : Int) from rfl] using
    batchSmallRange_count body initial 9 (by omega) (by omega)

end BatchSmallNativeRange

end JuliaLean.Proofs.base.intfuncs.Models2Group16

