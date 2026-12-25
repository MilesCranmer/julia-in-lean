import JuliaLean.Proofs.base.intfuncs.FormattingCommon

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean
open JuliaLean.base.intfuncs.Models2Group16

private abbrev BatchDecTrace (V Iter State : Type) := List (DecEvent V Iter State)

private theorem batchDec_bind_assoc {W A B R : Type}
    (action : JuliaLean.base.io.M W A) (next : A → JuliaLean.base.io.M W B)
    (last : B → JuliaLean.base.io.M W R) :
    ((action >>= next) >>= last) = (action >>= fun value => next value >>= last) := by
  funext world
  simp only [io_bind]
  cases action world with
  | none => rfl
  | some result => cases result <;> rfl

private theorem batchDec_pure_bind {W A R : Type} (value : A)
    (next : A → JuliaLean.base.io.M W R) : (pure value >>= next) = next value := by
  funext world
  rfl

private theorem batchDec_bind_ite {W A R : Type} (p : Prop) [Decidable p]
    (yes no : JuliaLean.base.io.M W A) (next : A → JuliaLean.base.io.M W R) :
    ((if p then yes else no) >>= next) = if p then yes >>= next else no >>= next := by
  by_cases h : p <;> simp only [h, ite_true, ite_false]

private def batchDecTailEvent {V Iter State : Type} : DecEvent V Iter State → Bool
  | .rem64 _ _ => true
  | _ => false

private theorem batchDec_count_append {V Iter State : Type} (kind : DecCount)
    (first second : BatchDecTrace V Iter State) :
    decEventCount kind (first ++ second) = decEventCount kind first + decEventCount kind second := by
  simp [decEventCount, List.filterMap_append]

private theorem batchDec_before_cons {V Iter State : Type}
    (event : DecEvent V Iter State) (trace : BatchDecTrace V Iter State) :
    decBeforeTail (event :: trace) =
      if batchDecTailEvent event then [] else event :: decBeforeTail trace := by
  cases event <;> simp [decBeforeTail, batchDecTailEvent, List.takeWhile_cons]

private theorem batchDec_tailCount_cons {V Iter State : Type}
    (event : DecEvent V Iter State) (trace : BatchDecTrace V Iter State) :
    decEventCount .rem64 (event :: trace) =
      decEventCount .rem64 trace + if batchDecTailEvent event then 1 else 0 := by
  cases event <;> simp [decEventCount, batchDecTailEvent, Nat.add_comm]

private theorem batchDec_before_length {V Iter State : Type}
    (trace : BatchDecTrace V Iter State) :
    (decBeforeTail trace).length = trace.length ↔ decEventCount .rem64 trace = 0 := by
  induction trace with
  | nil => rfl
  | cons event trace ih =>
    rw [batchDec_before_cons, batchDec_tailCount_cons]
    cases h : batchDecTailEvent event <;> simp [h, ih]

private theorem batchDec_before_concat {V Iter State : Type}
    (trace suffix : BatchDecTrace V Iter State) :
    decBeforeTail (trace ++ suffix) =
      if decEventCount .rem64 trace = 0 then trace ++ decBeforeTail suffix
      else decBeforeTail trace := by
  rw [show decBeforeTail (trace ++ suffix) =
      if (decBeforeTail trace).length = trace.length then trace ++ decBeforeTail suffix
      else decBeforeTail trace from List.takeWhile_append]
  by_cases h : decEventCount .rem64 trace = 0
  · rw [if_pos h, if_pos ((batchDec_before_length trace).mpr h)]
  · rw [if_neg h, if_neg (fun he => h ((batchDec_before_length trace).mp he))]

private theorem batchDec_before_append {V Iter State : Type}
    (trace : BatchDecTrace V Iter State) (event : DecEvent V Iter State) :
    decBeforeTail (trace ++ [event]) =
      if decEventCount .rem64 trace = 0 then
        if batchDecTailEvent event then trace else trace ++ [event]
      else decBeforeTail trace := by
  rw [batchDec_before_concat, batchDec_before_cons]
  cases batchDecTailEvent event <;> simp [show decBeforeTail ([] : BatchDecTrace V Iter State) = [] from rfl]

private theorem batchDec_before_zero {V Iter State : Type}
    (trace : BatchDecTrace V Iter State) (h : decEventCount .rem64 trace = 0) :
    decBeforeTail trace = trace := by
  have he := batchDec_before_concat trace []
  simpa only [List.append_nil, h, ite_true, show decBeforeTail ([] : BatchDecTrace V Iter State) = [] from rfl] using he

private def BatchDecLegal {V Iter State : Type} (neg : Bool) : DecEvent V Iter State → Prop
  | .chunk _ divisor _ => divisor.val = 1000000000
  | .hundred _ divisor _ => divisor.val = 100
  | .first _ index _ => index.val = 1
  | .final _ index _ _ => index.val = 2
  | .condition .outer literal _ => literal = 9
  | .condition .wide literal _ => literal = IntTy.max .u64
  | .condition .pair literal _ => literal = 2
  | .condition .final literal _ => literal = if neg then 1 else 0
  | .indexExpr one _ => one.val = 1
  | _ => True

private structure BatchDecCore {V Iter State : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (trace : BatchDecTrace V Iter State) : Prop where
  head : ∃ result, trace.head? = some (.ndigits x pad result)
  digits : decEventCount .ndigits trace = 1
  tailCount : decEventCount .rem64 trace = if tail then 1 else 0
  firstInputs : decFirstInputs trace = decDivremResults trace
  finalInputs : decFinalInputs trace = decFirstStates trace
  firstCount : decEventCount .first trace = decEventCount .chunk trace + decEventCount .hundred trace
  finalCount : decEventCount .final trace = decEventCount .first trace
  oftypeCount : decEventCount .oftype trace = decEventCount .chunk trace
  rem32Count : decEventCount .rem32 trace = decEventCount .chunk trace
  strings : decStrings trace = objects
  pairBalance : (decEventCount .hundred (decBeforeTail trace) : Int) =
    4 * (decEventCount .chunk trace : Int) + balance
  legal : ∀ event ∈ trace, BatchDecLegal neg event

private theorem batchDec_core_invariant {V Iter State : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (trace : BatchDecTrace V Iter State)
    (core : BatchDecCore x pad neg tail balance objects trace)
    (balanced : tail = true → balance = 0) : DecTraceInvariant x pad neg trace := by
  refine ⟨core.head, core.digits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [core.tailCount]
    cases tail <;> decide
  · simp only [core.firstInputs, List.take_length]
  · simpa only [core.firstInputs] using Nat.le_refl (decDivremResults trace).length
  · simp only [core.finalInputs, List.take_length]
  · simpa only [core.finalInputs] using Nat.le_refl (decFirstStates trace).length
  · simpa only [core.rem32Count, core.oftypeCount] using Nat.le_refl (decEventCount .chunk trace)
  · simpa only [core.oftypeCount] using Nat.le_refl (decEventCount .chunk trace)
  · intro one
    have count := core.tailCount
    have balanceLaw := core.pairBalance
    cases tail with
    | false => simp at count; omega
    | true => have := balanced rfl; omega
  · intro value divisor result member
    exact core.legal (.chunk value divisor result) member
  · intro value divisor result member
    exact core.legal (.hundred value divisor result) member
  · intro value index result member
    exact core.legal (.first value index result) member
  · intro value index state result member
    exact core.legal (.final value index state result) member
  · intro literal result member
    exact core.legal (.condition .outer literal result) member
  · intro literal result member
    exact core.legal (.condition .wide literal result) member
  · intro literal result member
    exact core.legal (.condition .pair literal result) member
  · intro literal result member
    exact core.legal (.condition .final literal result) member
  · intro one result member
    exact core.legal (.indexExpr one result) member

private theorem batchDec_core_success {V Iter State : Type}
    (x : V) (pad : JInt64) (neg : Bool) (value : FormattingStringValue V)
    (trace : BatchDecTrace V Iter State)
    (core : BatchDecCore x pad neg true 0 [value] trace)
    (quiet : trace.filterMap decEventError = []) : DecTerminal trace (.ok value) := by
  exact ⟨core.strings, quiet, core.tailCount, core.firstCount, core.finalCount,
    core.oftypeCount, core.rem32Count⟩

private theorem batchDec_observed_error {V Iter State : Type}
    (trace : BatchDecTrace V Iter State) (event : DecEvent V Iter State)
    (error : JuliaLean.base.io.Error)
    (quiet : trace.filterMap decEventError = []) (failed : decEventError event = some error) :
    DecTerminal (trace ++ [event]) (.error error) := by
  left
  refine ⟨?_, event, ?_, failed⟩
  · simp [List.filterMap_append, quiet, failed]
  · simp

private theorem batchDec_local_error {V Iter State : Type}
    (trace : BatchDecTrace V Iter State) (error : JuliaLean.base.io.Error)
    (quiet : trace.filterMap decEventError = [])
    (kind : error = .jl .boundsError ∨ error = .jl (.methodError "_string_n") ∨
      error = .jl (.methodError "unsafe_store!") ∨
      error = .foreignError "TypeError" "pointerset UInt8") :
    DecTerminal trace (.error error) := Or.inr ⟨quiet, kind⟩

private theorem batchDec_record_bind {W V Iter State A R : Type}
    (event : Except JuliaLean.base.io.Error A → DecEvent V Iter State)
    (action : JuliaLean.base.io.M (DecWorld W) A)
    (next : A → JuliaLean.base.io.M (DecWorld (W × BatchDecTrace V Iter State)) R)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (post : Option (Except
      (JuliaLean.base.io.Error × DecWorld (W × BatchDecTrace V Iter State))
      (R × DecWorld (W × BatchDecTrace V Iter State))) → Prop)
    (diverges : post none)
    (fails : ∀ error afterWorld afterHeader afterHeap,
      post (some (.error (error, (((afterWorld, trace ++ [event (.error error)]), afterHeader), afterHeap)))))
    (succeeds : ∀ value afterWorld afterHeader afterHeap,
      post (next value (((afterWorld, trace ++ [event (.ok value)]), afterHeader), afterHeap))) :
    post ((recordDecCall event action >>= next) (((world, trace), header), heap)) := by
  simp only [io_bind, recordDecCall, recordCall]
  cases run : action ((world, header), heap) with
  | none => exact diverges
  | some result =>
      cases result with
      | error error =>
          rcases error with ⟨error, ⟨afterWorld, afterHeader⟩, afterHeap⟩
          exact fails error afterWorld afterHeader afterHeap
      | ok value =>
          rcases value with ⟨value, ⟨afterWorld, afterHeader⟩, afterHeap⟩
          exact succeeds value afterWorld afterHeader afterHeap

private def BatchDecGood {V Iter State : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (trace : BatchDecTrace V Iter State) : Prop :=
  BatchDecCore x pad neg tail balance objects trace ∧ trace.filterMap decEventError = []

private def BatchDecResult {W V Iter State R : Type}
    (x : V) (pad : JInt64) (neg : Bool)
    (accepted : R → BatchDecTrace V Iter State → Prop) :
    Option (Except (JuliaLean.base.io.Error × DecWorld (W × BatchDecTrace V Iter State))
      (R × DecWorld (W × BatchDecTrace V Iter State))) → Prop
  | none => True
  | some (.error (error, (((_, trace), _), _))) =>
      DecTraceInvariant x pad neg trace ∧ DecTerminal trace (.error error)
  | some (.ok (value, (((_, trace), _), _))) => accepted value trace

private theorem batchDec_bind {W V Iter State A R : Type}
    (x : V) (pad : JInt64) (neg : Bool)
    (action : JuliaLean.base.io.M (DecWorld (W × BatchDecTrace V Iter State)) A)
    (next : A → JuliaLean.base.io.M (DecWorld (W × BatchDecTrace V Iter State)) R)
    (world : DecWorld (W × BatchDecTrace V Iter State))
    (middle : A → BatchDecTrace V Iter State → Prop)
    (accepted : R → BatchDecTrace V Iter State → Prop)
    (first : BatchDecResult x pad neg middle (action world))
    (after : ∀ value afterWorld afterTrace afterHeader afterHeap,
      middle value afterTrace →
      BatchDecResult x pad neg accepted
        (next value (((afterWorld, afterTrace), afterHeader), afterHeap))) :
    BatchDecResult x pad neg accepted ((action >>= next) world) := by
  simp only [io_bind]
  cases run : action world with
  | none => trivial
  | some result =>
      rw [run] at first
      cases result with
      | error error => exact first
      | ok value =>
          rcases value with ⟨value, ⟨⟨afterWorld, afterTrace⟩, afterHeader⟩, afterHeap⟩
          exact after value afterWorld afterTrace afterHeader afterHeap first

private theorem batchDec_head_append {V Iter State : Type}
    (x : V) (pad : JInt64) (trace suffix : BatchDecTrace V Iter State)
    (head : ∃ result, trace.head? = some (.ndigits x pad result)) :
    ∃ result, (trace ++ suffix).head? = some (.ndigits x pad result) := by
  cases trace with
  | nil => simp at head
  | cons event rest => exact head

private def BatchDecNeutral {V Iter State : Type} : DecEvent V Iter State → Prop
  | .scalar _ _ | .condition _ _ _ | .size _ | .pointer _ | .index _ _ |
      .indexExpr _ _ | .tableOther _ _ | .byte _ | .converted _ _ | .unit _ => True
  | _ => False

private theorem batchDec_neutral_count {V Iter State : Type}
    (event : DecEvent V Iter State) (neutral : BatchDecNeutral event) (kind : DecCount) :
    decEventCount kind [event] = 0 := by
  cases event <;> cases kind <;> simp_all [BatchDecNeutral, decEventCount]

private theorem batchDec_neutral_tail {V Iter State : Type}
    (event : DecEvent V Iter State) (neutral : BatchDecNeutral event) :
    batchDecTailEvent event = false := by
  cases event <;> simp_all [BatchDecNeutral, batchDecTailEvent]

private theorem batchDec_core_neutral {V Iter State : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (trace : BatchDecTrace V Iter State)
    (core : BatchDecCore x pad neg tail balance objects trace)
    (event : DecEvent V Iter State) (neutral : BatchDecNeutral event)
    (legal : BatchDecLegal neg event) :
    BatchDecCore x pad neg tail balance objects (trace ++ [event]) := by
  have count (kind : DecCount) : decEventCount kind (trace ++ [event]) = decEventCount kind trace := by
    rw [batchDec_count_append, batchDec_neutral_count event neutral, Nat.add_zero]
  have firstInputs : decFirstInputs (trace ++ [event]) = decFirstInputs trace := by
    cases event <;> simp_all [BatchDecNeutral, decFirstInputs, List.filterMap_append]
  have results : decDivremResults (trace ++ [event]) = decDivremResults trace := by
    cases event <;> simp_all [BatchDecNeutral, decDivremResults, List.filterMap_append]
  have finalInputs : decFinalInputs (trace ++ [event]) = decFinalInputs trace := by
    cases event <;> simp_all [BatchDecNeutral, decFinalInputs, List.filterMap_append]
  have states : decFirstStates (trace ++ [event]) = decFirstStates trace := by
    cases event <;> simp_all [BatchDecNeutral, decFirstStates, List.filterMap_append]
  have strings : decStrings (trace ++ [event]) = decStrings trace := by
    cases event <;> simp_all [BatchDecNeutral, decStrings, List.filterMap_append]
  refine {
    head := batchDec_head_append x pad trace [event] core.head
    digits := by rw [count]; exact core.digits
    tailCount := by rw [count]; exact core.tailCount
    firstInputs := by rw [firstInputs, results]; exact core.firstInputs
    finalInputs := by rw [finalInputs, states]; exact core.finalInputs
    firstCount := by rw [count, count, count]; exact core.firstCount
    finalCount := by rw [count, count]; exact core.finalCount
    oftypeCount := by rw [count, count]; exact core.oftypeCount
    rem32Count := by rw [count, count]; exact core.rem32Count
    strings := strings.trans core.strings
    pairBalance := ?_
    legal := ?_ }
  · rw [batchDec_before_append, core.tailCount, batchDec_neutral_tail event neutral]
    cases tail with
    | false =>
        simp only [Bool.false_eq_true, ite_false, ite_true]
        rw [count, count]
        have before : decBeforeTail trace = trace :=
          batchDec_before_zero trace core.tailCount
        simpa only [before] using core.pairBalance
    | true =>
        simp only [ite_true, Nat.one_ne_zero, ite_false]
        rw [count]
        exact core.pairBalance
  · intro found member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with member | same
    · exact core.legal found member
    · subst found
      exact legal

private theorem batchDec_good_neutral {V Iter State : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg tail balance objects trace)
    (event : DecEvent V Iter State) (neutral : BatchDecNeutral event)
    (legal : BatchDecLegal neg event) (quiet : decEventError event = none) :
    BatchDecGood x pad neg tail balance objects (trace ++ [event]) := by
  refine ⟨batchDec_core_neutral x pad neg tail balance objects trace good.1 event neutral legal, ?_⟩
  simp [List.filterMap_append, good.2, quiet]

private theorem batchDec_neutral_observation {W V Iter State A : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V))
    (event : Except JuliaLean.base.io.Error A → DecEvent V Iter State)
    (action : JuliaLean.base.io.M (DecWorld W) A)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg tail balance objects trace)
    (balanced : tail = true → balance = 0)
    (neutral : ∀ result, BatchDecNeutral (event result))
    (legal : ∀ result, BatchDecLegal neg (event result))
    (success : ∀ value, decEventError (event (.ok value)) = none)
    (failure : ∀ error, decEventError (event (.error error)) = some error) :
    BatchDecResult x pad neg (fun _ after => BatchDecGood x pad neg tail balance objects after)
      (recordDecCall event action (((world, trace), header), heap)) := by
  simp only [recordDecCall, recordCall]
  cases run : action ((world, header), heap) with
  | none => trivial
  | some result =>
      cases result with
      | error error =>
          rcases error with ⟨error, ⟨afterWorld, afterHeader⟩, afterHeap⟩
          refine ⟨?_, batchDec_observed_error trace _ error good.2 (failure error)⟩
          exact batchDec_core_invariant x pad neg tail balance objects _
            (batchDec_core_neutral x pad neg tail balance objects trace good.1
              (event (.error error)) (neutral _) (legal _)) balanced
      | ok value =>
          rcases value with ⟨value, ⟨afterWorld, afterHeader⟩, afterHeap⟩
          exact batchDec_good_neutral x pad neg tail balance objects trace good
            (event (.ok value)) (neutral _) (legal _) (success value)

private theorem batchDec_read_native {W V Iter State : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (abi : DecABI) (index : JInt64)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg tail balance objects trace)
    (balanced : tail = true → balance = 0) :
    BatchDecResult x pad neg (fun _ after => BatchDecGood x pad neg tail balance objects after)
      (decReadPairNative abi index (((world, trace), header), heap)) := by
  have read := decKnownTableReadSharedMemory_proven (W × BatchDecTrace V Iter State)
    abi (((world, trace), header), heap) index
  dsimp only at read
  split at read
  · obtain ⟨cell, run, _⟩ := read
    rw [run]
    exact good
  · rw [read]
    exact ⟨batchDec_core_invariant x pad neg tail balance objects trace good.1 balanced,
      batchDec_local_error trace _ good.2 (Or.inl rfl)⟩

private theorem batchDec_native_store {W V Iter State : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (ops : DecOps W V Iter State)
    (pointer : JuliaLean.base.pointer.Ptr (JInt .u8)) (byte : JInt .u8) (index : JInt64)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg tail balance objects trace) :
    BatchDecResult x pad neg (fun _ after => BatchDecGood x pad neg tail balance objects after)
      (formattingStore (observeDecOps ops).formatting (.bytePointer pointer) byte (.inl index)
        (((world, trace), header), heap)) := by
  obtain ⟨afterHeap, run, _⟩ := formattingNativeStoreFootprint_proven
    ((W × BatchDecTrace V Iter State) × DecTableHeader) V (observeDecOps ops).formatting
    pointer byte index (((world, trace), header), heap)
  rw [run]
  exact good

private theorem batchDec_one : (JuliaLean.base.int.lit .i64 1).val = 1 :=
  rfl

private theorem batchDec_two : (JuliaLean.base.int.lit .i64 2).val = 2 :=
  rfl

private theorem batchDec_nine : (JuliaLean.base.int.lit .i64 9).val = 9 :=
  rfl

private theorem batchDec_hundred : (JuliaLean.base.int.lit .u8 100).val = 100 :=
  rfl

private theorem batchDec_billion : (JuliaLean.base.int.lit .u32 1000000000).val = 1000000000 :=
  rfl

private theorem batchDec_maximum :
    (JuliaLean.base.int.lit .u64 (IntTy.max .u64)).val = IntTy.max .u64 :=
  rfl

local macro "batch_dec_neutral " good:ident balanced:term : tactic =>
  `(tactic| (
    apply batchDec_neutral_observation
    · exact $good
    · exact $balanced
    all_goals
      intro result
      simp [BatchDecNeutral, BatchDecLegal, decEventError,
        batchDec_one, batchDec_two, batchDec_nine, batchDec_hundred, batchDec_billion,
        batchDec_maximum]))

private theorem batchDec_getPair {W V Iter State : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (ops : DecOps W V Iter State) (remainder : V)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg tail balance objects trace)
    (balanced : tail = true → balance = 0) :
    BatchDecResult x pad neg (fun _ after => BatchDecGood x pad neg tail balance objects after)
      (decGetPair (observeDecOps ops) remainder (((world, trace), header), heap)) := by
  unfold decGetPair
  simp only [observeDecOps]
  refine batchDec_bind x pad neg _ _ _
    (fun _ after => BatchDecGood x pad neg tail balance objects after) _ ?_ ?_
  · batch_dec_neutral good balanced
  · intro rem w1 t1 h1 hp1 g1
    refine batchDec_bind x pad neg _ _ _
      (fun _ after => BatchDecGood x pad neg tail balance objects after) _ ?_ ?_
    · batch_dec_neutral g1 balanced
    · intro index w2 t2 h2 hp2 g2
      cases index with
      | inl index =>
          refine batchDec_bind x pad neg _ _ _
            (fun _ after => BatchDecGood x pad neg tail balance objects after) _ ?_ ?_
          · exact batchDec_read_native x pad neg tail balance objects ops.abi index w2 h2 hp2 t2 g2 balanced
          · intro cell w3 t3 h3 hp3 g3
            exact g3
      | inr index => batch_dec_neutral g2 balanced

private theorem batchDec_pairHigh {W V Iter State : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (ops : DecOps W V Iter State)
    (value : Sum (JInt .u16) V)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg tail balance objects trace)
    (balanced : tail = true → balance = 0) :
    BatchDecResult x pad neg (fun _ after => BatchDecGood x pad neg tail balance objects after)
      (decPairHigh (observeDecOps ops) value (((world, trace), header), heap)) := by
  cases value with
  | inl value => exact good
  | inr value =>
      simp only [decPairHigh, observeDecOps]
      refine batchDec_bind x pad neg _ _ _
        (fun _ after => BatchDecGood x pad neg tail balance objects after) _ ?_ ?_
      · batch_dec_neutral good balanced
      · intro shifted w1 t1 h1 hp1 g1
        batch_dec_neutral g1 balanced

private theorem batchDec_pairLow {W V Iter State : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (ops : DecOps W V Iter State)
    (value : Sum (JInt .u16) V)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg tail balance objects trace)
    (balanced : tail = true → balance = 0) :
    BatchDecResult x pad neg (fun _ after => BatchDecGood x pad neg tail balance objects after)
      (decPairLow (observeDecOps ops) value (((world, trace), header), heap)) := by
  cases value with
  | inl value => exact good
  | inr value =>
      simp only [decPairLow, observeDecOps]
      batch_dec_neutral good balanced

private theorem batchDec_ascii {W V Iter State : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (ops : DecOps W V Iter State) (value : V)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg tail balance objects trace)
    (balanced : tail = true → balance = 0) :
    BatchDecResult x pad neg (fun _ after => BatchDecGood x pad neg tail balance objects after)
      (decAscii (observeDecOps ops) value (((world, trace), header), heap)) := by
  simp only [decAscii, observeDecOps]
  refine batchDec_bind x pad neg _ _ _
    (fun _ after => BatchDecGood x pad neg tail balance objects after) _ ?_ ?_
  · batch_dec_neutral good balanced
  · intro byte w1 t1 h1 hp1 g1
    cases byte with
    | inl byte => exact g1
    | inr value => batch_dec_neutral g1 balanced

private theorem batchDec_throw {W V Iter State A : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V))
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg tail balance objects trace)
    (balanced : tail = true → balance = 0)
    (error : JuliaLean.base.io.Error)
    (kind : error = .jl .boundsError ∨ error = .jl (.methodError "_string_n") ∨
      error = .jl (.methodError "unsafe_store!") ∨
      error = .foreignError "TypeError" "pointerset UInt8") :
    BatchDecResult x pad neg (fun (_ : A) after => BatchDecGood x pad neg tail balance objects after)
      ((throw error : JuliaLean.base.io.M (DecWorld (W × BatchDecTrace V Iter State)) A)
        (((world, trace), header), heap)) := by
  exact ⟨batchDec_core_invariant x pad neg tail balance objects trace good.1 balanced,
    batchDec_local_error trace error good.2 kind⟩

private theorem batchDec_nativeWrite {W V Iter State : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V))
    (pointer : JuliaLean.base.pointer.Ptr (JInt .u8)) (byte : JInt .u8) (index : JInt64)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg tail balance objects trace) :
    BatchDecResult x pad neg (fun _ after => BatchDecGood x pad neg tail balance objects after)
      (formattingNativeWrite pointer byte index (((world, trace), header), heap)) := by
  unfold formattingNativeWrite JuliaLean.base.io.getWorld JuliaLean.base.io.setWorld
  simp only [io_bind]
  exact good

private theorem batchDec_lift_bind {W A R : Type} (value : A)
    (next : A → JuliaLean.base.io.M W R) :
    (JuliaLean.base.io.liftJl (.ok value) >>= next) = next value := by
  funext world
  rfl

private theorem batchDec_byteStore {W V Iter State : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (ops : DecOps W V Iter State)
    (pointer : FormattingPointer V) (byte : JInt .u8) (index : Sum JInt64 V)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg tail balance objects trace)
    (balanced : tail = true → balance = 0) :
    BatchDecResult x pad neg (fun _ after => BatchDecGood x pad neg tail balance objects after)
      (formattingStore (observeDecOps ops).formatting pointer byte index
        (((world, trace), header), heap)) := by
  cases pointer with
  | other pointer =>
      simp only [formattingStore, observeDecOps]
      batch_dec_neutral good balanced
  | bytePointer pointer =>
      cases index with
      | inl index =>
          exact batchDec_native_store x pad neg tail balance objects ops pointer byte index
            world header heap trace good
      | inr index =>
          simp only [formattingStore, observeDecOps]
          cases route : ops.formatting.storeByteRoute index with
          | custom =>
              simp only [route]
              batch_dec_neutral good balanced
          | noMethod =>
              simp only [route]
              exact batchDec_throw x pad neg tail balance objects world header heap trace good balanced
                _ (Or.inr (Or.inr (Or.inl rfl)))
          | integer =>
              simp only [route, convert_self, batchDec_lift_bind]
              refine batchDec_bind x pad neg _ _ _
                (fun _ after => BatchDecGood x pad neg tail balance objects after) _ ?_ ?_
              · batch_dec_neutral good balanced
              · intro index w1 t1 h1 hp1 g1
                exact batchDec_nativeWrite x pad neg tail balance objects pointer byte index
                  w1 h1 hp1 t1 g1

private theorem batchDec_nativeIndex {W V Iter State : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (ops : DecOps W V Iter State)
    (index : Sum JInt64 V)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg tail balance objects trace)
    (balanced : tail = true → balance = 0) :
    BatchDecResult x pad neg (fun _ after => BatchDecGood x pad neg tail balance objects after)
      ((match index with
        | .inl index => JuliaLean.base.io.liftJl (JuliaLean.base.int.convert .i64 index)
        | .inr index => (observeDecOps ops).formatting.toNativeIndex index)
        (((world, trace), header), heap)) := by
  cases index with
  | inl index =>
      dsimp only
      rw [convert_self index]
      exact good
  | inr index =>
      simp only [observeDecOps]
      batch_dec_neutral good balanced

private theorem batchDec_store {W V Iter State : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (ops : DecOps W V Iter State)
    (pointer : FormattingPointer V) (value : Sum (JInt .u8) V) (index : Sum JInt64 V)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg tail balance objects trace)
    (balanced : tail = true → balance = 0) :
    BatchDecResult x pad neg (fun _ after => BatchDecGood x pad neg tail balance objects after)
      (decStore (observeDecOps ops) pointer value index (((world, trace), header), heap)) := by
  cases value with
  | inl byte =>
      exact batchDec_byteStore x pad neg tail balance objects ops pointer byte index
        world header heap trace good balanced
  | inr value =>
      cases pointer with
      | other pointer =>
          simp only [decStore, observeDecOps]
          batch_dec_neutral good balanced
      | bytePointer pointer =>
          simp only [decStore, observeDecOps]
          cases route : ops.valueStoreRoute value index with
          | custom =>
              simp only [route]
              batch_dec_neutral good balanced
          | noMethod =>
              simp only [route]
              exact batchDec_throw x pad neg tail balance objects world header heap trace good balanced
                _ (Or.inr (Or.inr (Or.inl rfl)))
          | integer =>
              simp only [route]
              refine batchDec_bind x pad neg _ _ _
                (fun _ after => BatchDecGood x pad neg tail balance objects after) _ ?_ ?_
              · batch_dec_neutral good balanced
              · intro converted w1 t1 h1 hp1 g1
                have finish (index : JInt64) (w2 : W) (t2 : BatchDecTrace V Iter State)
                    (h2 : DecTableHeader) (hp2 : JuliaLean.base.pointer.ByteHeap)
                    (g2 : BatchDecGood x pad neg tail balance objects t2) :
                    BatchDecResult x pad neg (fun _ after => BatchDecGood x pad neg tail balance objects after)
                      ((match converted with
                        | .inl byte => formattingNativeWrite pointer byte index
                        | .inr _ => throw (JuliaLean.base.io.Error.foreignError "TypeError" "pointerset UInt8"))
                        (((w2, t2), h2), hp2)) := by
                  cases converted with
                  | inl byte =>
                      exact batchDec_nativeWrite x pad neg tail balance objects pointer byte index w2 h2 hp2 t2 g2
                  | inr wrong =>
                      exact batchDec_throw x pad neg tail balance objects w2 h2 hp2 t2 g2 balanced
                        _ (Or.inr (Or.inr (Or.inr rfl)))
                cases index with
                | inl index =>
                  dsimp only
                  rw [convert_self index, batchDec_lift_bind]
                  exact finish index w1 t1 h1 hp1 g1
                | inr index =>
                  dsimp only
                  apply batchDec_bind x pad neg _ _ _
                    (fun _ after => BatchDecGood x pad neg tail balance objects after) _
                  · exact batchDec_nativeIndex x pad neg tail balance objects ops (.inr index) w1 h1 hp1 t1 g1 balanced
                  · exact finish

private theorem batchDec_pointer {W V Iter State : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (ops : DecOps W V Iter State)
    (value : FormattingStringValue V)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg tail balance objects trace)
    (balanced : tail = true → balance = 0) :
    BatchDecResult x pad neg (fun _ after => BatchDecGood x pad neg tail balance objects after)
      (formattingPointer (observeDecOps ops).formatting value (((world, trace), header), heap)) := by
  cases value with
  | string value => exact good
  | other value =>
      simp only [formattingPointer, observeDecOps]
      batch_dec_neutral good balanced

local macro "batch_dec_unframe " core:term : tactic =>
  `(tactic| (
    have unframeCore := $core
    rcases unframeCore with
      ⟨head, digits, tailCount, firstInputs, finalInputs, firstCount, finalCount,
        oftypeCount, rem32Count, strings, pairBalance, legal⟩
    have literalChunk := fun value divisor result member =>
      legal (.chunk value divisor result) member
    have literalHundred := fun value divisor result member =>
      legal (.hundred value divisor result) member
    have literalFirst := fun value index result member =>
      legal (.first value index result) member
    have literalFinal := fun value index state result member =>
      legal (.final value index state result) member
    have literalOuter := fun literal result member =>
      legal (.condition .outer literal result) member
    have literalWide := fun literal result member =>
      legal (.condition .wide literal result) member
    have literalPair := fun literal result member =>
      legal (.condition .pair literal result) member
    have literalLast := fun literal result member =>
      legal (.condition .final literal result) member
    have literalOne := fun one result member =>
      legal (.indexExpr one result) member))

private theorem batchDec_before_nil {V Iter State : Type} :
    decBeforeTail ([] : BatchDecTrace V Iter State) = [] := rfl


local macro "batch_dec_statistics" : tactic =>
  `(tactic| (
    simp_all only [DecTraceInvariant, BatchDecLegal, decEventCount,
      batchDec_before_concat, batchDec_before_cons, batchDecTailEvent,
      batchDec_before_nil,
      Bool.false_eq_true, ite_false, ite_true, Nat.one_ne_zero,
      Int.natCast_add, List.append_nil, List.filterMap_append, List.filterMap_cons,
      List.filterMap_nil, List.length_append, List.length_cons, List.length_nil,
      List.take_append_of_le_length, List.take_append_length, List.take_length_add_append,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      reduceCtorEq, Option.some.injEq, or_imp, forall_and,
      DecEvent.chunk.injEq, DecEvent.hundred.injEq, DecEvent.first.injEq, DecEvent.final.injEq,
      and_imp, forall_eq, forall_eq', true_implies,
      decFirstInputs, decDivremResults, decFinalInputs, decFirstStates, decStrings,
      Nat.add_zero, Nat.zero_add, Nat.le_refl, Nat.zero_le, Nat.le_add_right, true_and,
      List.nil_append, List.take_length, List.take_zero, List.take_nil,
      List.take_succ_cons, false_implies, and_true, implies_true,
      batchDec_one, batchDec_two, batchDec_hundred, batchDec_billion,
      batchDec_nine, batchDec_maximum]
    <;> (repeat' first | assumption | constructor | omega)))

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private theorem batchDec_hundred_core {V Iter State : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (trace : BatchDecTrace V Iter State)
    (core : BatchDecCore x pad neg tail balance objects trace)
    (value first second : V) (pair : Iter) (state : State) :
    BatchDecCore x pad neg tail (balance + if tail then 0 else 1) objects
      (trace ++ [.hundred value (JuliaLean.base.int.lit .u8 100) (.ok pair),
        .first pair (JuliaLean.base.int.lit .i64 1) (.ok (first, state)),
        .final pair (JuliaLean.base.int.lit .i64 2) state (.ok second)]) := by
  have head := batchDec_head_append x pad trace
    [.hundred value (JuliaLean.base.int.lit .u8 100) (.ok pair),
      .first pair (JuliaLean.base.int.lit .i64 1) (.ok (first, state)),
      .final pair (JuliaLean.base.int.lit .i64 2) state (.ok second)] core.head
  have early : tail = false → decBeforeTail trace = trace := by
    intro h
    apply batchDec_before_zero
    simpa only [h, Bool.false_eq_true, ite_false] using core.tailCount
  batch_dec_unframe core
  cases tail <;> constructor <;> batch_dec_statistics

private theorem batchDec_hundred_fail {V Iter State : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (trace : BatchDecTrace V Iter State)
    (core : BatchDecCore x pad neg tail balance objects trace)
    (balanced : tail = true → balance = 0)
    (value : V) (error : JuliaLean.base.io.Error) :
    DecTraceInvariant x pad neg
      (trace ++ [.hundred value (JuliaLean.base.int.lit .u8 100) (.error error)]) := by
  have head := batchDec_head_append x pad trace
    [.hundred value (JuliaLean.base.int.lit .u8 100) (.error error)] core.head
  have early : tail = false → decBeforeTail trace = trace := by
    intro h
    apply batchDec_before_zero
    simpa only [h, Bool.false_eq_true, ite_false] using core.tailCount
  batch_dec_unframe core
  cases tail <;> batch_dec_statistics

private theorem batchDec_hundred_firstFail {V Iter State : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (trace : BatchDecTrace V Iter State)
    (core : BatchDecCore x pad neg tail balance objects trace)
    (balanced : tail = true → balance = 0)
    (value : V) (pair : Iter) (error : JuliaLean.base.io.Error) :
    DecTraceInvariant x pad neg
      (trace ++ [.hundred value (JuliaLean.base.int.lit .u8 100) (.ok pair),
        .first pair (JuliaLean.base.int.lit .i64 1) (.error error)]) := by
  have head := batchDec_head_append x pad trace
    [.hundred value (JuliaLean.base.int.lit .u8 100) (.ok pair),
      .first pair (JuliaLean.base.int.lit .i64 1) (.error error)] core.head
  have early : tail = false → decBeforeTail trace = trace := by
    intro h
    apply batchDec_before_zero
    simpa only [h, Bool.false_eq_true, ite_false] using core.tailCount
  batch_dec_unframe core
  cases tail <;> batch_dec_statistics

private theorem batchDec_hundred_finalFail {V Iter State : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (trace : BatchDecTrace V Iter State)
    (core : BatchDecCore x pad neg tail balance objects trace)
    (balanced : tail = true → balance = 0)
    (value first : V) (pair : Iter) (state : State) (error : JuliaLean.base.io.Error) :
    DecTraceInvariant x pad neg
      (trace ++ [.hundred value (JuliaLean.base.int.lit .u8 100) (.ok pair),
        .first pair (JuliaLean.base.int.lit .i64 1) (.ok (first, state)),
        .final pair (JuliaLean.base.int.lit .i64 2) state (.error error)]) := by
  have head := batchDec_head_append x pad trace
    [.hundred value (JuliaLean.base.int.lit .u8 100) (.ok pair),
      .first pair (JuliaLean.base.int.lit .i64 1) (.ok (first, state)),
      .final pair (JuliaLean.base.int.lit .i64 2) state (.error error)] core.head
  have early : tail = false → decBeforeTail trace = trace := by
    intro h
    apply batchDec_before_zero
    simpa only [h, Bool.false_eq_true, ite_false] using core.tailCount
  batch_dec_unframe core
  cases tail <;> batch_dec_statistics

private def batchDecHundred {W V Iter State : Type}
    (ops : DecOps W V Iter State) (value : V) : JuliaLean.base.io.M (DecWorld W) (V × V) := do
  let pair ← ops.divrem100 value (JuliaLean.base.int.lit .u8 100)
  decDestructure ops pair

private theorem batchDec_hundredBlock {W V Iter State : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (ops : DecOps W V Iter State) (value : V)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg tail balance objects trace)
    (balanced : tail = true → balance = 0) :
    BatchDecResult x pad neg
      (fun _ after => BatchDecGood x pad neg tail (balance + if tail then 0 else 1) objects after)
      (batchDecHundred (observeDecOps ops) value (((world, trace), header), heap)) := by
  simp only [batchDecHundred, decDestructure, observeDecOps]
  apply batchDec_record_bind
  · trivial
  · intro error w1 h1 hp1
    exact ⟨batchDec_hundred_fail x pad neg tail balance objects trace good.1 balanced value error,
      batchDec_observed_error trace _ error good.2 rfl⟩
  · intro pair w1 h1 hp1
    apply batchDec_record_bind
    · trivial
    · intro error w2 h2 hp2
      refine ⟨?_, ?_⟩
      · simpa only [List.append_assoc, List.singleton_append] using
          batchDec_hundred_firstFail x pad neg tail balance objects trace good.1 balanced value pair error
      · apply batchDec_observed_error
        · simp [List.filterMap_append, good.2, decEventError]
        · rfl
    · rintro ⟨first, state⟩ w2 h2 hp2
      apply batchDec_record_bind
      · trivial
      · intro error w3 h3 hp3
        refine ⟨?_, ?_⟩
        · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            batchDec_hundred_finalFail x pad neg tail balance objects trace good.1 balanced
              value first pair state error
        · apply batchDec_observed_error
          · simp [List.filterMap_append, good.2, decEventError]
          · rfl
      · intro second w3 h3 hp3
        refine ⟨?_, ?_⟩
        · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            batchDec_hundred_core x pad neg tail balance objects trace good.1 value first second pair state
        · simp [List.filterMap_append, good.2, decEventError]

private theorem batchDec_chunk_fail {V Iter State : Type}
    (x : V) (pad : JInt64) (neg : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (trace : BatchDecTrace V Iter State)
    (core : BatchDecCore x pad neg false balance objects trace)
    (value : V) (error : JuliaLean.base.io.Error) :
    DecTraceInvariant x pad neg (trace ++ [.chunk value (JuliaLean.base.int.lit .u32 1000000000) (.error error)]) := by
  have head := batchDec_head_append x pad trace [.chunk value (JuliaLean.base.int.lit .u32 1000000000) (.error error)] core.head
  have early := batchDec_before_zero trace core.tailCount
  batch_dec_unframe core
  batch_dec_statistics

private theorem batchDec_chunk_firstFail {V Iter State : Type}
    (x : V) (pad : JInt64) (neg : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (trace : BatchDecTrace V Iter State)
    (core : BatchDecCore x pad neg false balance objects trace)
    (value : V) (pair : Iter) (error : JuliaLean.base.io.Error) :
    DecTraceInvariant x pad neg (trace ++ [.chunk value (JuliaLean.base.int.lit .u32 1000000000) (.ok pair),
        .first pair (JuliaLean.base.int.lit .i64 1) (.error error)]) := by
  have head := batchDec_head_append x pad trace [.chunk value (JuliaLean.base.int.lit .u32 1000000000) (.ok pair),
        .first pair (JuliaLean.base.int.lit .i64 1) (.error error)] core.head
  have early := batchDec_before_zero trace core.tailCount
  batch_dec_unframe core
  batch_dec_statistics

private theorem batchDec_chunk_finalFail {V Iter State : Type}
    (x : V) (pad : JInt64) (neg : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (trace : BatchDecTrace V Iter State)
    (core : BatchDecCore x pad neg false balance objects trace)
    (value first : V) (pair : Iter) (state : State) (error : JuliaLean.base.io.Error) :
    DecTraceInvariant x pad neg (trace ++ [.chunk value (JuliaLean.base.int.lit .u32 1000000000) (.ok pair),
        .first pair (JuliaLean.base.int.lit .i64 1) (.ok (first, state)),
        .final pair (JuliaLean.base.int.lit .i64 2) state (.error error)]) := by
  have head := batchDec_head_append x pad trace [.chunk value (JuliaLean.base.int.lit .u32 1000000000) (.ok pair),
        .first pair (JuliaLean.base.int.lit .i64 1) (.ok (first, state)),
        .final pair (JuliaLean.base.int.lit .i64 2) state (.error error)] core.head
  have early := batchDec_before_zero trace core.tailCount
  batch_dec_unframe core
  batch_dec_statistics

private theorem batchDec_chunk_oftypeFail {V Iter State : Type}
    (x : V) (pad : JInt64) (neg : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (trace : BatchDecTrace V Iter State)
    (core : BatchDecCore x pad neg false balance objects trace)
    (value first second : V) (pair : Iter) (state : State) (error : JuliaLean.base.io.Error) :
    DecTraceInvariant x pad neg (trace ++ [.chunk value (JuliaLean.base.int.lit .u32 1000000000) (.ok pair),
        .first pair (JuliaLean.base.int.lit .i64 1) (.ok (first, state)),
        .final pair (JuliaLean.base.int.lit .i64 2) state (.ok second),
        .oftype value first (.error error)]) := by
  have head := batchDec_head_append x pad trace [.chunk value (JuliaLean.base.int.lit .u32 1000000000) (.ok pair),
        .first pair (JuliaLean.base.int.lit .i64 1) (.ok (first, state)),
        .final pair (JuliaLean.base.int.lit .i64 2) state (.ok second),
        .oftype value first (.error error)] core.head
  have early := batchDec_before_zero trace core.tailCount
  batch_dec_unframe core
  batch_dec_statistics

private theorem batchDec_chunk_rem32Fail {V Iter State : Type}
    (x : V) (pad : JInt64) (neg : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (trace : BatchDecTrace V Iter State)
    (core : BatchDecCore x pad neg false balance objects trace)
    (value first second converted : V) (pair : Iter) (state : State) (error : JuliaLean.base.io.Error) :
    DecTraceInvariant x pad neg (trace ++ [.chunk value (JuliaLean.base.int.lit .u32 1000000000) (.ok pair),
        .first pair (JuliaLean.base.int.lit .i64 1) (.ok (first, state)),
        .final pair (JuliaLean.base.int.lit .i64 2) state (.ok second),
        .oftype value first (.ok converted),
        .rem32 second (.error error)]) := by
  have head := batchDec_head_append x pad trace [.chunk value (JuliaLean.base.int.lit .u32 1000000000) (.ok pair),
        .first pair (JuliaLean.base.int.lit .i64 1) (.ok (first, state)),
        .final pair (JuliaLean.base.int.lit .i64 2) state (.ok second),
        .oftype value first (.ok converted),
        .rem32 second (.error error)] core.head
  have early := batchDec_before_zero trace core.tailCount
  batch_dec_unframe core
  batch_dec_statistics

private theorem batchDec_chunk_core {V Iter State : Type}
    (x : V) (pad : JInt64) (neg : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (trace : BatchDecTrace V Iter State)
    (core : BatchDecCore x pad neg false balance objects trace)
    (value first second converted narrowed : V) (pair : Iter) (state : State) :
    BatchDecCore x pad neg false (balance - 4) objects (trace ++ [.chunk value (JuliaLean.base.int.lit .u32 1000000000) (.ok pair),
        .first pair (JuliaLean.base.int.lit .i64 1) (.ok (first, state)),
        .final pair (JuliaLean.base.int.lit .i64 2) state (.ok second),
        .oftype value first (.ok converted),
        .rem32 second (.ok narrowed)]) := by
  have head := batchDec_head_append x pad trace [.chunk value (JuliaLean.base.int.lit .u32 1000000000) (.ok pair),
        .first pair (JuliaLean.base.int.lit .i64 1) (.ok (first, state)),
        .final pair (JuliaLean.base.int.lit .i64 2) state (.ok second),
        .oftype value first (.ok converted),
        .rem32 second (.ok narrowed)] core.head
  have early := batchDec_before_zero trace core.tailCount
  batch_dec_unframe core
  constructor <;> batch_dec_statistics

local macro "batch_dec_record_failure " good:term " using " proof:term : tactic =>
  `(tactic| (
    refine ⟨?_, ?_⟩
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using $proof
    · apply batchDec_observed_error
      · simp [List.filterMap_append, ($good).2, decEventError]
      · rfl))

private def batchDecChunk {W V Iter State : Type}
    (ops : DecOps W V Iter State) (value : V) : JuliaLean.base.io.M (DecWorld W) (V × V) := do
  let pair ← ops.divremChunk value (JuliaLean.base.int.lit .u32 1000000000)
  let (first, second) ← decDestructure ops pair
  let converted ← ops.oftype value first
  let narrowed ← ops.rem32 second
  pure (converted, narrowed)

private theorem batchDec_chunkBlock {W V Iter State : Type}
    (x : V) (pad : JInt64) (neg : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (ops : DecOps W V Iter State) (value : V)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg false balance objects trace) :
    BatchDecResult x pad neg
      (fun _ after => BatchDecGood x pad neg false (balance - 4) objects after)
      (batchDecChunk (observeDecOps ops) value (((world, trace), header), heap)) := by
  simp only [batchDecChunk, decDestructure, observeDecOps, batchDec_bind_assoc, batchDec_pure_bind]
  apply batchDec_record_bind
  · trivial
  · intro error w1 h1 hp1
    batch_dec_record_failure good using
      (batchDec_chunk_fail x pad neg balance objects trace good.1 value error)
  · intro pair w1 h1 hp1
    apply batchDec_record_bind
    · trivial
    · intro error w2 h2 hp2
      batch_dec_record_failure good using
        (batchDec_chunk_firstFail x pad neg balance objects trace good.1 value pair error)
    · rintro ⟨first, state⟩ w2 h2 hp2
      apply batchDec_record_bind
      · trivial
      · intro error w3 h3 hp3
        batch_dec_record_failure good using
          (batchDec_chunk_finalFail x pad neg balance objects trace good.1 value first pair state error)
      · intro second w3 h3 hp3
        apply batchDec_record_bind
        · trivial
        · intro error w4 h4 hp4
          batch_dec_record_failure good using
            (batchDec_chunk_oftypeFail x pad neg balance objects trace good.1
              value first second pair state error)
        · intro converted w4 h4 hp4
          apply batchDec_record_bind
          · trivial
          · intro error w5 h5 hp5
            batch_dec_record_failure good using
              (batchDec_chunk_rem32Fail x pad neg balance objects trace good.1
                value first second converted pair state error)
          · intro narrowed w5 h5 hp5
            refine ⟨?_, ?_⟩
            · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                batchDec_chunk_core x pad neg balance objects trace good.1
                  value first second converted narrowed pair state
            · simp [List.filterMap_append, good.2, decEventError]

private def batchDecPairRound {W V Iter State : Type}
    (ops : DecOps W V Iter State) (pointer : FormattingPointer V) (index : V)
    (value : V) (j : JInt64) : JuliaLean.base.io.M (DecWorld W) V := do
  let (q, s) ← batchDecHundred ops value
  let pair ← decGetPair ops s
  let high ← decPairHigh ops pair
  let twice := JuliaLean.base.int.mulSame (JuliaLean.base.int.lit .i64 2) j
  let indexHigh ← ops.formatting.subNative index twice
  decStore ops pointer high (.inr indexHigh)
  let low ← decPairLow ops pair
  let indexLow ← ops.formatting.subNative index twice
  let indexLow ← ops.formatting.subNative indexLow (JuliaLean.base.int.lit .i64 1)
  decStore ops pointer low (.inr indexLow)
  pure q

private theorem batchDec_pairRound {W V Iter State : Type}
    (x : V) (pad : JInt64) (neg : Bool) (balance : Int)
    (objects : List (FormattingStringValue V)) (ops : DecOps W V Iter State)
    (pointer : FormattingPointer V) (index value : V) (j : JInt64)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg false balance objects trace) :
    BatchDecResult x pad neg
      (fun _ after => BatchDecGood x pad neg false (balance + 1) objects after)
      (batchDecPairRound (observeDecOps ops) pointer index value j
        (((world, trace), header), heap)) := by
  have balanced : (false : Bool) = true → balance + 1 = 0 := by intro h; cases h
  unfold batchDecPairRound
  refine batchDec_bind x pad neg _ _ _
    (fun _ after => BatchDecGood x pad neg false (balance + 1) objects after) _ ?_ ?_
  · simpa using batchDec_hundredBlock x pad neg false balance objects ops value
      world header heap trace good (by intro h; cases h)
  · rintro ⟨q, s⟩ w1 t1 h1 hp1 g1
    refine batchDec_bind x pad neg _ _ _
      (fun _ after => BatchDecGood x pad neg false (balance + 1) objects after) _ ?_ ?_
    · exact batchDec_getPair x pad neg false (balance + 1) objects ops s w1 h1 hp1 t1 g1 balanced
    · intro pair w2 t2 h2 hp2 g2
      refine batchDec_bind x pad neg _ _ _
        (fun _ after => BatchDecGood x pad neg false (balance + 1) objects after) _ ?_ ?_
      · exact batchDec_pairHigh x pad neg false (balance + 1) objects ops pair w2 h2 hp2 t2 g2 balanced
      · intro high w3 t3 h3 hp3 g3
        refine batchDec_bind x pad neg _ _ _
          (fun _ after => BatchDecGood x pad neg false (balance + 1) objects after) _ ?_ ?_
        · simp only [observeDecOps]; batch_dec_neutral g3 balanced
        · intro indexHigh w4 t4 h4 hp4 g4
          refine batchDec_bind x pad neg _ _ _
            (fun _ after => BatchDecGood x pad neg false (balance + 1) objects after) _ ?_ ?_
          · exact batchDec_store x pad neg false (balance + 1) objects ops pointer high (.inr indexHigh)
              w4 h4 hp4 t4 g4 balanced
          · intro unit w5 t5 h5 hp5 g5
            refine batchDec_bind x pad neg _ _ _
              (fun _ after => BatchDecGood x pad neg false (balance + 1) objects after) _ ?_ ?_
            · exact batchDec_pairLow x pad neg false (balance + 1) objects ops pair w5 h5 hp5 t5 g5 balanced
            · intro low w6 t6 h6 hp6 g6
              refine batchDec_bind x pad neg _ _ _
                (fun _ after => BatchDecGood x pad neg false (balance + 1) objects after) _ ?_ ?_
              · simp only [observeDecOps]; batch_dec_neutral g6 balanced
              · intro indexLow w7 t7 h7 hp7 g7
                refine batchDec_bind x pad neg _ _ _
                  (fun _ after => BatchDecGood x pad neg false (balance + 1) objects after) _ ?_ ?_
                · simp only [observeDecOps]; batch_dec_neutral g7 balanced
                · intro indexLow w8 t8 h8 hp8 g8
                  refine batchDec_bind x pad neg _ _ _
                    (fun _ after => BatchDecGood x pad neg false (balance + 1) objects after) _ ?_ ?_
                  · exact batchDec_store x pad neg false (balance + 1) objects ops pointer low (.inr indexLow)
                      w8 h8 hp8 t8 g8 balanced
                  · intro unit w9 t9 h9 hp9 g9
                    exact g9

private theorem batchDec_pairFold {W V Iter State : Type}
    (x : V) (pad : JInt64) (neg : Bool)
    (objects : List (FormattingStringValue V)) (ops : DecOps W V Iter State)
    (pointer : FormattingPointer V) (index : V) (count first : Nat) :
    ∀ (balance : Int) (value : V) (world : W) (header : DecTableHeader)
      (heap : JuliaLean.base.pointer.ByteHeap) (trace : BatchDecTrace V Iter State),
      BatchDecGood x pad neg false balance objects trace →
      BatchDecResult x pad neg
        (fun _ after => BatchDecGood x pad neg false (balance + (count : Int)) objects after)
        (batchSmallRange_fold (batchDecPairRound (observeDecOps ops) pointer index) count first value
          (((world, trace), header), heap)) := by
  induction count generalizing first with
  | zero =>
      intro balance value world header heap trace good
      simpa only [batchSmallRange_fold, io_pure, BatchDecResult, Int.natCast_zero, Int.add_zero] using good
  | succ count ih =>
      intro balance value world header heap trace good
      simp only [batchSmallRange_fold]
      refine batchDec_bind x pad neg _ _ _
        (fun _ after => BatchDecGood x pad neg false (balance + 1) objects after) _ ?_ ?_
      · exact batchDec_pairRound x pad neg balance objects ops pointer index value
          (JuliaLean.base.int.lit .i64 (first : Int)) world header heap trace good
      · intro value w1 t1 h1 hp1 g1
        have run := ih (first + 1) (balance + 1) value w1 h1 hp1 t1 g1
        have same : balance + 1 + (count : Int) = balance + ((count + 1 : Nat) : Int) := by omega
        simpa only [same] using run

private theorem batchDec_fourRounds {W V Iter State : Type}
    (x : V) (pad : JInt64) (neg : Bool)
    (objects : List (FormattingStringValue V)) (ops : DecOps W V Iter State)
    (pointer : FormattingPointer V) (index value : V)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg false (-4) objects trace) :
    BatchDecResult x pad neg
      (fun _ after => BatchDecGood x pad neg false 0 objects after)
      (formattingForNativeRange (JuliaLean.base.int.lit .i64 0) (JuliaLean.base.int.lit .i64 3)
        (batchDecPairRound (observeDecOps ops) pointer index) value
        (((world, trace), header), heap)) := by
  rw [batchSmallRange_zeroToThree]
  simpa only [show (-4 : Int) + (4 : Nat) = 0 from rfl] using
    batchDec_pairFold x pad neg objects ops pointer index 4 0 (-4) value world header heap trace good

private theorem batchDec_loop {W V Iter State A S : Type}
    (x : V) (pad : JInt64) (neg tail : Bool) (balance : Int)
    (objects : List (FormattingStringValue V))
    (step : S → JuliaLean.base.io.M (DecWorld (W × BatchDecTrace V Iter State)) (Sum A S))
    (preserves : ∀ state world header heap trace,
      BatchDecGood x pad neg tail balance objects trace →
      BatchDecResult x pad neg
        (fun _ after => BatchDecGood x pad neg tail balance objects after)
        (step state (((world, trace), header), heap)))
    (state : S) (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg tail balance objects trace) :
    BatchDecResult x pad neg
      (fun _ after => BatchDecGood x pad neg tail balance objects after)
      (JuliaLean.base.io.whileLoop step state (((world, trace), header), heap)) := by
  cases run : JuliaLean.base.io.whileLoop step state (((world, trace), header), heap) with
  | none => trivial
  | some result =>
      apply ioWhileLoop_invariant step
        (fun _ w => BatchDecGood x pad neg tail balance objects w.1.1.2)
        (fun result => BatchDecResult x pad neg
          (fun _ after => BatchDecGood x pad neg tail balance objects after) (some result))
        ?_ state (((world, trace), header), heap) result run good
      intro state w hgood
      rcases w with ⟨⟨⟨world, trace⟩, header⟩, heap⟩
      have law := preserves state world header heap trace hgood
      cases run : step state (((world, trace), header), heap) with
      | none => trivial
      | some result =>
          rw [run] at law
          cases result with
          | error error => exact law
          | ok value =>
              rcases value with ⟨value, after⟩
              cases value <;> exact law

private def batchDecWideStep {W V Iter State : Type}
    (ops : DecOps W V Iter State) (pointer : FormattingPointer V) (state : V × V) :
    JuliaLean.base.io.M (DecWorld W) (Sum (V × V) (V × V)) := do
  let (value, index) := state
  if ← ops.greaterNative index (JuliaLean.base.int.lit .i64 9) then
    if ← ops.greaterUInt value (JuliaLean.base.int.lit .u64 (IntTy.max .u64)) then
      let (value, narrowed) ← batchDecChunk ops value
      let narrowed ← formattingForNativeRange
        (JuliaLean.base.int.lit .i64 0) (JuliaLean.base.int.lit .i64 3)
        (batchDecPairRound ops pointer index) narrowed
      let byte ← decAscii ops narrowed
      let destination ← ops.formatting.subNative index (JuliaLean.base.int.lit .i64 8)
      decStore ops pointer byte (.inr destination)
      let index ← ops.formatting.subNative index (JuliaLean.base.int.lit .i64 9)
      pure (.inr (value, index))
    else pure (.inl (value, index))
  else pure (.inl (value, index))

private theorem batchDec_wideStep {W V Iter State : Type}
    (x : V) (pad : JInt64) (neg : Bool)
    (objects : List (FormattingStringValue V)) (ops : DecOps W V Iter State)
    (pointer : FormattingPointer V) (state : V × V)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg false 0 objects trace) :
    BatchDecResult x pad neg (fun _ after => BatchDecGood x pad neg false 0 objects after)
      (batchDecWideStep (observeDecOps ops) pointer state (((world, trace), header), heap)) := by
  have balanced : (false : Bool) = true → (0 : Int) = 0 := by intro _; rfl
  rcases state with ⟨value, index⟩
  simp only [batchDecWideStep]
  refine batchDec_bind x pad neg _ _ _
    (fun _ after => BatchDecGood x pad neg false 0 objects after) _ ?_ ?_
  · simp only [observeDecOps]; batch_dec_neutral good balanced
  · intro outer w1 t1 h1 hp1 g1
    cases outer with
    | false => exact g1
    | true =>
        refine batchDec_bind x pad neg _ _ _
          (fun _ after => BatchDecGood x pad neg false 0 objects after) _ ?_ ?_
        · simp only [observeDecOps]; batch_dec_neutral g1 balanced
        · intro wide w2 t2 h2 hp2 g2
          cases wide with
          | false => exact g2
          | true =>
              refine batchDec_bind x pad neg _ _ _
                (fun _ after => BatchDecGood x pad neg false (-4) objects after) _ ?_ ?_
              · exact batchDec_chunkBlock x pad neg 0 objects ops value w2 h2 hp2 t2 g2
              · rintro ⟨value, narrowed⟩ w3 t3 h3 hp3 g3
                refine batchDec_bind x pad neg _ _ _
                  (fun _ after => BatchDecGood x pad neg false 0 objects after) _ ?_ ?_
                · exact batchDec_fourRounds x pad neg objects ops pointer index narrowed w3 h3 hp3 t3 g3
                · intro narrowed w4 t4 h4 hp4 g4
                  refine batchDec_bind x pad neg _ _ _
                    (fun _ after => BatchDecGood x pad neg false 0 objects after) _ ?_ ?_
                  · exact batchDec_ascii x pad neg false 0 objects ops narrowed w4 h4 hp4 t4 g4 balanced
                  · intro byte w5 t5 h5 hp5 g5
                    refine batchDec_bind x pad neg _ _ _
                      (fun _ after => BatchDecGood x pad neg false 0 objects after) _ ?_ ?_
                    · simp only [observeDecOps]; batch_dec_neutral g5 balanced
                    · intro destination w6 t6 h6 hp6 g6
                      refine batchDec_bind x pad neg _ _ _
                        (fun _ after => BatchDecGood x pad neg false 0 objects after) _ ?_ ?_
                      · exact batchDec_store x pad neg false 0 objects ops pointer byte (.inr destination)
                          w6 h6 hp6 t6 g6 balanced
                      · intro unit w7 t7 h7 hp7 g7
                        refine batchDec_bind x pad neg _ _ _
                          (fun _ after => BatchDecGood x pad neg false 0 objects after) _ ?_ ?_
                        · simp only [observeDecOps]; batch_dec_neutral g7 balanced
                        · intro index w8 t8 h8 hp8 g8
                          exact g8

private def batchDecTailStep {W V Iter State : Type}
    (ops : DecOps W V Iter State) (pointer : FormattingPointer V) (state : V × V) :
    JuliaLean.base.io.M (DecWorld W) (Sum (V × V) (V × V)) := do
  let (value, index) := state
  if ← ops.formatting.greaterEqual index (JuliaLean.base.int.lit .i64 2) then
    let (value, remainder) ← batchDecHundred ops value
    let pair ← decGetPair ops remainder
    let high ← decPairHigh ops pair
    decStore ops pointer high (.inr index)
    let low ← decPairLow ops pair
    let destination ← ops.formatting.subNative index (JuliaLean.base.int.lit .i64 1)
    decStore ops pointer low (.inr destination)
    let index ← ops.formatting.subNative index (JuliaLean.base.int.lit .i64 2)
    pure (.inr (value, index))
  else pure (.inl (value, index))

private theorem batchDec_tailStep {W V Iter State : Type}
    (x : V) (pad : JInt64) (neg : Bool)
    (objects : List (FormattingStringValue V)) (ops : DecOps W V Iter State)
    (pointer : FormattingPointer V) (state : V × V)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg true 0 objects trace) :
    BatchDecResult x pad neg (fun _ after => BatchDecGood x pad neg true 0 objects after)
      (batchDecTailStep (observeDecOps ops) pointer state (((world, trace), header), heap)) := by
  have balanced : (true : Bool) = true → (0 : Int) = 0 := by intro _; rfl
  rcases state with ⟨value, index⟩
  simp only [batchDecTailStep]
  refine batchDec_bind x pad neg _ _ _
    (fun _ after => BatchDecGood x pad neg true 0 objects after) _ ?_ ?_
  · simp only [observeDecOps]; batch_dec_neutral good balanced
  · intro condition w1 t1 h1 hp1 g1
    cases condition with
    | false => exact g1
    | true =>
        refine batchDec_bind x pad neg _ _ _
          (fun _ after => BatchDecGood x pad neg true 0 objects after) _ ?_ ?_
        · simpa using batchDec_hundredBlock x pad neg true 0 objects ops value w1 h1 hp1 t1 g1 balanced
        · rintro ⟨value, remainder⟩ w2 t2 h2 hp2 g2
          refine batchDec_bind x pad neg _ _ _
            (fun _ after => BatchDecGood x pad neg true 0 objects after) _ ?_ ?_
          · exact batchDec_getPair x pad neg true 0 objects ops remainder w2 h2 hp2 t2 g2 balanced
          · intro pair w3 t3 h3 hp3 g3
            refine batchDec_bind x pad neg _ _ _
              (fun _ after => BatchDecGood x pad neg true 0 objects after) _ ?_ ?_
            · exact batchDec_pairHigh x pad neg true 0 objects ops pair w3 h3 hp3 t3 g3 balanced
            · intro high w4 t4 h4 hp4 g4
              refine batchDec_bind x pad neg _ _ _
                (fun _ after => BatchDecGood x pad neg true 0 objects after) _ ?_ ?_
              · exact batchDec_store x pad neg true 0 objects ops pointer high (.inr index)
                  w4 h4 hp4 t4 g4 balanced
              · intro unit w5 t5 h5 hp5 g5
                refine batchDec_bind x pad neg _ _ _
                  (fun _ after => BatchDecGood x pad neg true 0 objects after) _ ?_ ?_
                · exact batchDec_pairLow x pad neg true 0 objects ops pair w5 h5 hp5 t5 g5 balanced
                · intro low w6 t6 h6 hp6 g6
                  refine batchDec_bind x pad neg _ _ _
                    (fun _ after => BatchDecGood x pad neg true 0 objects after) _ ?_ ?_
                  · simp only [observeDecOps]; batch_dec_neutral g6 balanced
                  · intro destination w7 t7 h7 hp7 g7
                    refine batchDec_bind x pad neg _ _ _
                      (fun _ after => BatchDecGood x pad neg true 0 objects after) _ ?_ ?_
                    · exact batchDec_store x pad neg true 0 objects ops pointer low (.inr destination)
                        w7 h7 hp7 t7 g7 balanced
                    · intro unit w8 t8 h8 hp8 g8
                      refine batchDec_bind x pad neg _ _ _
                        (fun _ after => BatchDecGood x pad neg true 0 objects after) _ ?_ ?_
                      · simp only [observeDecOps]; batch_dec_neutral g8 balanced
                      · intro index w9 t9 h9 hp9 g9
                        exact g9

private theorem batchDec_tail_core {V Iter State : Type}
    (x : V) (pad : JInt64) (neg : Bool)
    (objects : List (FormattingStringValue V)) (trace : BatchDecTrace V Iter State)
    (core : BatchDecCore x pad neg false 0 objects trace)
    (value : V) (result : Except JuliaLean.base.io.Error V) :
    BatchDecCore x pad neg true 0 objects (trace ++ [.rem64 value result]) := by
  have head := batchDec_head_append x pad trace [.rem64 value result] core.head
  have early := batchDec_before_zero trace core.tailCount
  batch_dec_unframe core
  constructor <;> batch_dec_statistics

private theorem batchDec_enterTail {W V Iter State : Type}
    (x : V) (pad : JInt64) (neg : Bool)
    (objects : List (FormattingStringValue V)) (ops : DecOps W V Iter State) (value : V)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg false 0 objects trace) :
    BatchDecResult x pad neg (fun _ after => BatchDecGood x pad neg true 0 objects after)
      ((observeDecOps ops).rem64 value (((world, trace), header), heap)) := by
  simp only [observeDecOps, recordDecCall, recordCall]
  cases run : ops.rem64 value ((world, header), heap) with
  | none => trivial
  | some result =>
      cases result with
      | error error =>
          rcases error with ⟨error, ⟨afterWorld, afterHeader⟩, afterHeap⟩
          refine ⟨?_, batchDec_observed_error trace _ error good.2 rfl⟩
          exact batchDec_core_invariant x pad neg true 0 objects _
            (batchDec_tail_core x pad neg objects trace good.1 value (.error error)) (by intro _; rfl)
      | ok value =>
          rcases value with ⟨result, ⟨afterWorld, afterHeader⟩, afterHeap⟩
          refine ⟨batchDec_tail_core x pad neg objects trace good.1 value (.ok result), ?_⟩
          simp [List.filterMap_append, good.2, decEventError]

private def batchDecLeading {W V Iter State : Type}
    (ops : DecOps W V Iter State) (pointer : FormattingPointer V)
    (neg : Bool) (state : V × V) : JuliaLean.base.io.M (DecWorld W) Unit := do
  let (value, index) := state
  if ← ops.formatting.greaterBool index neg then
    let rem ← ops.remTen value (JuliaLean.base.int.lit .u8 10)
    let byte ← decAscii ops rem
    decStore ops pointer byte (.inr index)

private theorem batchDec_leading {W V Iter State : Type}
    (x : V) (pad : JInt64) (neg : Bool)
    (objects : List (FormattingStringValue V)) (ops : DecOps W V Iter State)
    (pointer : FormattingPointer V) (state : V × V)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg true 0 objects trace) :
    BatchDecResult x pad neg (fun _ after => BatchDecGood x pad neg true 0 objects after)
      (batchDecLeading (observeDecOps ops) pointer neg state (((world, trace), header), heap)) := by
  have balanced : (true : Bool) = true → (0 : Int) = 0 := by intro _; rfl
  rcases state with ⟨value, index⟩
  simp only [batchDecLeading]
  refine batchDec_bind x pad neg _ _ _
    (fun _ after => BatchDecGood x pad neg true 0 objects after) _ ?_ ?_
  · simp only [observeDecOps]; batch_dec_neutral good balanced
  · intro condition w1 t1 h1 hp1 g1
    cases condition with
    | false => exact g1
    | true =>
        refine batchDec_bind x pad neg _ _ _
          (fun _ after => BatchDecGood x pad neg true 0 objects after) _ ?_ ?_
        · simp only [observeDecOps]; batch_dec_neutral g1 balanced
        · intro rem w2 t2 h2 hp2 g2
          refine batchDec_bind x pad neg _ _ _
            (fun _ after => BatchDecGood x pad neg true 0 objects after) _ ?_ ?_
          · exact batchDec_ascii x pad neg true 0 objects ops rem w2 h2 hp2 t2 g2 balanced
          · intro byte w3 t3 h3 hp3 g3
            exact batchDec_store x pad neg true 0 objects ops pointer byte (.inr index)
              w3 h3 hp3 t3 g3 balanced

private def batchDecFinish {W V Iter State : Type}
    (ops : DecOps W V Iter State) (pointer : FormattingPointer V)
    (str : FormattingStringValue V) (neg : Bool) (state : V × V) :
    JuliaLean.base.io.M (DecWorld W) (FormattingStringValue V) := do
  batchDecLeading ops pointer neg state
  if neg then
    formattingStore ops.formatting pointer (JuliaLean.base.int.lit .u8 45)
      (.inl (JuliaLean.base.int.lit .i64 1))
  pure str

private theorem batchDec_finish {W V Iter State : Type}
    (x : V) (pad : JInt64) (neg : Bool) (str : FormattingStringValue V)
    (ops : DecOps W V Iter State) (pointer : FormattingPointer V) (state : V × V)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg true 0 [str] trace) :
    BatchDecResult x pad neg (fun value after => BatchDecGood x pad neg true 0 [value] after)
      (batchDecFinish (observeDecOps ops) pointer str neg state (((world, trace), header), heap)) := by
  unfold batchDecFinish
  refine batchDec_bind x pad neg _ _ _
    (fun _ after => BatchDecGood x pad neg true 0 [str] after) _ ?_ ?_
  · exact batchDec_leading x pad neg [str] ops pointer state world header heap trace good
  · intro unit w1 t1 h1 hp1 g1
    cases neg with
    | false => exact g1
    | true =>
        refine batchDec_bind x pad true _ _ _
          (fun _ after => BatchDecGood x pad true true 0 [str] after) _ ?_ ?_
        · exact batchDec_byteStore x pad true true 0 [str] ops pointer
            (JuliaLean.base.int.lit .u8 45) (.inl (JuliaLean.base.int.lit .i64 1))
            w1 h1 hp1 t1 g1 (by intro _; rfl)
        · intro unit w2 t2 h2 hp2 g2
          exact g2

private theorem batchDec_initial_core {V Iter State : Type}
    (x : V) (pad : JInt64) (neg : Bool) (result : Except JuliaLean.base.io.Error V) :
    BatchDecCore x pad neg false 0 [] ([.ndigits x pad result] : BatchDecTrace V Iter State) := by
  refine {
    head := ⟨result, rfl⟩
    digits := rfl
    tailCount := rfl
    firstInputs := rfl
    finalInputs := rfl
    firstCount := rfl
    finalCount := rfl
    oftypeCount := rfl
    rem32Count := rfl
    strings := rfl
    pairBalance := rfl
    legal := ?_ }
  intro event member
  have same : event = .ndigits x pad result := by simpa using member
  subst event
  trivial

private def BatchDecAllocation {V Iter State : Type} : DecEvent V Iter State → Prop
  | .allocated _ | .customAllocated _ => True
  | _ => False

private theorem batchDec_allocation_core {V Iter State : Type}
    (x : V) (pad : JInt64) (neg : Bool) (trace : BatchDecTrace V Iter State)
    (core : BatchDecCore x pad neg false 0 [] trace)
    (event : DecEvent V Iter State) (allocation : BatchDecAllocation event) :
    BatchDecCore x pad neg false 0 (decStrings [event]) (trace ++ [event]) := by
  have head := batchDec_head_append x pad trace [event] core.head
  have early := batchDec_before_zero trace core.tailCount
  batch_dec_unframe core
  cases event <;> simp only [BatchDecAllocation] at allocation
  all_goals first
    | contradiction
    | constructor <;> batch_dec_statistics

private theorem batchDec_allocation {W V Iter State A : Type}
    (x : V) (pad : JInt64) (neg : Bool)
    (event : Except JuliaLean.base.io.Error A → DecEvent V Iter State)
    (encode : A → FormattingStringValue V)
    (action : JuliaLean.base.io.M (DecWorld W) A)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg false 0 [] trace)
    (allocation : ∀ result, BatchDecAllocation (event result))
    (success : ∀ value, decStrings [event (.ok value)] = [encode value] ∧
      decEventError (event (.ok value)) = none)
    (failure : ∀ error, decStrings [event (.error error)] = [] ∧
      decEventError (event (.error error)) = some error) :
    BatchDecResult x pad neg
      (fun value after => BatchDecGood x pad neg false 0 [encode value] after)
      (recordDecCall event action (((world, trace), header), heap)) := by
  simp only [recordDecCall, recordCall]
  cases run : action ((world, header), heap) with
  | none => trivial
  | some result =>
      cases result with
      | error error =>
          rcases error with ⟨error, ⟨afterWorld, afterHeader⟩, afterHeap⟩
          have core := batchDec_allocation_core x pad neg trace good.1 (event (.error error)) (allocation _)
          rw [(failure error).1] at core
          exact ⟨batchDec_core_invariant x pad neg false 0 [] _ core (by intro _; rfl),
            batchDec_observed_error trace _ error good.2 (failure error).2⟩
      | ok value =>
          rcases value with ⟨value, ⟨afterWorld, afterHeader⟩, afterHeap⟩
          have core := batchDec_allocation_core x pad neg trace good.1 (event (.ok value)) (allocation _)
          rw [(success value).1] at core
          refine ⟨core, ?_⟩
          simp [List.filterMap_append, good.2, (success value).2]

private theorem batchDec_string {W V Iter State : Type}
    (x : V) (pad : JInt64) (neg : Bool) (ops : DecOps W V Iter State) (length : V)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap)
    (trace : BatchDecTrace V Iter State)
    (good : BatchDecGood x pad neg false 0 [] trace) :
    BatchDecResult x pad neg
      (fun value after => BatchDecGood x pad neg false 0 [value] after)
      (formattingStringN (observeDecOps ops).formatting length (((world, trace), header), heap)) := by
  simp only [formattingStringN, observeDecOps]
  cases route : ops.formatting.stringRoute length with
  | noMethod =>
      simp only [route]
      exact ⟨batchDec_core_invariant x pad neg false 0 [] trace good.1 (by intro _; rfl),
        batchDec_local_error trace _ good.2 (Or.inr (Or.inl rfl))⟩
  | custom =>
      simp only [route]
      apply batchDec_allocation x pad neg _ id _ world header heap trace good
      · intro result; trivial
      · intro value; exact ⟨rfl, rfl⟩
      · intro error; exact ⟨rfl, rfl⟩
  | integer =>
      simp only [route, JuliaLean.base.strings.string.stringN,
        batchDec_bind_assoc, batchDec_pure_bind]
      refine batchDec_bind x pad neg _ _ _
        (fun _ after => BatchDecGood x pad neg false 0 [] after) _ ?_ ?_
      · batch_dec_neutral good (by intro _; rfl)
      · intro size w1 t1 h1 hp1 g1
        refine batchDec_bind x pad neg _ _ _
          (fun value after => BatchDecGood x pad neg false 0 [.string value] after) _ ?_ ?_
        · apply batchDec_allocation x pad neg _ FormattingStringValue.string _ w1 h1 hp1 t1 g1
          · intro result; trivial
          · intro value; exact ⟨rfl, rfl⟩
          · intro error; exact ⟨rfl, rfl⟩
        · intro value w2 t2 h2 hp2 g2
          exact g2

private def batchDecProgram {W V Iter State : Type}
    (ops : DecOps W V Iter State) (x : V) (pad : JInt64) (neg : Bool) :
    JuliaLean.base.io.M (DecWorld W) (FormattingStringValue V) := do
  let digits ← ops.ndigits x pad
  let length ← ops.formatting.addBool neg digits
  let str ← formattingStringN ops.formatting length
  let pointer ← formattingPointer ops.formatting str
  let (value, index) ← JuliaLean.base.io.whileLoop (batchDecWideStep ops pointer) (x, length)
  let value ← ops.rem64 value
  let state ← JuliaLean.base.io.whileLoop (batchDecTailStep ops pointer) (value, index)
  batchDecFinish ops pointer str neg state

private theorem batchDec_program_eq {W V Iter State : Type}
    (ops : DecOps W V Iter State) (x : V) (pad : JInt64) (neg : Bool) :
    decUnsigned ops x pad neg = batchDecProgram ops x pad neg := by
  unfold decUnsigned batchDecProgram batchDecWideStep batchDecChunk batchDecPairRound
    batchDecHundred batchDecTailStep batchDecFinish batchDecLeading decDestructure
  simp only [batchDecHundred, decDestructure, batchDec_bind_assoc, batchDec_bind_ite, batchDec_pure_bind]

private theorem batchDec_program {W V Iter State : Type}
    (ops : DecOps W V Iter State) (x : V) (pad : JInt64) (neg : Bool)
    (world : W) (header : DecTableHeader) (heap : JuliaLean.base.pointer.ByteHeap) :
    BatchDecResult x pad neg
      (fun value after => BatchDecGood x pad neg true 0 [value] after)
      (batchDecProgram (observeDecOps ops) x pad neg (((world, []), header), heap)) := by
  unfold batchDecProgram
  simp only [observeDecOps]
  apply batchDec_record_bind
  · trivial
  · intro error w1 h1 hp1
    exact ⟨batchDec_core_invariant x pad neg false 0 [] _
      (batchDec_initial_core x pad neg (.error error)) (by intro _; rfl),
      batchDec_observed_error [] _ error rfl rfl⟩
  · intro digits w1 h1 hp1
    have g1 : BatchDecGood x pad neg false 0 []
        ([.ndigits x pad (.ok digits)] : BatchDecTrace V Iter State) :=
      ⟨batchDec_initial_core x pad neg (.ok digits), rfl⟩
    refine batchDec_bind x pad neg _ _ _
      (fun _ after => BatchDecGood x pad neg false 0 [] after) _ ?_ ?_
    · batch_dec_neutral g1 (by intro _; rfl)
    · intro length w2 t2 h2 hp2 g2
      refine batchDec_bind x pad neg _ _ _
        (fun value after => BatchDecGood x pad neg false 0 [value] after) _ ?_ ?_
      · exact batchDec_string x pad neg ops length w2 h2 hp2 t2 g2
      · intro str w3 t3 h3 hp3 g3
        refine batchDec_bind x pad neg _ _ _
          (fun _ after => BatchDecGood x pad neg false 0 [str] after) _ ?_ ?_
        · exact batchDec_pointer x pad neg false 0 [str] ops str w3 h3 hp3 t3 g3 (by intro _; rfl)
        · intro pointer w4 t4 h4 hp4 g4
          refine batchDec_bind x pad neg _ _ _
            (fun _ after => BatchDecGood x pad neg false 0 [str] after) _ ?_ ?_
          · apply batchDec_loop x pad neg false 0 [str]
              (batchDecWideStep (observeDecOps ops) pointer)
            · intro state world header heap trace good
              exact batchDec_wideStep x pad neg [str] ops pointer state world header heap trace good
            · exact g4
          · rintro ⟨value, index⟩ w5 t5 h5 hp5 g5
            refine batchDec_bind x pad neg _ _ _
              (fun _ after => BatchDecGood x pad neg true 0 [str] after) _ ?_ ?_
            · exact batchDec_enterTail x pad neg [str] ops value w5 h5 hp5 t5 g5
            · intro value w6 t6 h6 hp6 g6
              refine batchDec_bind x pad neg _ _ _
                (fun _ after => BatchDecGood x pad neg true 0 [str] after) _ ?_ ?_
              · apply batchDec_loop x pad neg true 0 [str]
                  (batchDecTailStep (observeDecOps ops) pointer)
                · intro state world header heap trace good
                  exact batchDec_tailStep x pad neg [str] ops pointer state world header heap trace good
                · exact g6
              · intro state w7 t7 h7 hp7 g7
                exact batchDec_finish x pad neg str ops pointer state w7 h7 hp7 t7 g7

private theorem batchDec_accounting : DecOpenDispatchAccounting := by
  intro W V Iter State ops x pad neg world
  rcases world with ⟨⟨world, header⟩, heap⟩
  have contract := batchDec_program ops x pad neg world header heap
  rw [← batchDec_program_eq] at contract
  cases run : decUnsigned (observeDecOps ops) x pad neg (((world, []), header), heap) with
  | none => trivial
  | some result =>
      rw [run] at contract
      cases result with
      | error error => exact contract
      | ok value =>
          rcases value with ⟨value, ⟨⟨afterWorld, trace⟩, afterHeader⟩, afterHeap⟩
          exact ⟨batchDec_core_invariant x pad neg true 0 [value] trace contract.1 (by intro _; rfl),
            batchDec_core_success x pad neg value trace contract.1 contract.2⟩

end JuliaLean.Proofs.base.intfuncs.Models2Group16

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

theorem decOpenDispatchAccounting_proven : DecOpenDispatchAccounting := by
  apply batchDec_accounting

end JuliaLean.Proofs.base.intfuncs.Models2Group16
