import JuliaLean.Proofs.base.intfuncs.FormattingCommon

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean
open JuliaLean.base.intfuncs.Models2Group16

private theorem batchFormattingStoreNative_run {W E : Type}
    (pointer : JuliaLean.base.pointer.Ptr (JInt .u8))
    (byte : JInt .u8) (index : JInt64) (world : W) (trace : List E)
    (heap : JuliaLean.base.pointer.ByteHeap) :
    formattingStoreNative pointer byte index ((world, trace), heap) =
      some (.ok ((), ((world, trace),
        (JuliaLean.base.pointer.pointerSet formattingByteCodec heap pointer byte index
          (JuliaLean.base.int.lit .i64 1)).1))) := by
  unfold formattingStoreNative formattingNativeWrite
    JuliaLean.base.io.getWorld JuliaLean.base.io.setWorld
  dsimp only
  rw [convert_self byte, convert_self index]
  rfl

private theorem batchFormattingStoreNative_success {W E : Type}
    (pointer : JuliaLean.base.pointer.Ptr (JInt .u8))
    (byte : JInt .u8) (index : JInt64) (world : W) (trace : List E)
    (heap : JuliaLean.base.pointer.ByteHeap) :
    ∃ afterHeap, formattingStoreNative pointer byte index ((world, trace), heap) =
      some (.ok ((), ((world, trace), afterHeap))) := by
  exact ⟨_, batchFormattingStoreNative_run pointer byte index world trace heap⟩

private theorem batchFormattingByte_widen (byte : JInt .u8) :
    ∃ widened : JInt .u32, JuliaLean.base.int.convert .u32 byte = .ok widened := by
  obtain ⟨widened, converted, _⟩ := formattingBinaryPackedAscii_proven byte
  exact ⟨widened, converted⟩

private theorem batchFormattingRecord_run {W E A : Type}
    (event : Except JuliaLean.base.io.Error A → E)
    (action : JuliaLean.base.io.M (FormattingWorld W) A)
    (world : W) (trace : List E) (heap : JuliaLean.base.pointer.ByteHeap) :
    recordFormattingCall event action ((world, trace), heap) =
      match action (world, heap) with
      | none => none
      | some (.error (error, afterWorld, afterHeap)) =>
          some (.error (error, ((afterWorld, trace ++ [event (.error error)]), afterHeap)))
      | some (.ok (value, afterWorld, afterHeap)) =>
          some (.ok (value, ((afterWorld, trace ++ [event (.ok value)]), afterHeap))) := by
  simp only [recordFormattingCall, recordCall_apply]
  cases action (world, heap) with
  | none => rfl
  | some result =>
      cases result with
      | error failure => rcases failure with ⟨error, afterWorld, afterHeap⟩; rfl
      | ok success => rcases success with ⟨value, afterWorld, afterHeap⟩; rfl

end JuliaLean.Proofs.base.intfuncs.Models2Group16

/-! ## Binary and octal formatting helpers -/

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean
open JuliaLean.base.intfuncs.Models2Group16

private def BatchFmtLiteral {V : Type} (fn : FormattingFunction) (pad : JInt64) (neg : Bool) :
    FormattingEvent V → Prop
  | .value .maxPad _ (some (.native literal)) _ => literal = pad
  | .value .addBool _ (some (.boolean flag)) _ => flag = neg
  | .gt _ flag _ => flag = neg
  | .ge _ literal _ => fn = .binary ∧ literal.val = 4
  | .value .shift _ (some (.byte literal)) _ =>
      match fn with | .binary => literal.val = 4 ∨ literal.val = 1 | .octal => literal.val = 3
  | .value .addNative _ (some (.native literal)) _ => fn = .octal ∧ literal.val = 2
  | .value .divNative _ (some (.native literal)) _ => fn = .octal ∧ literal.val = 3
  | _ => True

private structure BatchFmtMeta {V : Type} (fn : FormattingFunction)
    (original : V) (pad : JInt64) (neg : Bool) (trace : List (FormattingEvent V)) : Prop where
  top : formattingInputs .top trace = [original]
  maxPad : (formattingInputs .maxPad trace).length ≤ 1
  addBool : (formattingInputs .addBool trace).length ≤ 1
  allocated : (formattingStringOutputs trace).length ≤ 1
  literals : ∀ event ∈ trace, BatchFmtLiteral fn pad neg event

private def BatchFmtCursor {V : Type} (original current : V) (pending : Bool)
    (trace : List (FormattingEvent V)) : Prop :=
  if pending then
    original :: formattingOutputs .shift trace = formattingLowInputs trace ∧
      formattingInputs .shift trace ++ [current] = formattingLowInputs trace
  else
    original :: formattingOutputs .shift trace = formattingLowInputs trace ++ [current] ∧
      formattingInputs .shift trace = formattingLowInputs trace

private def BatchFmtShape {V : Type} (fn : FormattingFunction)
    (original : V) (pad : JInt64) (neg : Bool) (current : V) (pending : Bool)
    (allocated : FormattingStringValue V) (trace : List (FormattingEvent V)) : Prop :=
  BatchFmtMeta fn original pad neg trace ∧ BatchFmtCursor original current pending trace ∧
    formattingStringOutputs trace = [allocated]

private def BatchFmtLive {V : Type} (fn : FormattingFunction)
    (original : V) (pad : JInt64) (neg : Bool) (current : V) (pending : Bool)
    (allocated : FormattingStringValue V) (trace : List (FormattingEvent V)) : Prop :=
  BatchFmtShape fn original pad neg current pending allocated trace ∧
    trace.filterMap formattingError = []

private theorem batchFmtCursor_weak {V : Type} (original current : V) (pending : Bool)
    (trace : List (FormattingEvent V)) (cursor : BatchFmtCursor original current pending trace) :
    formattingLowInputs trace =
        (original :: formattingOutputs .shift trace).take (formattingLowInputs trace).length ∧
      formattingInputs .shift trace =
        (formattingLowInputs trace).take (formattingInputs .shift trace).length ∧
      (formattingInputs .shift trace).length ≤ (formattingLowInputs trace).length ∧
      (formattingLowInputs trace).length ≤ (formattingInputs .shift trace).length + 1 := by
  cases pending with
  | false =>
      rcases cursor with ⟨chain, same⟩
      rw [same, chain]
      simp
  | true =>
      rcases cursor with ⟨chain, same⟩
      have count := congrArg List.length same
      simp only [List.length_append, List.length_singleton] at count
      refine ⟨by rw [chain]; simp, ?_, by omega, by omega⟩
      rw [← same]
      simp

private theorem batchFmtShape_weak {V : Type} (fn : FormattingFunction)
    (original : V) (pad : JInt64) (neg : Bool) (current : V) (pending : Bool)
    (allocated : FormattingStringValue V) (trace : List (FormattingEvent V))
    (shape : BatchFmtShape fn original pad neg current pending allocated trace) :
    FormattingTraceInvariant fn original pad neg trace := by
  rcases shape with ⟨header, cursor, allocation⟩
  obtain ⟨low, shift, lower, upper⟩ := batchFmtCursor_weak original current pending trace cursor
  refine ⟨header.top, header.maxPad, header.addBool, header.allocated, low, shift, lower, upper,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro value literal result member
    exact header.literals _ member
  · intro value flag result member
    exact header.literals _ member
  · intro value flag result member
    exact header.literals _ member
  · intro value literal result member
    exact header.literals _ member
  · intro value literal result member
    exact header.literals _ member
  · intro value literal result member
    exact header.literals _ member
  · intro value literal result member
    exact header.literals _ member

private def BatchFmtFrame {V : Type} (fn : FormattingFunction) (pad : JInt64) (neg : Bool)
    (event : FormattingEvent V) : Prop :=
  formattingInputs .top [event] = [] ∧
    formattingInputs .maxPad [event] = [] ∧
    formattingInputs .addBool [event] = [] ∧
    formattingStringOutputs [event] = [] ∧ BatchFmtLiteral fn pad neg event

private def BatchFmtQuiet {V : Type} (fn : FormattingFunction) (pad : JInt64) (neg : Bool)
    (event : FormattingEvent V) : Prop :=
  BatchFmtFrame fn pad neg event ∧
    formattingLowInputs [event] = [] ∧
    formattingInputs .shift [event] = [] ∧ formattingOutputs .shift [event] = []

private theorem batchFmtMeta_frame {V : Type} (fn : FormattingFunction)
    (original : V) (pad : JInt64) (neg : Bool) (trace : List (FormattingEvent V))
    (event : FormattingEvent V) (header : BatchFmtMeta fn original pad neg trace)
    (frame : BatchFmtFrame fn pad neg event) :
    BatchFmtMeta fn original pad neg (trace ++ [event]) := by
  rcases frame with ⟨top, maxPad, addBool, allocated, literal⟩
  have inputAppend (kind : FormattingCall) :
      formattingInputs kind (trace ++ [event]) =
        formattingInputs kind trace ++ formattingInputs kind [event] := by
    simp only [formattingInputs, List.filterMap_append]
  have stringsAppend : formattingStringOutputs (trace ++ [event]) =
      formattingStringOutputs trace ++ formattingStringOutputs [event] := by
    simp only [formattingStringOutputs, List.filterMap_append]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [inputAppend, top, List.append_nil] using header.top
  · simpa only [inputAppend, maxPad, List.append_nil] using header.maxPad
  · simpa only [inputAppend, addBool, List.append_nil] using header.addBool
  · simpa only [stringsAppend, allocated, List.append_nil] using header.allocated
  · intro other member
    rcases List.mem_append.mp member with member | member
    · exact header.literals other member
    · simp only [List.mem_singleton] at member
      subst other
      exact literal

private theorem batchFmtShape_quiet {V : Type} (fn : FormattingFunction)
    (original : V) (pad : JInt64) (neg : Bool) (current : V) (pending : Bool)
    (allocated : FormattingStringValue V) (trace : List (FormattingEvent V))
    (event : FormattingEvent V)
    (shape : BatchFmtShape fn original pad neg current pending allocated trace)
    (quiet : BatchFmtQuiet fn pad neg event) :
    BatchFmtShape fn original pad neg current pending allocated (trace ++ [event]) := by
  rcases shape with ⟨header, cursor, allocation⟩
  rcases quiet with ⟨frame, low, shift, outputs⟩
  refine ⟨batchFmtMeta_frame fn original pad neg trace event header frame, ?_, ?_⟩
  · have lowAppend : formattingLowInputs (trace ++ [event]) = formattingLowInputs trace := by
      simp only [formattingLowInputs, List.filterMap_append] at low ⊢
      rw [low, List.append_nil]
    have shiftAppend : formattingInputs .shift (trace ++ [event]) = formattingInputs .shift trace := by
      simp only [formattingInputs, List.filterMap_append] at shift ⊢
      rw [shift, List.append_nil]
    have outputsAppend : formattingOutputs .shift (trace ++ [event]) = formattingOutputs .shift trace := by
      simp only [formattingOutputs, List.filterMap_append] at outputs ⊢
      rw [outputs, List.append_nil]
    simpa only [BatchFmtCursor, lowAppend, shiftAppend, outputsAppend] using cursor
  · have stringsAppend : formattingStringOutputs (trace ++ [event]) =
        formattingStringOutputs trace ++ formattingStringOutputs [event] := by
      simp only [formattingStringOutputs, List.filterMap_append]
    rw [stringsAppend, frame.2.2.2.1, List.append_nil]
    exact allocation

private def BatchFmtResult {W V R : Type} (ops : FormattingOps W V)
    (fn : FormattingFunction) (original : V) (pad : JInt64) (neg : Bool)
    (post : R → List (FormattingEvent V) → Prop) :
    Option (Except
      (JuliaLean.base.io.Error × FormattingWorld (W × List (FormattingEvent V)))
      (R × FormattingWorld (W × List (FormattingEvent V)))) → Prop
  | none => True
  | some (.error (error, ((_, trace), _))) =>
      FormattingTraceInvariant fn original pad neg trace ∧ FormattingTerminal ops trace (.error error)
  | some (.ok (value, ((_, trace), _))) => post value trace

private theorem batchFmtResult_bind {W V A R : Type} (ops : FormattingOps W V)
    (fn : FormattingFunction) (original : V) (pad : JInt64) (neg : Bool)
    (middle : A → List (FormattingEvent V) → Prop)
    (post : R → List (FormattingEvent V) → Prop)
    (action : JuliaLean.base.io.M (FormattingWorld (W × List (FormattingEvent V))) A)
    (next : A → JuliaLean.base.io.M (FormattingWorld (W × List (FormattingEvent V))) R)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (first : BatchFmtResult ops fn original pad neg middle (action ((world, trace), heap)))
    (after : ∀ value afterWorld afterTrace afterHeap, middle value afterTrace →
      BatchFmtResult ops fn original pad neg post (next value ((afterWorld, afterTrace), afterHeap))) :
    BatchFmtResult ops fn original pad neg post ((action >>= next) ((world, trace), heap)) := by
  rw [io_bind]
  cases run : action ((world, trace), heap) with
  | none => trivial
  | some result =>
      rw [run] at first
      cases result with
      | error error => exact first
      | ok value =>
          rcases value with ⟨value, ⟨afterWorld, afterTrace⟩, afterHeap⟩
          exact after value afterWorld afterTrace afterHeap first

private theorem batchFmtResult_pure {W V R : Type} (ops : FormattingOps W V)
    (fn : FormattingFunction) (original : V) (pad : JInt64) (neg : Bool)
    (post : R → List (FormattingEvent V) → Prop) (value : R)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (valid : post value trace) :
    BatchFmtResult ops fn original pad neg post
      ((pure value : JuliaLean.base.io.M _ R) ((world, trace), heap)) := valid

private theorem batchFmtSelectedFailure {W V : Type} (ops : FormattingOps W V)
    (fn : FormattingFunction) (original : V) (pad : JInt64) (neg : Bool)
    (current : V) (pending : Bool) (allocated : FormattingStringValue V)
    (trace : List (FormattingEvent V)) (event : FormattingEvent V)
    (error : JuliaLean.base.io.Error)
    (shape : BatchFmtShape fn original pad neg current pending allocated (trace ++ [event]))
    (clean : trace.filterMap formattingError = []) (failed : formattingError event = some error) :
    FormattingTraceInvariant fn original pad neg (trace ++ [event]) ∧
      FormattingTerminal ops (trace ++ [event]) (.error error) := by
  refine ⟨batchFmtShape_weak fn original pad neg current pending allocated _ shape, Or.inl ⟨?_, ?_⟩⟩
  · simp only [List.filterMap_append, clean, List.filterMap_cons, failed,
      List.filterMap_nil, List.nil_append]
  · exact ⟨event, by simp, failed⟩

private theorem batchFmtQuiet_record {W V A : Type} (ops : FormattingOps W V)
    (fn : FormattingFunction) (original : V) (pad : JInt64) (neg : Bool)
    (current : V) (pending : Bool) (allocated : FormattingStringValue V)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (event : Except JuliaLean.base.io.Error A → FormattingEvent V)
    (action : JuliaLean.base.io.M (FormattingWorld W) A)
    (live : BatchFmtLive fn original pad neg current pending allocated trace)
    (quiet : ∀ result, BatchFmtQuiet fn pad neg (event result))
    (onError : ∀ error, formattingError (event (.error error)) = some error)
    (onSuccess : ∀ value, formattingError (event (.ok value)) = none) :
    BatchFmtResult ops fn original pad neg
      (fun _ after => BatchFmtLive fn original pad neg current pending allocated after)
      (recordFormattingCall event action ((world, trace), heap)) := by
  rw [batchFormattingRecord_run]
  cases run : action (world, heap) with
  | none => trivial
  | some result =>
      cases result with
      | error error =>
          rcases error with ⟨error, afterWorld, afterHeap⟩
          exact batchFmtSelectedFailure ops fn original pad neg current pending allocated
            trace (event (.error error)) error
            (batchFmtShape_quiet fn original pad neg current pending allocated trace _ live.1 (quiet _))
            live.2 (onError error)
      | ok value =>
          rcases value with ⟨value, afterWorld, afterHeap⟩
          refine ⟨batchFmtShape_quiet fn original pad neg current pending allocated trace _
            live.1 (quiet _), ?_⟩
          simp only [List.filterMap_append, live.2, List.filterMap_cons, onSuccess,
            List.filterMap_nil, List.nil_append]

private theorem batchFmtLow_shape {V : Type} (fn : FormattingFunction)
    (original : V) (pad : JInt64) (neg : Bool) (current : V)
    (allocated : FormattingStringValue V) (trace : List (FormattingEvent V))
    (result : Except JuliaLean.base.io.Error (Sum (JInt .u8) V))
    (shape : BatchFmtShape fn original pad neg current false allocated trace) :
    BatchFmtShape fn original pad neg current true allocated (trace ++ [.low current result]) := by
  rcases shape with ⟨header, ⟨chain, inputs⟩, allocation⟩
  refine ⟨batchFmtMeta_frame fn original pad neg trace _ header ?_, ?_, ?_⟩
  · simp [BatchFmtFrame, BatchFmtLiteral, formattingInputs, formattingStringOutputs]
  · simp only [BatchFmtCursor, ite_true, formattingOutputs, formattingInputs,
      formattingLowInputs, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      List.append_nil]
    exact ⟨chain, congrArg (fun xs => xs ++ [current]) inputs⟩
  · simpa [formattingStringOutputs, List.filterMap_append] using allocation

private theorem batchFmtLow {W V : Type} (ops : FormattingOps W V)
    (fn : FormattingFunction) (original : V) (pad : JInt64) (neg : Bool) (current : V)
    (allocated : FormattingStringValue V)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchFmtLive fn original pad neg current false allocated trace) :
    BatchFmtResult ops fn original pad neg
      (fun _ after => BatchFmtLive fn original pad neg current true allocated after)
      (formattingLowByte (observeFormattingOps ops) current ((world, trace), heap)) := by
  unfold formattingLowByte
  simp only [observeFormattingOps, io_bind, batchFormattingRecord_run]
  cases run : ops.lowByte current (world, heap) with
  | none => trivial
  | some result =>
      cases result with
      | error error =>
          rcases error with ⟨error, afterWorld, afterHeap⟩
          exact batchFmtSelectedFailure ops fn original pad neg current true allocated trace
            (.low current (.error error)) error
            (batchFmtLow_shape fn original pad neg current allocated trace _ live.1) live.2 rfl
      | ok value =>
          rcases value with ⟨value, afterWorld, afterHeap⟩
          cases value with
          | inl byte =>
              refine ⟨batchFmtLow_shape fn original pad neg current allocated trace _ live.1, ?_⟩
              simp [List.filterMap_append, live.2, formattingError]
          | inr other =>
              refine ⟨batchFmtShape_weak fn original pad neg current true allocated _
                (batchFmtLow_shape fn original pad neg current allocated trace _ live.1),
                Or.inr ⟨?_, Or.inl ⟨rfl, current, other, ?_⟩⟩⟩
              · simp [List.filterMap_append, live.2, formattingError]
              · simp

private theorem batchFmtShift_shape {V : Type} (fn : FormattingFunction)
    (original : V) (pad : JInt64) (neg : Bool) (current next : V)
    (amount : JInt .u8) (allocated : FormattingStringValue V) (trace : List (FormattingEvent V))
    (literal : match fn with | .binary => amount.val = 4 ∨ amount.val = 1 | .octal => amount.val = 3)
    (shape : BatchFmtShape fn original pad neg current true allocated trace) :
    BatchFmtShape fn original pad neg next false allocated
      (trace ++ [.value .shift current (some (.byte amount)) (.ok next)]) := by
  rcases shape with ⟨header, ⟨chain, inputs⟩, allocation⟩
  refine ⟨batchFmtMeta_frame fn original pad neg trace _ header ?_, ?_, ?_⟩
  · simpa [BatchFmtFrame, BatchFmtLiteral, formattingInputs, formattingStringOutputs] using literal
  · simp only [BatchFmtCursor, Bool.false_eq_true, ite_false, formattingOutputs,
      formattingInputs, formattingLowInputs, List.filterMap_append, List.filterMap_cons,
      List.filterMap_nil, ite_true, List.append_nil]
    refine ⟨?_, inputs⟩
    have h := congrArg (fun xs => xs ++ [next]) chain
    rw [List.cons_append] at h
    exact h
  · simpa [formattingStringOutputs, List.filterMap_append] using allocation

private theorem batchFmtShiftFailure {W V : Type} (ops : FormattingOps W V)
    (fn : FormattingFunction) (original : V) (pad : JInt64) (neg : Bool) (current : V)
    (amount : JInt .u8) (allocated : FormattingStringValue V)
    (trace : List (FormattingEvent V)) (error : JuliaLean.base.io.Error)
    (literal : match fn with | .binary => amount.val = 4 ∨ amount.val = 1 | .octal => amount.val = 3)
    (live : BatchFmtLive fn original pad neg current true allocated trace) :
    FormattingTraceInvariant fn original pad neg
        (trace ++ [.value .shift current (some (.byte amount)) (.error error)]) ∧
      FormattingTerminal ops
        (trace ++ [.value .shift current (some (.byte amount)) (.error error)]) (.error error) := by
  rcases live with ⟨⟨header, ⟨chain, inputs⟩, allocation⟩, clean⟩
  have nextMeta := batchFmtMeta_frame fn original pad neg trace
    (.value .shift current (some (.byte amount)) (.error error)) header
    (by simpa [BatchFmtFrame, BatchFmtLiteral, formattingInputs, formattingStringOutputs] using literal)
  have same : formattingInputs .shift (trace ++ [.value .shift current (some (.byte amount)) (.error error)]) =
      formattingLowInputs (trace ++ [.value .shift current (some (.byte amount)) (.error error)]) := by
    simpa only [formattingInputs, formattingLowInputs, List.filterMap_append, List.filterMap_cons,
      List.filterMap_nil, ite_true, List.append_nil] using inputs
  constructor
  · refine ⟨nextMeta.top, nextMeta.maxPad, nextMeta.addBool, nextMeta.allocated,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change formattingLowInputs (trace ++ [.value .shift current (some (.byte amount)) (.error error)]) =
        (original :: formattingOutputs (V := V) .shift
          (trace ++ [.value .shift current (some (.byte amount)) (.error error)])).take _
      have low : formattingLowInputs
          (trace ++ [.value .shift current (some (.byte amount)) (.error error)]) = formattingLowInputs trace := by
        simp [formattingLowInputs, List.filterMap_append]
      have output : formattingOutputs .shift
          (trace ++ [.value .shift current (some (.byte amount)) (.error error)]) = formattingOutputs .shift trace := by
        simp [formattingOutputs, List.filterMap_append]
      rw [low, output, chain, List.take_length]
    · rw [same, List.take_length]
    · rw [same]
      exact Nat.le_refl _
    · rw [same]
      exact Nat.le_succ _
    all_goals intro a b c member; exact nextMeta.literals _ member
  · refine Or.inl ⟨?_, .value .shift current (some (.byte amount)) (.error error), ?_, rfl⟩
    · simp [List.filterMap_append, clean, formattingError]
    · simp

private theorem batchFmtShift {W V : Type} (ops : FormattingOps W V)
    (fn : FormattingFunction) (original : V) (pad : JInt64) (neg : Bool) (current : V)
    (amount : JInt .u8) (allocated : FormattingStringValue V)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (literal : match fn with | .binary => amount.val = 4 ∨ amount.val = 1 | .octal => amount.val = 3)
    (live : BatchFmtLive fn original pad neg current true allocated trace) :
    BatchFmtResult ops fn original pad neg
      (fun next after => BatchFmtLive fn original pad neg next false allocated after)
      ((observeFormattingOps ops).shiftRight current amount ((world, trace), heap)) := by
  simp only [observeFormattingOps, batchFormattingRecord_run]
  cases run : ops.shiftRight current amount (world, heap) with
  | none => trivial
  | some result =>
      cases result with
      | error error =>
          rcases error with ⟨error, afterWorld, afterHeap⟩
          exact batchFmtShiftFailure ops fn original pad neg current amount allocated trace error literal live
      | ok value =>
          rcases value with ⟨next, afterWorld, afterHeap⟩
          refine ⟨batchFmtShift_shape fn original pad neg current next amount allocated trace literal live.1, ?_⟩
          simp [List.filterMap_append, live.2, formattingError]

private theorem batchFmtSub {W V : Type} (ops : FormattingOps W V)
    (fn : FormattingFunction) (original : V) (pad : JInt64) (neg : Bool)
    (current counter : V) (pending : Bool) (amount : JInt64)
    (allocated : FormattingStringValue V)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchFmtLive fn original pad neg current pending allocated trace) :
    BatchFmtResult ops fn original pad neg
      (fun _ after => BatchFmtLive fn original pad neg current pending allocated after)
      ((observeFormattingOps ops).subNative counter amount ((world, trace), heap)) := by
  apply batchFmtQuiet_record ops fn original pad neg current pending allocated world trace heap
    (.value .subNative counter (some (.native amount))) (ops.subNative counter amount) live
  · intro result
    rcases result with error | value <;>
      simp [BatchFmtQuiet, BatchFmtFrame, BatchFmtLiteral, formattingInputs,
        formattingOutputs, formattingLowInputs, formattingStringOutputs]
  · intro error; rfl
  · intro value; rfl

private theorem batchFmtGt {W V : Type} (ops : FormattingOps W V)
    (fn : FormattingFunction) (original : V) (pad : JInt64) (neg : Bool)
    (current counter : V) (allocated : FormattingStringValue V)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchFmtLive fn original pad neg current false allocated trace) :
    BatchFmtResult ops fn original pad neg
      (fun _ after => BatchFmtLive fn original pad neg current false allocated after)
      ((observeFormattingOps ops).greaterBool counter neg ((world, trace), heap)) := by
  apply batchFmtQuiet_record ops fn original pad neg current false allocated world trace heap
    (.gt counter neg) (ops.greaterBool counter neg) live
  · intro result
    simp [BatchFmtQuiet, BatchFmtFrame, BatchFmtLiteral, formattingInputs,
      formattingOutputs, formattingLowInputs, formattingStringOutputs]
  · intro error; rfl
  · intro value; rfl

private theorem batchFmtGe {W V : Type} (ops : FormattingOps W V)
    (original : V) (pad : JInt64) (neg : Bool)
    (current counter : V) (allocated : FormattingStringValue V)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchFmtLive .binary original pad neg current false allocated trace) :
    BatchFmtResult ops .binary original pad neg
      (fun _ after => BatchFmtLive .binary original pad neg current false allocated after)
      ((observeFormattingOps ops).greaterEqual counter (JuliaLean.base.int.lit .i64 4)
        ((world, trace), heap)) := by
  apply batchFmtQuiet_record ops .binary original pad neg current false allocated world trace heap
    (.ge counter (JuliaLean.base.int.lit .i64 4))
    (ops.greaterEqual counter (JuliaLean.base.int.lit .i64 4)) live
  · intro result
    simp [BatchFmtQuiet, BatchFmtFrame, BatchFmtLiteral, formattingInputs,
      formattingOutputs, formattingLowInputs, formattingStringOutputs,
      batchAppendSmallLit 4 (by omega) (by omega)]
  · intro error; rfl
  · intro value; rfl

private theorem batchFmtNativeWrite {W V : Type} (ops : FormattingOps W V)
    (fn : FormattingFunction) (original : V) (pad : JInt64) (neg : Bool)
    (current : V) (pending : Bool) (allocated : FormattingStringValue V)
    (pointer : JuliaLean.base.pointer.Ptr (JInt .u8)) (byte : JInt .u8) (index : JInt64)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchFmtLive fn original pad neg current pending allocated trace) :
    BatchFmtResult ops fn original pad neg
      (fun _ after => BatchFmtLive fn original pad neg current pending allocated after)
      (formattingNativeWrite pointer byte index ((world, trace), heap)) := by
  exact live

private theorem batchFmtLift_ok {World A : Type} (value : A) :
    (JuliaLean.base.io.liftJl (.ok value) : JuliaLean.base.io.M World A) = pure value := rfl

private theorem batchFmtStore {W V : Type} (ops : FormattingOps W V)
    (fn : FormattingFunction) (original : V) (pad : JInt64) (neg : Bool)
    (current : V) (pending : Bool) (allocated : FormattingStringValue V)
    (pointer : FormattingPointer V) (byte : JInt .u8) (index : Sum JInt64 V)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchFmtLive fn original pad neg current pending allocated trace) :
    BatchFmtResult ops fn original pad neg
      (fun _ after => BatchFmtLive fn original pad neg current pending allocated after)
      (formattingStore (observeFormattingOps ops) pointer byte index ((world, trace), heap)) := by
  cases pointer with
  | other pointer =>
      apply batchFmtQuiet_record ops fn original pad neg current pending allocated world trace heap
        (.store pointer byte index) (ops.storeOther pointer byte index) live
      · intro result
        simp [BatchFmtQuiet, BatchFmtFrame, BatchFmtLiteral, formattingInputs,
          formattingOutputs, formattingLowInputs, formattingStringOutputs]
      · intro error; rfl
      · intro value; rfl
  | bytePointer pointer =>
      cases index with
      | inl index =>
          change BatchFmtResult ops fn original pad neg _
            (formattingStoreNative pointer byte index ((world, trace), heap))
          rw [batchFormattingStoreNative_run]
          exact live
      | inr index =>
          unfold formattingStore
          cases route : ops.storeByteRoute index with
          | noMethod =>
              simp only [observeFormattingOps, route, io_throw]
              exact ⟨batchFmtShape_weak fn original pad neg current pending allocated trace live.1,
                Or.inr ⟨live.2, Or.inr (Or.inr ⟨rfl, index, route⟩)⟩⟩
          | custom =>
              simp only [observeFormattingOps, route]
              apply batchFmtQuiet_record ops fn original pad neg current pending allocated world trace heap
                (.customByteStore pointer byte index) (ops.customByteStore pointer byte index) live
              · intro result
                simp [BatchFmtQuiet, BatchFmtFrame, BatchFmtLiteral, formattingInputs,
                  formattingOutputs, formattingLowInputs, formattingStringOutputs]
              · intro error; rfl
              · intro value; rfl
          | integer =>
              simp only [observeFormattingOps, route, convert_self, batchFmtLift_ok,
                batchAppendPure_bind]
              apply batchFmtResult_bind ops fn original pad neg
                (fun _ after => BatchFmtLive fn original pad neg current pending allocated after)
              · apply batchFmtQuiet_record ops fn original pad neg current pending allocated world trace heap
                  (.index index) (ops.toNativeIndex index) live
                · intro result
                  simp [BatchFmtQuiet, BatchFmtFrame, BatchFmtLiteral, formattingInputs,
                    formattingOutputs, formattingLowInputs, formattingStringOutputs]
                · intro error; rfl
                · intro value; rfl
              · intro native afterWorld afterTrace afterHeap after
                exact batchFmtNativeWrite ops fn original pad neg current pending allocated
                  pointer byte native afterWorld afterTrace afterHeap after

private theorem batchFmtPointer {W V : Type} (ops : FormattingOps W V)
    (fn : FormattingFunction) (original : V) (pad : JInt64) (neg : Bool)
    (allocated : FormattingStringValue V)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchFmtLive fn original pad neg original false allocated trace) :
    BatchFmtResult ops fn original pad neg
      (fun _ after => BatchFmtLive fn original pad neg original false allocated after)
      (formattingPointer (observeFormattingOps ops) allocated ((world, trace), heap)) := by
  cases allocated with
  | string string => exact live
  | other other =>
      apply batchFmtQuiet_record ops fn original pad neg original false (.other other) world trace heap
        (.pointer other) (ops.pointerOther other) live
      · intro result
        simp [BatchFmtQuiet, BatchFmtFrame, BatchFmtLiteral, formattingInputs,
          formattingOutputs, formattingLowInputs, formattingStringOutputs]
      · intro error; rfl
      · intro value; rfl

private theorem batchFmt_finish {W V : Type} (ops : FormattingOps W V)
    (fn : FormattingFunction) (original : V) (pad : JInt64) (neg : Bool)
    (current : V) (allocated : FormattingStringValue V) (trace : List (FormattingEvent V))
    (live : BatchFmtLive fn original pad neg current false allocated trace) :
    FormattingTraceInvariant fn original pad neg trace ∧
      FormattingTerminal ops trace (.ok allocated) := by
  refine ⟨batchFmtShape_weak fn original pad neg current false allocated trace live.1,
    live.1.2.2, live.2, ?_⟩
  exact congrArg List.length live.1.2.1.2.symm

private theorem batchFmtSign {W V : Type} (ops : FormattingOps W V)
    (fn : FormattingFunction) (original : V) (pad : JInt64) (neg : Bool)
    (current : V) (allocated : FormattingStringValue V) (pointer : FormattingPointer V)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchFmtLive fn original pad neg current false allocated trace) :
    BatchFmtResult ops fn original pad neg
      (fun value after => FormattingTraceInvariant fn original pad neg after ∧ FormattingTerminal ops after (.ok value))
      ((do
        if neg then
          formattingStore (observeFormattingOps ops) pointer (JuliaLean.base.int.lit .u8 0x2d)
            (.inl (JuliaLean.base.int.lit .i64 1))
        pure allocated) ((world, trace), heap)) := by
  cases neg with
  | false => exact batchFmt_finish ops fn original pad false current allocated trace live
  | true =>
      simp only [ite_true]
      apply batchFmtResult_bind ops fn original pad true
        (fun _ after => BatchFmtLive fn original pad true current false allocated after)
      · exact batchFmtStore ops fn original pad true current false allocated pointer
          (JuliaLean.base.int.lit .u8 0x2d) (.inl (JuliaLean.base.int.lit .i64 1)) world trace heap live
      · intro ignored afterWorld afterTrace afterHeap after
        exact batchFmt_finish ops fn original pad true current allocated afterTrace after

private theorem batchFmtByteLiteral (value : Int) (lower : 0 ≤ value) (upper : value ≤ 255) :
    (JuliaLean.base.int.lit .u8 value).val = value := by
  apply JuliaLean.Proofs.base.int.lit_of_fits
  change 0 ≤ value ∧ value ≤ 255
  exact ⟨lower, upper⟩

private def batchFmtSingleStep {W V : Type} (ops : FormattingOps W V)
    (pointer : FormattingPointer V) (mask amount : JInt .u8) (neg : Bool) :
    V × V → JuliaLean.base.io.M (FormattingWorld W) (Sum Unit (V × V)) := fun (x, i) => do
  if ← ops.greaterBool i neg then
    let byte ← formattingLowByte ops x
    let digit := JuliaLean.base.int.add (JuliaLean.base.int.lit .u8 0x30)
      (JuliaLean.base.int.band byte mask)
    formattingStore ops pointer digit (.inr i)
    let x ← ops.shiftRight x amount
    let i ← ops.subNative i (JuliaLean.base.int.lit .i64 1)
    pure (.inr (x, i))
  else pure (.inl ())

private theorem batchFmtSingleStep_valid {W V : Type} (ops : FormattingOps W V)
    (fn : FormattingFunction) (original : V) (pad : JInt64) (neg : Bool)
    (pointer : FormattingPointer V) (mask amount : JInt .u8)
    (literal : match fn with | .binary => amount.val = 4 ∨ amount.val = 1 | .octal => amount.val = 3)
    (allocated : FormattingStringValue V) (current counter : V)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchFmtLive fn original pad neg current false allocated trace) :
    BatchFmtResult ops fn original pad neg
      (fun result after => match result with
        | .inl () => ∃ value, BatchFmtLive fn original pad neg value false allocated after
        | .inr (value, _) => BatchFmtLive fn original pad neg value false allocated after)
      (batchFmtSingleStep (observeFormattingOps ops) pointer mask amount neg
        (current, counter) ((world, trace), heap)) := by
  unfold batchFmtSingleStep
  apply batchFmtResult_bind ops fn original pad neg
    (fun _ after => BatchFmtLive fn original pad neg current false allocated after)
  · exact batchFmtGt ops fn original pad neg current counter allocated world trace heap live
  · intro proceed w1 tr1 heap1 live1
    cases proceed with
    | false =>
        exact ⟨current, live1⟩
    | true =>
        simp only [ite_true]
        apply batchFmtResult_bind ops fn original pad neg
          (fun _ after => BatchFmtLive fn original pad neg current true allocated after)
        · exact batchFmtLow ops fn original pad neg current allocated w1 tr1 heap1 live1
        · intro byte w2 tr2 heap2 live2
          apply batchFmtResult_bind ops fn original pad neg
            (fun _ after => BatchFmtLive fn original pad neg current true allocated after)
          · exact batchFmtStore ops fn original pad neg current true allocated pointer
              (JuliaLean.base.int.add (JuliaLean.base.int.lit .u8 0x30)
                (JuliaLean.base.int.band byte mask)) (.inr counter) w2 tr2 heap2 live2
          · intro ignored w3 tr3 heap3 live3
            apply batchFmtResult_bind ops fn original pad neg
              (fun value after => BatchFmtLive fn original pad neg value false allocated after)
            · exact batchFmtShift ops fn original pad neg current amount allocated w3 tr3 heap3 literal live3
            · intro value w4 tr4 heap4 live4
              apply batchFmtResult_bind ops fn original pad neg
                (fun _ after => BatchFmtLive fn original pad neg value false allocated after)
              · exact batchFmtSub ops fn original pad neg value counter false
                  (JuliaLean.base.int.lit .i64 1) allocated w4 tr4 heap4 live4
              · intro nextCounter w5 tr5 heap5 live5
                exact live5

private theorem batchFmtSingle_loop {W V : Type} (ops : FormattingOps W V)
    (fn : FormattingFunction) (original : V) (pad : JInt64) (neg : Bool)
    (pointer : FormattingPointer V) (mask amount : JInt .u8)
    (literal : match fn with | .binary => amount.val = 4 ∨ amount.val = 1 | .octal => amount.val = 3)
    (allocated : FormattingStringValue V) (current counter : V)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchFmtLive fn original pad neg current false allocated trace) :
    BatchFmtResult ops fn original pad neg
      (fun _ after => ∃ value, BatchFmtLive fn original pad neg value false allocated after)
      (JuliaLean.base.io.whileLoop
        (batchFmtSingleStep (observeFormattingOps ops) pointer mask amount neg)
        (current, counter) ((world, trace), heap)) := by
  cases run : JuliaLean.base.io.whileLoop
      (batchFmtSingleStep (observeFormattingOps ops) pointer mask amount neg)
      (current, counter) ((world, trace), heap) with
  | none => trivial
  | some result =>
      apply ioWhileLoop_invariant
        (batchFmtSingleStep (observeFormattingOps ops) pointer mask amount neg)
        (fun state stateWorld => BatchFmtLive fn original pad neg state.1 false allocated stateWorld.1.2)
        (fun outcome => BatchFmtResult ops fn original pad neg
          (fun _ after => ∃ value, BatchFmtLive fn original pad neg value false allocated after) (some outcome))
        ?_ (current, counter) ((world, trace), heap) result run live
      rintro ⟨value, index⟩ ⟨⟨stateWorld, stateTrace⟩, stateHeap⟩ invariant
      have valid := batchFmtSingleStep_valid ops fn original pad neg pointer mask amount literal
        allocated value index stateWorld stateTrace stateHeap invariant
      cases stepRun : batchFmtSingleStep (observeFormattingOps ops) pointer mask amount neg
          (value, index) ((stateWorld, stateTrace), stateHeap) with
      | none => trivial
      | some stepResult =>
          rw [stepRun] at valid
          cases stepResult with
          | error error => exact valid
          | ok value =>
              rcases value with ⟨choice, afterWorld⟩
              cases choice with
              | inl unit => cases unit; exact valid
              | inr state => exact valid

private def batchFmtBinaryStores {W V : Type} (ops : FormattingOps W V)
    (pointer : FormattingPointer V) (counter : V) (packed : JInt .u32) :
    JuliaLean.base.io.M (FormattingWorld W) Unit := do
  let i3 ← ops.subNative counter (JuliaLean.base.int.lit .i64 3)
  formattingStore ops pointer (JuliaLean.base.int.remT .u8
    (JuliaLean.base.int.shr_BitUnsigned_BitUnsigned packed (JuliaLean.base.int.lit .u8 0))) (.inr i3)
  let i2 ← ops.subNative counter (JuliaLean.base.int.lit .i64 2)
  formattingStore ops pointer (JuliaLean.base.int.remT .u8
    (JuliaLean.base.int.shr_BitUnsigned_BitUnsigned packed (JuliaLean.base.int.lit .u8 8))) (.inr i2)
  let i1 ← ops.subNative counter (JuliaLean.base.int.lit .i64 1)
  formattingStore ops pointer (JuliaLean.base.int.remT .u8
    (JuliaLean.base.int.shr_BitUnsigned_BitUnsigned packed (JuliaLean.base.int.lit .u8 16))) (.inr i1)
  formattingStore ops pointer (JuliaLean.base.int.remT .u8
    (JuliaLean.base.int.shr_BitUnsigned_BitUnsigned packed (JuliaLean.base.int.lit .u8 24))) (.inr counter)

private theorem batchFmtBinaryStores_valid {W V : Type} (ops : FormattingOps W V)
    (original : V) (pad : JInt64) (neg : Bool) (pointer : FormattingPointer V)
    (current counter : V) (packed : JInt .u32) (allocated : FormattingStringValue V)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchFmtLive .binary original pad neg current true allocated trace) :
    BatchFmtResult ops .binary original pad neg
      (fun _ after => BatchFmtLive .binary original pad neg current true allocated after)
      (batchFmtBinaryStores (observeFormattingOps ops) pointer counter packed ((world, trace), heap)) := by
  unfold batchFmtBinaryStores
  apply batchFmtResult_bind ops .binary original pad neg
    (fun _ after => BatchFmtLive .binary original pad neg current true allocated after)
  · exact batchFmtSub ops .binary original pad neg current counter true
      (JuliaLean.base.int.lit .i64 3) allocated world trace heap live
  · intro i3 w1 tr1 heap1 live1
    apply batchFmtResult_bind ops .binary original pad neg
      (fun _ after => BatchFmtLive .binary original pad neg current true allocated after)
    · exact batchFmtStore ops .binary original pad neg current true allocated pointer _ (.inr i3)
        w1 tr1 heap1 live1
    · intro ignored w2 tr2 heap2 live2
      apply batchFmtResult_bind ops .binary original pad neg
        (fun _ after => BatchFmtLive .binary original pad neg current true allocated after)
      · exact batchFmtSub ops .binary original pad neg current counter true
          (JuliaLean.base.int.lit .i64 2) allocated w2 tr2 heap2 live2
      · intro i2 w3 tr3 heap3 live3
        apply batchFmtResult_bind ops .binary original pad neg
          (fun _ after => BatchFmtLive .binary original pad neg current true allocated after)
        · exact batchFmtStore ops .binary original pad neg current true allocated pointer _ (.inr i2)
            w3 tr3 heap3 live3
        · intro ignored w4 tr4 heap4 live4
          apply batchFmtResult_bind ops .binary original pad neg
            (fun _ after => BatchFmtLive .binary original pad neg current true allocated after)
          · exact batchFmtSub ops .binary original pad neg current counter true
              (JuliaLean.base.int.lit .i64 1) allocated w4 tr4 heap4 live4
          · intro i1 w5 tr5 heap5 live5
            apply batchFmtResult_bind ops .binary original pad neg
              (fun _ after => BatchFmtLive .binary original pad neg current true allocated after)
            · exact batchFmtStore ops .binary original pad neg current true allocated pointer _ (.inr i1)
                w5 tr5 heap5 live5
            · intro ignored w6 tr6 heap6 live6
              exact batchFmtStore ops .binary original pad neg current true allocated pointer _ (.inr counter)
                w6 tr6 heap6 live6

private def batchFmtBinaryStep {W V : Type} (ops : FormattingOps W V)
    (pointer : FormattingPointer V) :
    V × V → JuliaLean.base.io.M (FormattingWorld W) (Sum (V × V) (V × V)) := fun (x, i) => do
  if ← ops.greaterEqual i (JuliaLean.base.int.lit .i64 4) then
    let byte ← formattingLowByte ops x
    let widened ← JuliaLean.base.io.liftJl (JuliaLean.base.int.convert .u32 byte)
    let packed := formattingBinaryPacked widened
    batchFmtBinaryStores ops pointer i packed
    let x ← ops.shiftRight x (JuliaLean.base.int.lit .u8 4)
    let i ← ops.subNative i (JuliaLean.base.int.lit .i64 4)
    pure (.inr (x, i))
  else pure (.inl (x, i))

private theorem batchFmtBinaryStep_valid {W V : Type} (ops : FormattingOps W V)
    (original : V) (pad : JInt64) (neg : Bool) (pointer : FormattingPointer V)
    (allocated : FormattingStringValue V) (current counter : V)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchFmtLive .binary original pad neg current false allocated trace) :
    BatchFmtResult ops .binary original pad neg
      (fun result after => match result with
        | .inl (value, _) => BatchFmtLive .binary original pad neg value false allocated after
        | .inr (value, _) => BatchFmtLive .binary original pad neg value false allocated after)
      (batchFmtBinaryStep (observeFormattingOps ops) pointer (current, counter) ((world, trace), heap)) := by
  unfold batchFmtBinaryStep
  apply batchFmtResult_bind ops .binary original pad neg
    (fun _ after => BatchFmtLive .binary original pad neg current false allocated after)
  · exact batchFmtGe ops original pad neg current counter allocated world trace heap live
  · intro proceed w1 tr1 heap1 live1
    cases proceed with
    | false => exact live1
    | true =>
        simp only [ite_true]
        apply batchFmtResult_bind ops .binary original pad neg
          (fun _ after => BatchFmtLive .binary original pad neg current true allocated after)
        · exact batchFmtLow ops .binary original pad neg current allocated w1 tr1 heap1 live1
        · intro byte w2 tr2 heap2 live2
          obtain ⟨widened, converted⟩ := batchFormattingByte_widen byte
          rw [converted, batchFmtLift_ok, batchAppendPure_bind]
          apply batchFmtResult_bind ops .binary original pad neg
            (fun _ after => BatchFmtLive .binary original pad neg current true allocated after)
          · exact batchFmtBinaryStores_valid ops original pad neg pointer current counter
              (formattingBinaryPacked widened) allocated w2 tr2 heap2 live2
          · intro ignored w3 tr3 heap3 live3
            apply batchFmtResult_bind ops .binary original pad neg
              (fun value after => BatchFmtLive .binary original pad neg value false allocated after)
            · exact batchFmtShift ops .binary original pad neg current
                (JuliaLean.base.int.lit .u8 4) allocated w3 tr3 heap3
                (Or.inl (batchFmtByteLiteral 4 (by omega) (by omega))) live3
            · intro value w4 tr4 heap4 live4
              apply batchFmtResult_bind ops .binary original pad neg
                (fun _ after => BatchFmtLive .binary original pad neg value false allocated after)
              · exact batchFmtSub ops .binary original pad neg value counter false
                  (JuliaLean.base.int.lit .i64 4) allocated w4 tr4 heap4 live4
              · intro nextCounter w5 tr5 heap5 live5
                exact live5

private theorem batchFmtBinary_loop {W V : Type} (ops : FormattingOps W V)
    (original : V) (pad : JInt64) (neg : Bool) (pointer : FormattingPointer V)
    (allocated : FormattingStringValue V) (current counter : V)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchFmtLive .binary original pad neg current false allocated trace) :
    BatchFmtResult ops .binary original pad neg
      (fun result after => BatchFmtLive .binary original pad neg result.1 false allocated after)
      (JuliaLean.base.io.whileLoop (batchFmtBinaryStep (observeFormattingOps ops) pointer)
        (current, counter) ((world, trace), heap)) := by
  cases run : JuliaLean.base.io.whileLoop (batchFmtBinaryStep (observeFormattingOps ops) pointer)
      (current, counter) ((world, trace), heap) with
  | none => trivial
  | some result =>
      apply ioWhileLoop_invariant (batchFmtBinaryStep (observeFormattingOps ops) pointer)
        (fun state stateWorld => BatchFmtLive .binary original pad neg state.1 false allocated stateWorld.1.2)
        (fun outcome => BatchFmtResult ops .binary original pad neg
          (fun result after => BatchFmtLive .binary original pad neg result.1 false allocated after) (some outcome))
        ?_ (current, counter) ((world, trace), heap) result run live
      rintro ⟨value, index⟩ ⟨⟨stateWorld, stateTrace⟩, stateHeap⟩ invariant
      have valid := batchFmtBinaryStep_valid ops original pad neg pointer allocated value index
        stateWorld stateTrace stateHeap invariant
      cases stepRun : batchFmtBinaryStep (observeFormattingOps ops) pointer
          (value, index) ((stateWorld, stateTrace), stateHeap) with
      | none => trivial
      | some stepResult =>
          rw [stepRun] at valid
          cases stepResult with
          | error error => exact valid
          | ok value =>
              rcases value with ⟨choice, afterWorld⟩
              cases choice <;> exact valid

private def batchFmtAllocated {W V : Type} (ops : FormattingOps W V)
    (fn : FormattingFunction) (x n : V) (neg : Bool) (allocated : FormattingStringValue V) :
    JuliaLean.base.io.M (FormattingWorld W) (FormattingStringValue V) := do
  let pointer ← formattingPointer ops allocated
  match fn with
  | .binary =>
      let (x, i) ← JuliaLean.base.io.whileLoop (batchFmtBinaryStep ops pointer) (x, n)
      let _ ← JuliaLean.base.io.whileLoop
        (batchFmtSingleStep ops pointer (JuliaLean.base.int.lit .u8 1) (JuliaLean.base.int.lit .u8 1) neg) (x, i)
      if neg then
        formattingStore ops pointer (JuliaLean.base.int.lit .u8 0x2d) (.inl (JuliaLean.base.int.lit .i64 1))
      pure allocated
  | .octal =>
      let _ ← JuliaLean.base.io.whileLoop
        (batchFmtSingleStep ops pointer (JuliaLean.base.int.lit .u8 7) (JuliaLean.base.int.lit .u8 3) neg) (x, n)
      if neg then
        formattingStore ops pointer (JuliaLean.base.int.lit .u8 0x2d) (.inl (JuliaLean.base.int.lit .i64 1))
      pure allocated

private theorem batchFmtAllocated_valid {W V : Type} (ops : FormattingOps W V)
    (fn : FormattingFunction) (original : V) (pad : JInt64) (neg : Bool) (counter : V)
    (allocated : FormattingStringValue V)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchFmtLive fn original pad neg original false allocated trace) :
    BatchFmtResult ops fn original pad neg
      (fun value after => FormattingTraceInvariant fn original pad neg after ∧ FormattingTerminal ops after (.ok value))
      (batchFmtAllocated (observeFormattingOps ops) fn original counter neg allocated ((world, trace), heap)) := by
  unfold batchFmtAllocated
  apply batchFmtResult_bind ops fn original pad neg
    (fun _ after => BatchFmtLive fn original pad neg original false allocated after)
  · exact batchFmtPointer ops fn original pad neg allocated world trace heap live
  · intro pointer w1 tr1 heap1 live1
    cases fn with
    | binary =>
        apply batchFmtResult_bind ops .binary original pad neg
          (fun result after => BatchFmtLive .binary original pad neg result.1 false allocated after)
        · exact batchFmtBinary_loop ops original pad neg pointer allocated original counter w1 tr1 heap1 live1
        · rintro ⟨current, counter⟩ w2 tr2 heap2 live2
          apply batchFmtResult_bind ops .binary original pad neg
            (fun _ after => ∃ value, BatchFmtLive .binary original pad neg value false allocated after)
          · exact batchFmtSingle_loop ops .binary original pad neg pointer
              (JuliaLean.base.int.lit .u8 1) (JuliaLean.base.int.lit .u8 1)
              (Or.inr (batchFmtByteLiteral 1 (by omega) (by omega))) allocated current counter
              w2 tr2 heap2 live2
          · intro ignored w3 tr3 heap3 live3
            obtain ⟨current, live3⟩ := live3
            exact batchFmtSign ops .binary original pad neg current allocated pointer w3 tr3 heap3 live3
    | octal =>
        apply batchFmtResult_bind ops .octal original pad neg
          (fun _ after => ∃ value, BatchFmtLive .octal original pad neg value false allocated after)
        · exact batchFmtSingle_loop ops .octal original pad neg pointer
            (JuliaLean.base.int.lit .u8 7) (JuliaLean.base.int.lit .u8 3)
            (batchFmtByteLiteral 3 (by omega) (by omega)) allocated original counter
            w1 tr1 heap1 live1
        · intro ignored w2 tr2 heap2 live2
          obtain ⟨current, live2⟩ := live2
          exact batchFmtSign ops .octal original pad neg current allocated pointer w2 tr2 heap2 live2

private theorem batchFmt_bin_eq {W V : Type} (ops : FormattingOps W V)
    (x : V) (pad : JInt64) (neg : Bool) :
    binUnsigned ops x pad neg = (do
      let top ← ops.topBit x
      let width ← ops.maxPad pad top
      let n ← ops.addBool neg width
      let allocated ← formattingStringN ops n
      batchFmtAllocated ops .binary x n neg allocated) := by
  unfold binUnsigned batchFmtAllocated batchFmtBinaryStep batchFmtBinaryStores batchFmtSingleStep
  simp only [batchAppendBind_assoc]

private theorem batchFmt_oct_eq {W V : Type} (ops : FormattingOps W V)
    (x : V) (pad : JInt64) (neg : Bool) :
    octUnsigned ops x pad neg = (do
      let top ← ops.topBit x
      let top ← ops.addNative top (JuliaLean.base.int.lit .i64 2)
      let m ← ops.divNative top (JuliaLean.base.int.lit .i64 3)
      let width ← ops.maxPad pad m
      let n ← ops.addBool neg width
      let allocated ← formattingStringN ops n
      batchFmtAllocated ops .octal x n neg allocated) := by
  unfold octUnsigned batchFmtAllocated batchFmtSingleStep
  rfl

local macro "batch_fmt_initial_finish" : tactic => `(tactic|
  (simp_all [BatchFmtResult, FormattingTraceInvariant, FormattingTerminal,
    formattingInputs, formattingOutputs, formattingLowInputs, formattingStringOutputs,
    formattingError, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, io_bind, io_pure, io_throw,
    batchAppendSmallLit 2 (by omega) (by omega),
    batchAppendSmallLit 3 (by omega) (by omega)]
   <;> try rfl))

local macro "batch_fmt_initial_call " "(" action:term ")"
    value:ident next:ident heap:ident : tactic => `(tactic|
  (try simp only [io_bind, io_pure, batchFormattingRecord_run, observeFormattingOps,
      List.nil_append, List.cons_append, Prod.fst, Prod.snd]
   rcases ($action) with _ | (⟨_, _, _⟩ | ⟨$value, $next, $heap⟩)
   · exact True.intro
   · batch_fmt_initial_finish))

local macro "batch_fmt_initial_live" : tactic => `(tactic|
  (refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
   all_goals simp_all [BatchFmtLiteral, BatchFmtCursor,
     formattingInputs, formattingOutputs, formattingLowInputs, formattingStringOutputs,
     formattingError, List.filterMap_append,
     batchAppendSmallLit 2 (by omega) (by omega),
     batchAppendSmallLit 3 (by omega) (by omega)]))

private theorem batchFmt_accounting : FormattingOpenAccounting := by
  intro W V ops fn x pad neg initial
  rcases initial with ⟨world, heap⟩
  cases fn with
  | binary =>
      dsimp only
      generalize observed : binUnsigned (observeFormattingOps ops) x pad neg ((world, []), heap) = result
      suffices h : BatchFmtResult ops .binary x pad neg
          (fun value after => FormattingTraceInvariant .binary x pad neg after ∧
            FormattingTerminal ops after (.ok value)) result by
        cases result with
        | none => trivial
        | some result =>
          cases result <;> rename_i payload <;> rcases payload with ⟨_, ⟨_, _⟩, _⟩ <;> exact h
      rw [← observed, batchFmt_bin_eq]
      batch_fmt_initial_call (ops.topBit x (world, heap)) top w1 heap1
      batch_fmt_initial_call (ops.maxPad pad top (w1, heap1)) width w2 heap2
      batch_fmt_initial_call (ops.addBool neg width (w2, heap2)) n w3 heap3
      unfold formattingStringN
      simp only [observeFormattingOps]
      cases route : ops.stringRoute n with
      | noMethod =>
          simp only [route]
          batch_fmt_initial_finish
      | custom =>
          simp only [route]
          batch_fmt_initial_call (ops.customString n (w3, heap3)) allocated w4 heap4
          simp only [io_bind, io_pure]
          apply batchFmtAllocated_valid ops .binary x pad neg n allocated w4 _ heap4
          batch_fmt_initial_live
      | integer =>
          simp only [route, JuliaLean.base.strings.string.stringN, batchAppendBind_assoc]
          batch_fmt_initial_call (ops.toCsize n (w3, heap3)) size w4 heap4
          batch_fmt_initial_call (ops.allocateString size (w4, heap4)) allocated w5 heap5
          simp only [io_bind, io_pure]
          apply batchFmtAllocated_valid ops .binary x pad neg n (.string allocated) w5 _ heap5
          batch_fmt_initial_live
  | octal =>
      dsimp only
      generalize observed : octUnsigned (observeFormattingOps ops) x pad neg ((world, []), heap) = result
      suffices h : BatchFmtResult ops .octal x pad neg
          (fun value after => FormattingTraceInvariant .octal x pad neg after ∧
            FormattingTerminal ops after (.ok value)) result by
        cases result with
        | none => trivial
        | some result =>
          cases result <;> rename_i payload <;> rcases payload with ⟨_, ⟨_, _⟩, _⟩ <;> exact h
      rw [← observed, batchFmt_oct_eq]
      batch_fmt_initial_call (ops.topBit x (world, heap)) top w1 heap1
      batch_fmt_initial_call (ops.addNative top (JuliaLean.base.int.lit .i64 2) (w1, heap1)) added w2 heap2
      batch_fmt_initial_call (ops.divNative added (JuliaLean.base.int.lit .i64 3) (w2, heap2)) divided w3 heap3
      batch_fmt_initial_call (ops.maxPad pad divided (w3, heap3)) width w4 heap4
      batch_fmt_initial_call (ops.addBool neg width (w4, heap4)) n w5 heap5
      unfold formattingStringN
      simp only [observeFormattingOps]
      cases route : ops.stringRoute n with
      | noMethod =>
          simp only [route]
          batch_fmt_initial_finish
      | custom =>
          simp only [route]
          batch_fmt_initial_call (ops.customString n (w5, heap5)) allocated w6 heap6
          simp only [io_bind, io_pure]
          apply batchFmtAllocated_valid ops .octal x pad neg n allocated w6 _ heap6
          batch_fmt_initial_live
      | integer =>
          simp only [route, JuliaLean.base.strings.string.stringN, batchAppendBind_assoc]
          batch_fmt_initial_call (ops.toCsize n (w5, heap5)) size w6 heap6
          batch_fmt_initial_call (ops.allocateString size (w6, heap6)) allocated w7 heap7
          simp only [io_bind, io_pure]
          apply batchFmtAllocated_valid ops .octal x pad neg n (.string allocated) w7 _ heap7
          batch_fmt_initial_live

end JuliaLean.Proofs.base.intfuncs.Models2Group16

/-! ## Hexadecimal formatting helpers -/

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean
open JuliaLean.base.intfuncs.Models2Group16

private theorem batchHex_bind_assoc {W A B C : Type}
    (first : JuliaLean.base.io.M W A) (middle : A → JuliaLean.base.io.M W B)
    (last : B → JuliaLean.base.io.M W C) :
    ((first >>= middle) >>= last) = (first >>= fun value => middle value >>= last) := by
  funext world
  simp only [io_bind]
  cases first world with
  | none => rfl
  | some result => cases result <;> rfl

private theorem batchHex_pure_bind {W A B : Type} (value : A)
    (next : A → JuliaLean.base.io.M W B) :
    ((pure value : JuliaLean.base.io.M W A) >>= next) = next value := rfl

private theorem batchHex_lift_ok {W A : Type} (value : A) :
    (JuliaLean.base.io.liftJl (.ok value) : JuliaLean.base.io.M W A) = pure value := rfl

private def batchHexGts {V : Type} (trace : List (FormattingEvent V)) : List Unit :=
  trace.filterMap fun event => match event with | .gt _ _ _ => some () | _ => none

private def BatchHexLiteral {V : Type} (pad : JInt64) (neg : Bool) :
    FormattingEvent V → Prop
  | .gt _ flag _ => flag = neg
  | .ge _ n _ => n.val = 2
  | .value .shift _ (some (.byte n)) _ => n.val = 8
  | .value .addNative _ (some (.native n)) _ => n.val = 3
  | .value .divNative _ (some (.native n)) _ => n.val = 4
  | .value .maxPad _ (some (.native n)) _ => n = pad
  | _ => True

private def BatchHexFrame {V : Type} (origin : V) (pad : JInt64) (neg : Bool)
    (gts : Nat) (trace : List (FormattingEvent V)) : Prop :=
  formattingInputs .top trace = [origin] ∧
  (batchHexGts trace).length = gts ∧ gts ≤ 1 ∧
  ∀ event ∈ trace, BatchHexLiteral pad neg event

private def BatchHexWeak {V : Type} (origin : V) (trace : List (FormattingEvent V)) : Prop :=
  let low := formattingLowInputs trace
  let shifts := formattingInputs .shift trace
  low = (origin :: formattingOutputs .shift trace).take low.length ∧
  shifts = low.take shifts.length ∧ shifts.length ≤ low.length ∧ low.length ≤ shifts.length + 1

private def BatchHexCore {V : Type} (origin : V) (pad : JInt64) (neg : Bool)
    (trace : List (FormattingEvent V)) : Prop :=
  (∃ gts, BatchHexFrame origin pad neg gts trace) ∧ BatchHexWeak origin trace

private def BatchHexThread {V : Type} (origin current : V) (pending : Bool)
    (trace : List (FormattingEvent V)) : Prop :=
  if pending then
    formattingLowInputs trace = formattingInputs .shift trace ++ [current] ∧
    origin :: formattingOutputs .shift trace = formattingLowInputs trace
  else
    formattingLowInputs trace = formattingInputs .shift trace ∧
    origin :: formattingOutputs .shift trace = formattingLowInputs trace ++ [current]

private def BatchHexLive {V : Type} (origin : V) (pad : JInt64) (neg : Bool)
    (allocated : FormattingStringValue V) (current : V) (pending : Bool) (gts : Nat)
    (trace : List (FormattingEvent V)) : Prop :=
  BatchHexFrame origin pad neg gts trace ∧
  BatchHexThread origin current pending trace ∧
  formattingStringOutputs trace = [allocated] ∧ trace.filterMap formattingError = []

private def BatchHexResult {W V A : Type} (ops : FormattingOps W V)
    (origin : V) (pad : JInt64) (neg : Bool)
    (success : A → List (FormattingEvent V) → Prop) :
    Option (Except (JuliaLean.base.io.Error × FormattingWorld (W × List (FormattingEvent V)))
      (A × FormattingWorld (W × List (FormattingEvent V)))) → Prop
  | none => True
  | some (.error (error, ((_, trace), _))) =>
      BatchHexCore origin pad neg trace ∧ FormattingTerminal ops trace (.error error)
  | some (.ok (value, ((_, trace), _))) => success value trace

private theorem batchHex_thread_weak {V : Type} (origin current : V) (pending : Bool)
    (trace : List (FormattingEvent V))
    (thread : BatchHexThread origin current pending trace) : BatchHexWeak origin trace := by
  cases pending with
  | false =>
      rcases thread with ⟨same, chain⟩
      unfold BatchHexWeak
      rw [chain, ← same]
      simp
  | true =>
      rcases thread with ⟨same, chain⟩
      unfold BatchHexWeak
      rw [chain, same]
      simp

private theorem batchHex_live_core {V : Type} (origin : V) (pad : JInt64) (neg : Bool)
    (allocated : FormattingStringValue V) (current : V) (pending : Bool) (gts : Nat)
    (trace : List (FormattingEvent V))
    (live : BatchHexLive origin pad neg allocated current pending gts trace) :
    BatchHexCore origin pad neg trace :=
  ⟨⟨gts, live.1⟩, batchHex_thread_weak origin current pending trace live.2.1⟩

private theorem batchHex_result_bind {W V A B : Type} (ops : FormattingOps W V)
    (origin : V) (pad : JInt64) (neg : Bool)
    (first : JuliaLean.base.io.M (FormattingWorld (W × List (FormattingEvent V))) A)
    (next : A → JuliaLean.base.io.M (FormattingWorld (W × List (FormattingEvent V))) B)
    (world : FormattingWorld (W × List (FormattingEvent V)))
    (middle : A → List (FormattingEvent V) → Prop)
    (last : B → List (FormattingEvent V) → Prop)
    (head : BatchHexResult ops origin pad neg middle (first world))
    (tail : ∀ value afterWorld afterTrace afterHeap, middle value afterTrace →
      BatchHexResult ops origin pad neg last (next value ((afterWorld, afterTrace), afterHeap))) :
    BatchHexResult ops origin pad neg last ((first >>= next) world) := by
  rw [io_bind]
  cases hfirst : first world with
  | none => trivial
  | some result =>
      rw [hfirst] at head
      cases result with
      | error failure => exact head
      | ok success =>
          rcases success with ⟨value, ⟨afterWorld, afterTrace⟩, afterHeap⟩
          exact tail value afterWorld afterTrace afterHeap head

private def BatchHexSilent {V : Type} (pad : JInt64) (neg : Bool)
    (event : FormattingEvent V) : Prop :=
  BatchHexLiteral pad neg event ∧
  formattingInputs .top [event] = [] ∧
  formattingInputs .shift [event] = [] ∧
  formattingOutputs .shift [event] = [] ∧
  formattingLowInputs [event] = [] ∧
  formattingStringOutputs [event] = [] ∧ batchHexGts [event] = []

private theorem batchHex_silent_frame {V : Type} (origin : V) (pad : JInt64) (neg : Bool)
    (gts : Nat) (trace : List (FormattingEvent V)) (event : FormattingEvent V)
    (frame : BatchHexFrame origin pad neg gts trace) (silent : BatchHexSilent pad neg event) :
    BatchHexFrame origin pad neg gts (trace ++ [event]) := by
  rcases frame with ⟨top, count, bound, literals⟩
  refine ⟨?_, ?_, bound, ?_⟩
  · have quiet := silent.2.1
    simp only [formattingInputs, List.filterMap_append] at top quiet ⊢
    rw [quiet, List.append_nil, top]
  · have quiet := silent.2.2.2.2.2.2
    simp only [batchHexGts, List.filterMap_append] at count quiet ⊢
    rw [quiet, List.append_nil, count]
  · intro item member
    rcases List.mem_append.mp member with member | member
    · exact literals item member
    · have same : item = event := by simpa using member
      subst item
      exact silent.1

private theorem batchHex_silent_thread {V : Type} (origin current : V) (pending : Bool)
    (pad : JInt64) (neg : Bool) (trace : List (FormattingEvent V)) (event : FormattingEvent V)
    (thread : BatchHexThread origin current pending trace) (silent : BatchHexSilent pad neg event) :
    BatchHexThread origin current pending (trace ++ [event]) := by
  rcases silent with ⟨_, _, shifts, outputs, low, _, _⟩
  simp only [formattingInputs] at shifts
  simp only [formattingOutputs] at outputs
  simp only [formattingLowInputs] at low
  simpa only [BatchHexThread, formattingInputs, formattingOutputs, formattingLowInputs,
    List.filterMap_append, shifts, outputs, low, List.append_nil] using thread

private theorem batchHex_silent_weak {V : Type} (origin : V)
    (pad : JInt64) (neg : Bool) (trace : List (FormattingEvent V)) (event : FormattingEvent V)
    (weak : BatchHexWeak origin trace) (silent : BatchHexSilent pad neg event) :
    BatchHexWeak origin (trace ++ [event]) := by
  rcases silent with ⟨_, _, shifts, outputs, low, _, _⟩
  simp only [formattingInputs] at shifts
  simp only [formattingOutputs] at outputs
  simp only [formattingLowInputs] at low
  simpa only [BatchHexWeak, formattingInputs, formattingOutputs, formattingLowInputs,
    List.filterMap_append, shifts, outputs, low, List.append_nil] using weak

private theorem batchHex_silent_live {V : Type} (origin : V) (pad : JInt64) (neg : Bool)
    (allocated : FormattingStringValue V) (current : V) (pending : Bool) (gts : Nat)
    (trace : List (FormattingEvent V)) (event : FormattingEvent V)
    (live : BatchHexLive origin pad neg allocated current pending gts trace)
    (silent : BatchHexSilent pad neg event) (clean : formattingError event = none) :
    BatchHexLive origin pad neg allocated current pending gts (trace ++ [event]) := by
  refine ⟨batchHex_silent_frame origin pad neg gts trace event live.1 silent,
    batchHex_silent_thread origin current pending pad neg trace event live.2.1 silent, ?_, ?_⟩
  · have quiet := silent.2.2.2.2.2.1
    simp only [formattingStringOutputs] at quiet
    simpa only [formattingStringOutputs, List.filterMap_append, quiet, List.append_nil] using live.2.2.1
  · simp only [List.filterMap_append, live.2.2.2, List.filterMap_cons, clean,
      List.filterMap_nil, List.nil_append]

private theorem batchHex_error_last {W V : Type} (ops : FormattingOps W V)
    (trace : List (FormattingEvent V)) (event : FormattingEvent V)
    (error : JuliaLean.base.io.Error) (clean : trace.filterMap formattingError = [])
    (failed : formattingError event = some error) :
    FormattingTerminal ops (trace ++ [event]) (.error error) := by
  apply Or.inl
  refine ⟨?_, event, ?_, failed⟩
  · simp only [List.filterMap_append, clean, List.filterMap_cons, failed,
      List.filterMap_nil, List.nil_append]
  · simp

private theorem batchHex_silent_call {W V A : Type} (ops : FormattingOps W V)
    (origin : V) (pad : JInt64) (neg : Bool) (allocated : FormattingStringValue V)
    (current : V) (pending : Bool) (gts : Nat)
    (event : Except JuliaLean.base.io.Error A → FormattingEvent V)
    (action : JuliaLean.base.io.M (FormattingWorld W) A)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchHexLive origin pad neg allocated current pending gts trace)
    (silent : ∀ outcome, BatchHexSilent pad neg (event outcome))
    (success : ∀ value, formattingError (event (.ok value)) = none)
    (failure : ∀ error, formattingError (event (.error error)) = some error) :
    BatchHexResult ops origin pad neg
      (fun _ after => BatchHexLive origin pad neg allocated current pending gts after)
      (recordFormattingCall event action ((world, trace), heap)) := by
  rw [batchFormattingRecord_run]
  cases action (world, heap) with
  | none => trivial
  | some result =>
      cases result with
      | error pair =>
          rcases pair with ⟨error, afterWorld, afterHeap⟩
          exact ⟨⟨⟨gts, batchHex_silent_frame origin pad neg gts trace _ live.1 (silent _)⟩,
            batchHex_silent_weak origin pad neg trace _
              (batchHex_thread_weak origin current pending trace live.2.1) (silent _)⟩,
            batchHex_error_last ops trace _ error live.2.2.2 (failure error)⟩
      | ok pair =>
          rcases pair with ⟨value, afterWorld, afterHeap⟩
          exact batchHex_silent_live origin pad neg allocated current pending gts trace _
            live (silent _) (success value)

private theorem batchHex_frame_append {V : Type} (origin : V) (pad : JInt64) (neg : Bool)
    (gts added : Nat) (trace : List (FormattingEvent V)) (event : FormattingEvent V)
    (frame : BatchHexFrame origin pad neg gts trace)
    (top : formattingInputs .top [event] = [])
    (count : (batchHexGts [event]).length = added)
    (bound : gts + added ≤ 1) (literal : BatchHexLiteral pad neg event) :
    BatchHexFrame origin pad neg (gts + added) (trace ++ [event]) := by
  refine ⟨?_, ?_, bound, ?_⟩
  · have previous := frame.1
    simp only [formattingInputs, List.filterMap_append] at previous top ⊢
    rw [top, List.append_nil, previous]
  · have previous := frame.2.1
    simp only [batchHexGts] at previous count
    simp only [batchHexGts, List.filterMap_append, List.length_append, previous, count]
  · intro item member
    rcases List.mem_append.mp member with member | member
    · exact frame.2.2.2 item member
    · have same : item = event := by simpa using member
      subst item
      exact literal

private theorem batchHex_low_thread {V : Type} (origin current : V)
    (trace : List (FormattingEvent V)) (outcome : Except JuliaLean.base.io.Error (Sum (JInt .u8) V))
    (thread : BatchHexThread origin current false trace) :
    BatchHexThread origin current true (trace ++ [.low current outcome]) := by
  rcases thread with ⟨same, chain⟩
  constructor
  · simpa only [formattingLowInputs, formattingInputs, List.filterMap_append,
      List.filterMap_cons, List.filterMap_nil, List.append_nil] using
      congrArg (fun xs => xs ++ [current]) same
  · simpa only [formattingOutputs, formattingLowInputs, List.filterMap_append,
      List.filterMap_cons, List.filterMap_nil, List.append_nil] using chain

private theorem batchHex_low {W V : Type} (ops : FormattingOps W V)
    (origin : V) (pad : JInt64) (neg : Bool) (allocated : FormattingStringValue V)
    (current : V) (gts : Nat) (world : W) (trace : List (FormattingEvent V))
    (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchHexLive origin pad neg allocated current false gts trace) :
    BatchHexResult ops origin pad neg
      (fun _ after => BatchHexLive origin pad neg allocated current true gts after)
      (formattingLowByte (observeFormattingOps ops) current ((world, trace), heap)) := by
  have frame : ∀ outcome, BatchHexFrame origin pad neg gts (trace ++ [.low current outcome]) := by
    intro outcome
    simpa only [Nat.add_zero] using batchHex_frame_append origin pad neg gts 0 trace
      (.low current outcome) live.1 rfl rfl (by simpa using live.1.2.2.1) trivial
  have thread := batchHex_low_thread origin current trace
  have output : ∀ outcome, formattingStringOutputs (trace ++ [.low current outcome]) = [allocated] := by
    intro outcome
    simpa [formattingStringOutputs, List.filterMap_append] using live.2.2.1
  unfold formattingLowByte
  simp only [observeFormattingOps, io_bind, batchFormattingRecord_run]
  cases ops.lowByte current (world, heap) with
  | none => trivial
  | some result =>
      cases result with
      | error pair =>
          rcases pair with ⟨error, afterWorld, afterHeap⟩
          exact ⟨⟨⟨gts, frame _⟩,
            batchHex_thread_weak origin current true _ (thread _ live.2.1)⟩,
            batchHex_error_last ops trace _ error live.2.2.2 rfl⟩
      | ok pair =>
          rcases pair with ⟨value, afterWorld, afterHeap⟩
          cases value with
          | inl byte =>
              exact ⟨frame _, thread _ live.2.1, output _,
                by simpa [List.filterMap_append, formattingError] using live.2.2.2⟩
          | inr other =>
              refine ⟨⟨⟨gts, frame _⟩,
                batchHex_thread_weak origin current true _ (thread _ live.2.1)⟩,
                Or.inr ⟨?_, Or.inl ⟨rfl, current, other, ?_⟩⟩⟩
              · simpa [List.filterMap_append, formattingError] using live.2.2.2
              · simp

private theorem batchHex_shift {W V : Type} (ops : FormattingOps W V)
    (origin : V) (pad : JInt64) (neg : Bool) (allocated : FormattingStringValue V)
    (current : V) (gts : Nat) (world : W) (trace : List (FormattingEvent V))
    (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchHexLive origin pad neg allocated current true gts trace) :
    BatchHexResult ops origin pad neg
      (fun next after => BatchHexLive origin pad neg allocated next false gts after)
      ((observeFormattingOps ops).shiftRight current (JuliaLean.base.int.lit .u8 8)
        ((world, trace), heap)) := by
  let event := fun outcome => FormattingEvent.value .shift current
    (some (.byte (JuliaLean.base.int.lit .u8 8))) outcome
  have frame : ∀ outcome, BatchHexFrame origin pad neg gts (trace ++ [event outcome]) := by
    intro outcome
    simpa only [Nat.add_zero] using batchHex_frame_append origin pad neg gts 0 trace
      (event outcome) live.1 (by simp [event, formattingInputs]) rfl
      (by simpa using live.1.2.2.1) rfl
  rcases live.2.1 with ⟨same, chain⟩
  simp only [observeFormattingOps, batchFormattingRecord_run]
  cases ops.shiftRight current (JuliaLean.base.int.lit .u8 8) (world, heap) with
  | none => trivial
  | some result =>
      cases result with
      | error pair =>
          rcases pair with ⟨error, afterWorld, afterHeap⟩
          refine ⟨⟨⟨gts, frame _⟩, ?_⟩,
            batchHex_error_last ops trace (event (.error error)) error live.2.2.2 rfl⟩
          simp only [BatchHexWeak, formattingLowInputs, formattingInputs, formattingOutputs,
            List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
            ↓reduceIte, List.append_nil]
          change formattingLowInputs trace =
              (origin :: formattingOutputs .shift trace).take (formattingLowInputs trace).length ∧
            formattingInputs .shift trace ++ [current] =
              (formattingLowInputs trace).take (formattingInputs .shift trace ++ [current]).length ∧
            (formattingInputs .shift trace ++ [current]).length ≤ (formattingLowInputs trace).length ∧
            (formattingLowInputs trace).length ≤ (formattingInputs .shift trace ++ [current]).length + 1
          rw [← same, chain]
          simp
      | ok pair =>
          rcases pair with ⟨next, afterWorld, afterHeap⟩
          refine ⟨frame _, ?_, ?_, ?_⟩
          · constructor
            · simpa [event, formattingLowInputs, formattingInputs, List.filterMap_append] using same
            · simpa [event, formattingOutputs, formattingLowInputs, List.filterMap_append,
                List.cons_append] using congrArg (fun xs => xs ++ [next]) chain
          · simpa [event, formattingStringOutputs, List.filterMap_append] using live.2.2.1
          · simpa [event, formattingError, List.filterMap_append] using live.2.2.2

local macro "batchHex_silent" : tactic => `(tactic|
  (intro outcome
   simp [BatchHexSilent, BatchHexLiteral, formattingInputs, formattingOutputs,
     formattingLowInputs, formattingStringOutputs, batchHexGts]))

private theorem batchHex_pointer {W V : Type} (ops : FormattingOps W V)
    (origin : V) (pad : JInt64) (neg : Bool) (allocated : FormattingStringValue V)
    (current : V) (pending : Bool) (gts : Nat) (world : W)
    (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchHexLive origin pad neg allocated current pending gts trace) :
    BatchHexResult ops origin pad neg
      (fun _ after => BatchHexLive origin pad neg allocated current pending gts after)
      (formattingPointer (observeFormattingOps ops) allocated ((world, trace), heap)) := by
  cases allocated with
  | string value => exact live
  | other value =>
      exact batchHex_silent_call ops origin pad neg (.other value) current pending gts
        (.pointer value) (ops.pointerOther value) world trace heap live
        (by batchHex_silent) (by intro value; rfl) (by intro error; rfl)

private theorem batchHex_write {W V : Type} (ops : FormattingOps W V)
    (origin : V) (pad : JInt64) (neg : Bool) (allocated : FormattingStringValue V)
    (current : V) (pending : Bool) (gts : Nat)
    (pointer : JuliaLean.base.pointer.Ptr (JInt .u8)) (byte : JInt .u8) (index : JInt64)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchHexLive origin pad neg allocated current pending gts trace) :
    BatchHexResult ops origin pad neg
      (fun _ after => BatchHexLive origin pad neg allocated current pending gts after)
      (formattingNativeWrite pointer byte index ((world, trace), heap)) := by
  exact live

private theorem batchHex_store {W V : Type} (ops : FormattingOps W V)
    (origin : V) (pad : JInt64) (neg : Bool) (allocated : FormattingStringValue V)
    (current : V) (pending : Bool) (gts : Nat) (pointer : FormattingPointer V)
    (byte : JInt .u8) (index : Sum JInt64 V)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchHexLive origin pad neg allocated current pending gts trace) :
    BatchHexResult ops origin pad neg
      (fun _ after => BatchHexLive origin pad neg allocated current pending gts after)
      (formattingStore (observeFormattingOps ops) pointer byte index ((world, trace), heap)) := by
  cases pointer with
  | other pointer =>
      exact batchHex_silent_call ops origin pad neg allocated current pending gts
        (.store pointer byte index) (ops.storeOther pointer byte index) world trace heap live
        (by batchHex_silent) (by intro value; rfl) (by intro error; rfl)
  | bytePointer pointer =>
      cases index with
      | inl index =>
          change BatchHexResult ops origin pad neg _
            (formattingStoreNative pointer byte index ((world, trace), heap))
          rw [batchFormattingStoreNative_run]
          exact live
      | inr index =>
          unfold formattingStore
          simp only [observeFormattingOps]
          cases route : ops.storeByteRoute index with
          | noMethod =>
              refine ⟨batchHex_live_core origin pad neg allocated current pending gts trace live,
                Or.inr ⟨live.2.2.2, Or.inr (Or.inr ⟨rfl, index, route⟩)⟩⟩
          | custom =>
              exact batchHex_silent_call ops origin pad neg allocated current pending gts
                (.customByteStore pointer byte index) (ops.customByteStore pointer byte index)
                world trace heap live (by batchHex_silent)
                (by intro value; rfl) (by intro error; rfl)
          | integer =>
              simp only [convert_self, batchHex_lift_ok, batchHex_pure_bind]
              apply batchHex_result_bind ops origin pad neg _ _ _
                (fun _ after => BatchHexLive origin pad neg allocated current pending gts after)
              · exact batchHex_silent_call ops origin pad neg allocated current pending gts
                  (.index index) (ops.toNativeIndex index) world trace heap live
                  (by batchHex_silent) (by intro value; rfl) (by intro error; rfl)
              · intro native afterWorld afterTrace afterHeap after
                exact batchHex_write ops origin pad neg allocated current pending gts
                  pointer byte native afterWorld afterTrace afterHeap after

private theorem batchHex_ge {W V : Type} (ops : FormattingOps W V)
    (origin : V) (pad : JInt64) (neg : Bool) (allocated : FormattingStringValue V)
    (current : V) (pending : Bool) (gts : Nat) (index : V)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchHexLive origin pad neg allocated current pending gts trace) :
    BatchHexResult ops origin pad neg
      (fun _ after => BatchHexLive origin pad neg allocated current pending gts after)
      ((observeFormattingOps ops).greaterEqual index (JuliaLean.base.int.lit .i64 2)
        ((world, trace), heap)) := by
  apply batchHex_silent_call ops origin pad neg allocated current pending gts
    (.ge index (JuliaLean.base.int.lit .i64 2))
    (ops.greaterEqual index (JuliaLean.base.int.lit .i64 2)) world trace heap live
  · intro outcome
    simp [BatchHexSilent, BatchHexLiteral, formattingInputs, formattingOutputs, formattingLowInputs,
      formattingStringOutputs, batchHexGts, show (JuliaLean.base.int.lit .i64 2).val = 2 from rfl]
  · intro value; rfl
  · intro error; rfl

private theorem batchHex_sub {W V : Type} (ops : FormattingOps W V)
    (origin : V) (pad : JInt64) (neg : Bool) (allocated : FormattingStringValue V)
    (current : V) (pending : Bool) (gts : Nat) (index : V) (amount : JInt64)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchHexLive origin pad neg allocated current pending gts trace) :
    BatchHexResult ops origin pad neg
      (fun _ after => BatchHexLive origin pad neg allocated current pending gts after)
      ((observeFormattingOps ops).subNative index amount ((world, trace), heap)) := by
  apply batchHex_silent_call ops origin pad neg allocated current pending gts
    (.value .subNative index (some (.native amount)))
    (ops.subNative index amount) world trace heap live
  · intro outcome
    cases outcome <;>
      simp [BatchHexSilent, BatchHexLiteral, formattingInputs, formattingOutputs, formattingLowInputs,
        formattingStringOutputs, batchHexGts]
  · intro value; rfl
  · intro error; rfl

private theorem batchHex_gt {W V : Type} (ops : FormattingOps W V)
    (origin : V) (pad : JInt64) (neg : Bool) (allocated : FormattingStringValue V)
    (current : V) (pending : Bool) (index : V)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchHexLive origin pad neg allocated current pending 0 trace) :
    BatchHexResult ops origin pad neg
      (fun _ after => BatchHexLive origin pad neg allocated current pending 1 after)
      ((observeFormattingOps ops).greaterBool index neg ((world, trace), heap)) := by
  have frame : ∀ outcome, BatchHexFrame origin pad neg 1 (trace ++ [.gt index neg outcome]) := by
    intro outcome
    exact batchHex_frame_append origin pad neg 0 1 trace (.gt index neg outcome)
      live.1 rfl rfl (by decide) rfl
  have thread : ∀ outcome, BatchHexThread origin current pending (trace ++ [.gt index neg outcome]) := by
    intro outcome
    simpa [BatchHexThread, formattingLowInputs, formattingInputs, formattingOutputs,
      List.filterMap_append] using live.2.1
  simp only [observeFormattingOps, batchFormattingRecord_run]
  cases ops.greaterBool index neg (world, heap) with
  | none => trivial
  | some result =>
      cases result with
      | error pair =>
          rcases pair with ⟨error, afterWorld, afterHeap⟩
          exact ⟨⟨⟨1, frame _⟩, batchHex_thread_weak origin current pending _ (thread _)⟩,
            batchHex_error_last ops trace _ error live.2.2.2 rfl⟩
      | ok pair =>
          rcases pair with ⟨value, afterWorld, afterHeap⟩
          exact ⟨frame _, thread _,
            by simpa [formattingStringOutputs, List.filterMap_append] using live.2.2.1,
            by simpa [formattingError, List.filterMap_append] using live.2.2.2⟩

private def batchHexPairStep {W V : Type} (ops : FormattingOps W V)
    (pointer : FormattingPointer V) (state : V × V) :
    JuliaLean.base.io.M (FormattingWorld W) (Sum (V × V) (V × V)) := do
  let (x, i) := state
  if ← ops.greaterEqual i (JuliaLean.base.int.lit .i64 2) then
    let byte ← formattingLowByte ops x
    let d1 := JuliaLean.base.int.shr_BitUnsigned_BitUnsigned byte (JuliaLean.base.int.lit .u8 4)
    let d2 := JuliaLean.base.int.band byte (JuliaLean.base.int.lit .u8 15)
    let left := formattingHexDigit d1
    let i1 ← ops.subNative i (JuliaLean.base.int.lit .i64 1)
    formattingStore ops pointer left (.inr i1)
    formattingStore ops pointer (formattingHexDigit d2) (.inr i)
    let x ← ops.shiftRight x (JuliaLean.base.int.lit .u8 8)
    let i ← ops.subNative i (JuliaLean.base.int.lit .i64 2)
    pure (.inr (x, i))
  else pure (.inl (x, i))

private theorem batchHex_pair_step {W V : Type} (ops : FormattingOps W V)
    (origin : V) (pad : JInt64) (neg : Bool) (allocated : FormattingStringValue V)
    (current index : V) (pointer : FormattingPointer V)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchHexLive origin pad neg allocated current false 0 trace) :
    BatchHexResult ops origin pad neg
      (fun result after => match result with
        | .inl (next, _) => BatchHexLive origin pad neg allocated next false 0 after
        | .inr (next, _) => BatchHexLive origin pad neg allocated next false 0 after)
      (batchHexPairStep (observeFormattingOps ops) pointer (current, index)
        ((world, trace), heap)) := by
  unfold batchHexPairStep
  apply batchHex_result_bind ops origin pad neg _ _ _
    (fun _ after => BatchHexLive origin pad neg allocated current false 0 after)
  · exact batchHex_ge ops origin pad neg allocated current false 0 index world trace heap live
  · intro condition w1 tr1 hp1 h1
    cases condition with
    | false => exact h1
    | true =>
        dsimp only [ite_true]
        apply batchHex_result_bind ops origin pad neg _ _ _
          (fun _ after => BatchHexLive origin pad neg allocated current true 0 after)
        · exact batchHex_low ops origin pad neg allocated current 0 w1 tr1 hp1 h1
        · intro byte w2 tr2 hp2 h2
          apply batchHex_result_bind ops origin pad neg _ _ _
            (fun _ after => BatchHexLive origin pad neg allocated current true 0 after)
          · exact batchHex_sub ops origin pad neg allocated current true 0 index
              (JuliaLean.base.int.lit .i64 1) w2 tr2 hp2 h2
          · intro i1 w3 tr3 hp3 h3
            apply batchHex_result_bind ops origin pad neg _ _ _
              (fun _ after => BatchHexLive origin pad neg allocated current true 0 after)
            · exact batchHex_store ops origin pad neg allocated current true 0 pointer _ (.inr i1)
                w3 tr3 hp3 h3
            · intro ignored1 w4 tr4 hp4 h4
              apply batchHex_result_bind ops origin pad neg _ _ _
                (fun _ after => BatchHexLive origin pad neg allocated current true 0 after)
              · exact batchHex_store ops origin pad neg allocated current true 0 pointer _ (.inr index)
                  w4 tr4 hp4 h4
              · intro ignored2 w5 tr5 hp5 h5
                apply batchHex_result_bind ops origin pad neg _ _ _
                  (fun next after => BatchHexLive origin pad neg allocated next false 0 after)
                · exact batchHex_shift ops origin pad neg allocated current 0 w5 tr5 hp5 h5
                · intro next w6 tr6 hp6 h6
                  apply batchHex_result_bind ops origin pad neg _ _ _
                    (fun _ after => BatchHexLive origin pad neg allocated next false 0 after)
                  · exact batchHex_sub ops origin pad neg allocated next false 0 index
                      (JuliaLean.base.int.lit .i64 2) w6 tr6 hp6 h6
                  · intro nextIndex w7 tr7 hp7 h7
                    exact h7

private theorem batchHex_pair_loop {W V : Type} (ops : FormattingOps W V)
    (origin : V) (pad : JInt64) (neg : Bool) (allocated : FormattingStringValue V)
    (current index : V) (pointer : FormattingPointer V)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchHexLive origin pad neg allocated current false 0 trace) :
    BatchHexResult ops origin pad neg
      (fun result after => BatchHexLive origin pad neg allocated result.1 false 0 after)
      (JuliaLean.base.io.whileLoop (batchHexPairStep (observeFormattingOps ops) pointer)
        (current, index) ((world, trace), heap)) := by
  let invariant := fun (state : V × V) (w : FormattingWorld (W × List (FormattingEvent V))) =>
    BatchHexLive origin pad neg allocated state.1 false 0 w.1.2
  let post := fun result => BatchHexResult ops origin pad neg
    (fun (state : V × V) after => BatchHexLive origin pad neg allocated state.1 false 0 after) (some result)
  cases run : JuliaLean.base.io.whileLoop
      (batchHexPairStep (observeFormattingOps ops) pointer) (current, index) ((world, trace), heap) with
  | none => trivial
  | some result =>
      apply ioWhileLoop_invariant _ invariant post _ (current, index) ((world, trace), heap) result run live
      intro state w initial
      rcases state with ⟨value, counter⟩
      rcases w with ⟨⟨w, tr⟩, hp⟩
      have step := batchHex_pair_step ops origin pad neg allocated value counter pointer w tr hp initial
      cases hstep : batchHexPairStep (observeFormattingOps ops) pointer (value, counter) ((w, tr), hp) with
      | none => trivial
      | some result =>
          rw [hstep] at step
          cases result with
          | error pair => exact step
          | ok pair =>
              rcases pair with ⟨sum, after⟩
              cases sum with
              | inl value => exact step
              | inr value => exact step

private def BatchHexSuccess {V : Type} (origin : V) (pad : JInt64) (neg : Bool)
    (value : FormattingStringValue V) (trace : List (FormattingEvent V)) : Prop :=
  BatchHexCore origin pad neg trace ∧
  formattingStringOutputs trace = [value] ∧ trace.filterMap formattingError = []

private theorem batchHex_finish {W V : Type} (ops : FormattingOps W V)
    (origin : V) (pad : JInt64) (neg : Bool) (allocated : FormattingStringValue V)
    (current : V) (pending : Bool) (gts : Nat) (pointer : FormattingPointer V)
    (world : W) (trace : List (FormattingEvent V)) (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchHexLive origin pad neg allocated current pending gts trace) :
    BatchHexResult ops origin pad neg (BatchHexSuccess origin pad neg)
      ((do if neg then
             formattingStore (observeFormattingOps ops) pointer (JuliaLean.base.int.lit .u8 0x2d)
               (.inl (JuliaLean.base.int.lit .i64 1))
           pure allocated) ((world, trace), heap)) := by
  cases neg with
  | false =>
      exact ⟨batchHex_live_core origin pad false allocated current pending gts trace live,
        live.2.2.1, live.2.2.2⟩
  | true =>
      dsimp only [ite_true]
      apply batchHex_result_bind ops origin pad true _ _ _
        (fun _ after => BatchHexLive origin pad true allocated current pending gts after)
      · exact batchHex_store ops origin pad true allocated current pending gts pointer
          (JuliaLean.base.int.lit .u8 0x2d) (.inl (JuliaLean.base.int.lit .i64 1))
          world trace heap live
      · intro ignored afterWorld afterTrace afterHeap after
        exact ⟨batchHex_live_core origin pad true allocated current pending gts afterTrace after,
          after.2.2.1, after.2.2.2⟩

private def batchHexTail {W V : Type} (ops : FormattingOps W V)
    (allocated : FormattingStringValue V) (current index : V) (neg : Bool) :
    JuliaLean.base.io.M (FormattingWorld W) (FormattingStringValue V) := do
  let pointer ← formattingPointer ops allocated
  let (x, i) ← JuliaLean.base.io.whileLoop (batchHexPairStep ops pointer) (current, index)
  if ← ops.greaterBool i neg then
    let byte ← formattingLowByte ops x
    let d := JuliaLean.base.int.band byte (JuliaLean.base.int.lit .u8 15)
    formattingStore ops pointer (formattingHexDigit d) (.inr i)
  if neg then
    formattingStore ops pointer (JuliaLean.base.int.lit .u8 0x2d) (.inl (JuliaLean.base.int.lit .i64 1))
  pure allocated

private theorem batchHex_tail {W V : Type} (ops : FormattingOps W V)
    (origin : V) (pad : JInt64) (neg : Bool) (allocated : FormattingStringValue V)
    (current index : V) (world : W) (trace : List (FormattingEvent V))
    (heap : JuliaLean.base.pointer.ByteHeap)
    (live : BatchHexLive origin pad neg allocated current false 0 trace) :
    BatchHexResult ops origin pad neg (BatchHexSuccess origin pad neg)
      (batchHexTail (observeFormattingOps ops) allocated current index neg ((world, trace), heap)) := by
  unfold batchHexTail
  apply batchHex_result_bind ops origin pad neg _ _ _
    (fun _ after => BatchHexLive origin pad neg allocated current false 0 after)
  · exact batchHex_pointer ops origin pad neg allocated current false 0 world trace heap live
  · intro pointer w1 tr1 hp1 h1
    apply batchHex_result_bind ops origin pad neg _ _ _
      (fun result after => BatchHexLive origin pad neg allocated result.1 false 0 after)
    · exact batchHex_pair_loop ops origin pad neg allocated current index pointer w1 tr1 hp1 h1
    · rintro ⟨next, counter⟩ w2 tr2 hp2 h2
      apply batchHex_result_bind ops origin pad neg _ _ _
        (fun _ after => BatchHexLive origin pad neg allocated next false 1 after)
      · exact batchHex_gt ops origin pad neg allocated next false counter w2 tr2 hp2 h2
      · intro condition w3 tr3 hp3 h3
        cases condition with
        | false =>
            exact batchHex_finish ops origin pad neg allocated next false 1 pointer w3 tr3 hp3 h3
        | true =>
            simp only [ite_true, batchHex_bind_assoc]
            apply batchHex_result_bind ops origin pad neg _ _ _
              (fun _ after => BatchHexLive origin pad neg allocated next true 1 after)
            · exact batchHex_low ops origin pad neg allocated next 1 w3 tr3 hp3 h3
            · intro byte w4 tr4 hp4 h4
              apply batchHex_result_bind ops origin pad neg _ _ _
                (fun _ after => BatchHexLive origin pad neg allocated next true 1 after)
              · exact batchHex_store ops origin pad neg allocated next true 1 pointer _ (.inr counter)
                  w4 tr4 hp4 h4
              · intro ignored w5 tr5 hp5 h5
                exact batchHex_finish ops origin pad neg allocated next true 1 pointer w5 tr5 hp5 h5

private theorem batchHex_source {W V : Type} (ops : FormattingOps W V)
    (origin : V) (pad : JInt64) (neg : Bool) :
    hexUnsigned ops origin pad neg = (do
      let top ← ops.topBit origin
      let top ← ops.addNative top (JuliaLean.base.int.lit .i64 3)
      let width ← ops.divNative top (JuliaLean.base.int.lit .i64 4)
      let width ← ops.maxPad pad width
      let count ← ops.addBool neg width
      let allocated ← formattingStringN ops count
      batchHexTail ops allocated origin count neg) := rfl

local macro "batchHex_header_simp" : tactic => `(tactic|
  first
  | rfl
  | simp [BatchHexLive, BatchHexFrame, BatchHexThread, BatchHexWeak,
      BatchHexLiteral, batchHexGts, formattingInputs, formattingOutputs,
      formattingLowInputs, formattingStringOutputs, formattingError,
      List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      show (JuliaLean.base.int.lit .i64 3).val = 3 from rfl,
      show (JuliaLean.base.int.lit .i64 4).val = 4 from rfl])

local macro "batchHex_header_error" : tactic => `(tactic|
  (try simp only [io_bind, io_pure, io_throw, BatchHexResult,
      List.nil_append, List.cons_append, Prod.fst, Prod.snd]
   refine ⟨⟨⟨0, ?_⟩, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
   all_goals batchHex_header_simp))

local macro "batchHex_header_call " "(" action:term ")"
    value:ident world:ident heap:ident : tactic => `(tactic|
  (try simp only [io_bind, io_pure, batchFormattingRecord_run,
      List.nil_append, List.cons_append, Prod.fst, Prod.snd]
   rcases ($action) with _ | (⟨_, $world, $heap⟩ | ⟨$value, $world, $heap⟩)
   · exact True.intro
   · batchHex_header_error))

private theorem batchHex_execution {W V : Type} (ops : FormattingOps W V)
    (origin : V) (pad : JInt64) (neg : Bool) (world : FormattingWorld W) :
    BatchHexResult ops origin pad neg (BatchHexSuccess origin pad neg)
      (hexUnsigned (observeFormattingOps ops) origin pad neg ((world.1, []), world.2)) := by
  rw [batchHex_source]
  simp only [observeFormattingOps]
  batchHex_header_call (ops.topBit origin world) top1 w1 hp1
  batchHex_header_call (ops.addNative top1 (JuliaLean.base.int.lit .i64 3) (w1, hp1)) top2 w2 hp2
  batchHex_header_call (ops.divNative top2 (JuliaLean.base.int.lit .i64 4) (w2, hp2)) width1 w3 hp3
  batchHex_header_call (ops.maxPad pad width1 (w3, hp3)) width2 w4 hp4
  batchHex_header_call (ops.addBool neg width2 (w4, hp4)) count w5 hp5
  unfold formattingStringN
  simp only [observeFormattingOps]
  cases route : ops.stringRoute count with
  | noMethod =>
      simp only [io_bind, io_throw, BatchHexResult]
      refine ⟨⟨⟨0, ?_⟩, ?_⟩,
        Or.inr ⟨?_, Or.inr (Or.inl ⟨rfl, count, ?_, route⟩)⟩⟩
      all_goals batchHex_header_simp
  | custom =>
      batchHex_header_call (ops.customString count (w5, hp5)) allocated w6 hp6
      apply batchHex_tail ops origin pad neg allocated origin count w6 _ hp6
      batchHex_header_simp
  | integer =>
      unfold JuliaLean.base.strings.string.stringN
      batchHex_header_call (ops.toCsize count (w5, hp5)) size w6 hp6
      batchHex_header_call (ops.allocateString size (w6, hp6)) allocated w7 hp7
      simp only [io_bind, io_pure]
      apply batchHex_tail ops origin pad neg (.string allocated) origin count w7 _ hp7
      batchHex_header_simp

private theorem batchHex_spec : HexFormattingOpenAccounting := by
  intro W V ops origin pad neg world
  have execution := batchHex_execution ops origin pad neg world
  cases run : hexUnsigned (observeFormattingOps ops) origin pad neg ((world.1, []), world.2) with
  | none => trivial
  | some result =>
      rw [run] at execution
      cases result with
      | error pair =>
          rcases pair with ⟨error, ⟨afterWorld, trace⟩, afterHeap⟩
          rcases execution with ⟨⟨⟨gts, top, count, bound, literals⟩, weak⟩, terminal⟩
          rcases weak with ⟨low, shifted, firstBound, secondBound⟩
          refine ⟨top, low, shifted, firstBound, secondBound, ?_, ?_, ?_, ?_, ?_, ?_, ?_, terminal⟩
          · change (batchHexGts trace).length ≤ 1
            rw [count]
            exact bound
          · intro value flag outcome member
            exact literals (.gt value flag outcome) member
          · intro value n outcome member
            exact literals (.ge value n outcome) member
          · intro value n outcome member
            exact literals (.value .shift value (some (.byte n)) outcome) member
          · intro value n outcome member
            exact literals (.value .addNative value (some (.native n)) outcome) member
          · intro value n outcome member
            exact literals (.value .divNative value (some (.native n)) outcome) member
          · intro value n outcome member
            exact literals (.value .maxPad value (some (.native n)) outcome) member
      | ok pair =>
          rcases pair with ⟨value, ⟨afterWorld, trace⟩, afterHeap⟩
          rcases execution with ⟨⟨⟨gts, top, count, bound, literals⟩, weak⟩, allocated, clean⟩
          rcases weak with ⟨low, shifted, firstBound, secondBound⟩
          refine ⟨top, low, shifted, firstBound, secondBound, ?_, ?_, ?_, ?_, ?_, ?_, ?_, allocated, clean⟩
          · change (batchHexGts trace).length ≤ 1
            rw [count]
            exact bound
          · intro input flag outcome member
            exact literals (.gt input flag outcome) member
          · intro input n outcome member
            exact literals (.ge input n outcome) member
          · intro input n outcome member
            exact literals (.value .shift input (some (.byte n)) outcome) member
          · intro input n outcome member
            exact literals (.value .addNative input (some (.native n)) outcome) member
          · intro input n outcome member
            exact literals (.value .divNative input (some (.native n)) outcome) member
          · intro input n outcome member
            exact literals (.value .maxPad input (some (.native n)) outcome) member

end JuliaLean.Proofs.base.intfuncs.Models2Group16

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

theorem formattingOpenAccounting_proven : FormattingOpenAccounting := by
  apply batchFmt_accounting

theorem hexFormattingOpenAccounting_proven : HexFormattingOpenAccounting := by
  apply batchHex_spec

end JuliaLean.Proofs.base.intfuncs.Models2Group16
