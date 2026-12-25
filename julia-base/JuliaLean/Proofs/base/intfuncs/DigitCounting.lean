import JuliaLean.Proofs.base.intfuncs
import JuliaLean.Proofs.base.intfuncs.CausalChain

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean JuliaLean.Reasonable JuliaLean.base.intfuncs
open JuliaLean.base.intfuncs.Models2Group16

local instance : LawfulBEq DigitCall where
  eq_of_beq := by deriving_LawfulEq_tactic
  rfl := by intro a; cases a <;> rfl

private theorem batchDigitCalls_singleton {W C P S : Type}
    (query : DigitCall) (event : DigitEvent W C P S) :
    digitCalls query [event] = if event.call = query then [event] else [] := by
  simp only [digitCalls, List.filter_cons, beq_iff_eq, List.filter_nil]

attribute [local simp] batchDigitCalls_singleton
attribute [local simp] List.filter_cons List.filterMap_cons Except.toOption


private def BatchDigitWorlds {W C P S : Type} (initial final : W)
    (trace : List (DigitEvent W C P S)) : Prop :=
  trace.map DigitEvent.before ++ [final] = initial :: trace.map DigitEvent.after

private theorem batchDigitWorlds_last_some {W C P S : Type} :
    ∀ (initial final : W) (event : DigitEvent W C P S) (rest : List (DigitEvent W C P S)),
      BatchDigitWorlds initial final (event :: rest) →
        ((event :: rest).getLast?.map DigitEvent.after) = some final
  | initial, final, event, [], h => by
      have hv : final = event.after := (List.cons.inj (List.cons.inj h).2).1
      change some event.after = some final
      exact congrArg some hv.symm
  | initial, final, event, next :: rest, h => by
      have ht : BatchDigitWorlds event.after final (next :: rest) := (List.cons.inj h).2
      simpa using batchDigitWorlds_last_some event.after final next rest ht

private theorem batchDigitWorlds_last {W C P S : Type} (initial final : W)
    (trace : List (DigitEvent W C P S))
    (h : BatchDigitWorlds initial final trace) :
    final = (trace.getLast?.map DigitEvent.after).getD initial := by
  cases trace with
  | nil => exact (List.cons.inj h).1
  | cons event rest =>
      rw [batchDigitWorlds_last_some initial final event rest h]
      rfl

private theorem batchDigitWorlds_accounting {W C P S : Type} (initial final : W)
    (trace : List (DigitEvent W C P S)) (h : BatchDigitWorlds initial final trace) :
    DigitWorldAccounting initial final trace := by
  refine ⟨?_, batchDigitWorlds_last initial final trace h⟩
  calc
    trace.map DigitEvent.before =
        (trace.map DigitEvent.before ++ [final]).take (trace.map DigitEvent.before).length :=
      (take_length_append_singleton _ _).symm
    _ = (initial :: trace.map DigitEvent.after).take (trace.map DigitEvent.before).length :=
      congrArg (List.take (trace.map DigitEvent.before).length) h
    _ = (initial :: trace.map DigitEvent.after).take trace.length := by rw [List.length_map]

private theorem batchDigitWorlds_append {W C P S : Type} (initial current next : W)
    (trace : List (DigitEvent W C P S)) (call : DigitCall) (arguments : List (DigitAtom C P S))
    (outcome : Except JuliaLean.base.io.Error (DigitAtom C P S))
    (h : BatchDigitWorlds initial current trace) :
    BatchDigitWorlds initial next (trace ++ [⟨call, arguments, current, outcome, next⟩]) := by
  simpa [BatchDigitWorlds, List.append_assoc] using congrArg (fun xs => xs ++ [next]) h

private theorem batchDigitCalls_append {W C P S : Type} (call : DigitCall)
    (xs ys : List (DigitEvent W C P S)) :
    digitCalls call (xs ++ ys) = digitCalls call xs ++ digitCalls call ys := by
  simp only [digitCalls, List.filter_append]

private theorem batchDigitValues_append {W C P S : Type} (call : DigitCall)
    (xs ys : List (DigitEvent W C P S)) :
    digitValues call (xs ++ ys) = digitValues call xs ++ digitValues call ys := by
  simp only [digitValues, digitOutputs, batchDigitCalls_append, List.filterMap_append]

private theorem batchDigitBooleans_append {W C P S : Type} (call : DigitCall)
    (xs ys : List (DigitEvent W C P S)) :
    digitBooleans call (xs ++ ys) = digitBooleans call xs ++ digitBooleans call ys := by
  simp only [digitBooleans, digitOutputs, batchDigitCalls_append, List.filterMap_append]

private theorem batchDigitErrors_append {W C P S : Type}
    (xs ys : List (DigitEvent W C P S)) :
    digitErrors (xs ++ ys) = digitErrors xs ++ digitErrors ys := by
  simp only [digitErrors, List.filterMap_append]

private theorem batchDigitErrors_error {W C P S : Type}
    (call : DigitCall) (arguments : List (DigitAtom C P S))
    (before after : W) (error : JuliaLean.base.io.Error) :
    digitErrors [⟨call, arguments, before, .error error, after⟩] = [error] := rfl

private theorem batchDigitErrors_ok {W C P S : Type}
    (call : DigitCall) (arguments : List (DigitAtom C P S))
    (before after : W) (result : DigitAtom C P S) :
    digitErrors [⟨call, arguments, before, .ok result, after⟩] = [] := rfl

attribute [local simp] batchDigitErrors_error batchDigitErrors_ok

private theorem batchHead_append {A : Type} (xs ys : List A) (value : A)
    (h : xs.head? = some value) : (xs ++ ys).head? = some value := by
  cases xs <;> simp_all

private def BatchDNTrace {W C P S : Type} (initial final : DecimalWorld W)
    (x b : DigitValue C) (trace : List (DigitEvent (DecimalWorld W) C P S)) : Prop :=
  (∀ call, call ∈ [DigitCall.negBase, .floorDiv, .signed, .neg] →
    (digitCalls call trace).length ≤ 1) ∧
  BatchCausalChain (DigitNegativeCausal x b) [] trace ∧
  BatchDigitWorlds initial final trace

private theorem batchDNTrace_append {W C P S : Type} (initial current next : DecimalWorld W)
    (x b : DigitValue C) (trace : List (DigitEvent (DecimalWorld W) C P S))
    (call : DigitCall) (arguments : List (DigitAtom C P S))
    (outcome : Except JuliaLean.base.io.Error (DigitAtom C P S))
    (htrace : BatchDNTrace initial current x b trace)
    (hcall : call = .notEqual ∨ call = .ceilDiv)
    (hcausal : DigitNegativeCausal x b trace ⟨call, arguments, current, outcome, next⟩) :
    BatchDNTrace initial next x b
      (trace ++ [⟨call, arguments, current, outcome, next⟩]) := by
  rcases htrace with ⟨hbudget, hchain, hworld⟩
  refine ⟨?_, ?_, batchDigitWorlds_append initial current next trace call arguments outcome hworld⟩
  · intro query hquery
    have hb := hbudget query hquery
    rw [batchDigitCalls_append, List.length_append, batchDigitCalls_singleton]
    rcases hcall with rfl | rfl <;> cases query <;>
      simp_all
  · apply batchCausal_append_one (DigitNegativeCausal x b) [] trace _ hchain
    simpa using hcausal

private def BatchDNInvariant {W C P S : Type} (initial : DecimalWorld W)
    (x b : DigitValue C) (first : Bool) :
    (DigitValue C × JInt64) →
      DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S)) → Prop
  | (current, count), ((world, trace), table) =>
      BatchDNTrace initial (world, table) x b trace ∧ digitErrors trace = [] ∧
      (digitIsUnsigned x = true → (digitBooleans .notEqual trace).head? = some first) ∧
      digitNegativeCurrent x trace = current ∧
      count.val = wrapInt .i64 ((digitValues .ceilDiv trace).length +
        (if digitIsUnsigned x && first then 1 else 0))

private def BatchDNPost {W C P S : Type} (initial : DecimalWorld W) (x b : DigitValue C) :
    Except
      (JuliaLean.base.io.Error × DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S)))
      (JInt64 × DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S))) → Prop
  | .error (error, ((world, trace), table)) =>
      (1 ≤ (digitCalls .notEqual trace).length ∧
        (∀ call, call ∈ [DigitCall.negBase, .floorDiv, .signed, .neg] →
          (digitCalls call trace).length ≤ 1) ∧
        (∀ before event after, trace = before ++ event :: after →
          DigitNegativeCausal x b before event)) ∧
      DigitWorldAccounting initial (world, table) trace ∧ DigitNegativeTerminal x trace (.error error)
  | .ok (count, ((world, trace), table)) =>
      (1 ≤ (digitCalls .notEqual trace).length ∧
        (∀ call, call ∈ [DigitCall.negBase, .floorDiv, .signed, .neg] →
          (digitCalls call trace).length ≤ 1) ∧
        (∀ before event after, trace = before ++ event :: after →
          DigitNegativeCausal x b before event)) ∧
      DigitWorldAccounting initial (world, table) trace ∧
      DigitNegativeTerminal x trace (.ok (.native .i64 count))

private theorem batchDNPost_intro {W C P S : Type} (initial final : DecimalWorld W)
    (x b : DigitValue C) (trace : List (DigitEvent (DecimalWorld W) C P S))
    (htrace : BatchDNTrace initial final x b trace)
    (hcount : 1 ≤ (digitCalls .notEqual trace).length) :
    (1 ≤ (digitCalls .notEqual trace).length ∧
      (∀ call, call ∈ [DigitCall.negBase, .floorDiv, .signed, .neg] →
        (digitCalls call trace).length ≤ 1) ∧
      (∀ before event after, trace = before ++ event :: after →
        DigitNegativeCausal x b before event)) ∧
      DigitWorldAccounting initial final trace := by
  rcases htrace with ⟨hbudget, hchain, hworld⟩
  exact ⟨⟨hcount, hbudget, batchCausal_sound _ _ hchain⟩,
    batchDigitWorlds_accounting initial final trace hworld⟩

private theorem batchDNIncrement (count : JInt64) (n delta : Int)
    (hcount : count.val = wrapInt .i64 (n + delta)) :
    (JuliaLean.base.int.add count (JuliaLean.base.int.lit .i64 1)).val =
      wrapInt .i64 ((n + 1) + delta) := by
  rw [JuliaLean.base.int.add, JuliaLean.Proofs.base.int.add_int_val,
    hcount, show (JuliaLean.base.int.lit .i64 1).val = 1 from rfl,
    JuliaLean.Proofs.base.int.wrapInt_add_left]
  congr 1
  omega

private theorem batchDigitObserveDecimal_run {W C P S R : Type}
    (call : DigitCall) (arguments : List (DigitAtom C P S))
    (encode : R → DigitAtom C P S) (action : JuliaLean.base.io.M (DecimalWorld W) R)
    (world : W) (trace : List (DigitEvent (DecimalWorld W) C P S)) (table : DecimalTable) :
    digitObserveDecimal call arguments encode action ((world, trace), table) =
      match action (world, table) with
      | none => none
      | some (.ok (value, (next, nextTable))) =>
          some (.ok (value, ((next,
            trace ++ [⟨call, arguments, (world, table), .ok (encode value), (next, nextTable)⟩]), nextTable)))
      | some (.error (error, (next, nextTable))) =>
          some (.error (error, ((next,
            trace ++ [⟨call, arguments, (world, table), .error error, (next, nextTable)⟩]), nextTable))) := rfl

private def batchDNStep {W C : Type} (ops : DigitNegativeOps W C) (b : DigitValue C)
    (state : DigitValue C × JInt64) :
    JuliaLean.base.io.M (DecimalWorld W) (Sum JInt64 (DigitValue C × JInt64)) := do
  if ← ops.notEqual state.1 (JuliaLean.base.int.lit .i64 0) then
    let next ← ops.ceilDiv state.1 b
    let count := JuliaLean.base.int.add state.2 (JuliaLean.base.int.lit .i64 1)
    pure (.inr (next, count))
  else pure (.inl state.2)

private theorem batchDNStep_preserves {W C P S : Type} (ops : DigitNegativeOps W C)
    (initial : DecimalWorld W) (x b : DigitValue C) (first : Bool) :
    ∀ state currentWorld, BatchDNInvariant initial x b first state currentWorld →
      match batchDNStep (observeDigitNegativeOps (P := P) (S := S) ops) b state currentWorld with
      | none => True
      | some (.error failure) => BatchDNPost initial x b (.error failure)
      | some (.ok (.inl count, nextWorld)) => BatchDNPost initial x b (.ok (count, nextWorld))
      | some (.ok (.inr next, nextWorld)) => BatchDNInvariant initial x b first next nextWorld := by
  rintro ⟨current, count⟩ ⟨⟨world, trace⟩, table⟩
    ⟨htrace, herr, hfirst, hcurrent, hcount⟩
  unfold batchDNStep observeDigitNegativeOps
  simp only [io_bind, batchDigitObserveDecimal_run]
  cases ht : ops.notEqual current (JuliaLean.base.int.lit .i64 0) (world, table) with
  | none => trivial
  | some result =>
      cases result with
      | error pair =>
          rcases pair with ⟨error, next, nextTable⟩
          let event : DigitEvent (DecimalWorld W) C P S :=
            ⟨.notEqual, [.value current, .native (JuliaLean.base.int.lit .i64 0)],
              (world, table), .error error, (next, nextTable)⟩
          have hcore : BatchDNTrace initial (next, nextTable) x b (trace ++ [event]) := by
            apply batchDNTrace_append initial (world, table) (next, nextTable) x b trace
              .notEqual _ (.error error) htrace (Or.inl rfl)
            change ([.value current, .native (JuliaLean.base.int.lit .i64 0)] :
              List (DigitAtom C P S)) =
                [.value (digitNegativeCurrent x trace), .native (JuliaLean.base.int.lit .i64 0)]
            rw [hcurrent]
          have hlength : 1 ≤ (digitCalls .notEqual (trace ++ [event])).length := by
            simp [batchDigitCalls_append, event]
          obtain ⟨hi, hw⟩ := batchDNPost_intro initial (next, nextTable) x b _ hcore hlength
          refine ⟨hi, hw, ?_⟩
          exact ⟨by simp only [batchDigitErrors_append, herr, event, batchDigitErrors_error,
            List.nil_append], event, by rw [List.getLast?_append]; rfl, rfl⟩
      | ok pair =>
          rcases pair with ⟨test, next, nextTable⟩
          let event : DigitEvent (DecimalWorld W) C P S :=
            ⟨.notEqual, [.value current, .native (JuliaLean.base.int.lit .i64 0)],
              (world, table), .ok (.boolean test), (next, nextTable)⟩
          have hcore : BatchDNTrace initial (next, nextTable) x b (trace ++ [event]) := by
            apply batchDNTrace_append initial (world, table) (next, nextTable) x b trace
              .notEqual _ (.ok (.boolean test)) htrace (Or.inl rfl)
            change ([.value current, .native (JuliaLean.base.int.lit .i64 0)] :
              List (DigitAtom C P S)) =
                [.value (digitNegativeCurrent x trace), .native (JuliaLean.base.int.lit .i64 0)]
            rw [hcurrent]
          have hlength : 1 ≤ (digitCalls .notEqual (trace ++ [event])).length := by
            simp [batchDigitCalls_append, event]
          have herrT : digitErrors (trace ++ [event]) = [] := by
            simp only [batchDigitErrors_append, herr, event, batchDigitErrors_ok, List.nil_append]
          have hfirstT : digitIsUnsigned x = true →
              (digitBooleans .notEqual (trace ++ [event])).head? = some first := by
            intro hu
            rw [batchDigitBooleans_append]
            exact batchHead_append _ _ first (hfirst hu)
          have hcurrentT : digitNegativeCurrent x (trace ++ [event]) = current := by
            simpa [digitNegativeCurrent, batchDigitValues_append, digitValues,
              digitOutputs, digitCalls, event] using hcurrent
          cases test with
          | false =>
              simp only [Bool.false_eq_true, ite_false, io_pure]
              obtain ⟨hi, hw⟩ := batchDNPost_intro initial (next, nextTable) x b _ hcore hlength
              refine ⟨hi, hw, herrT, count, event, rfl,
                by rw [List.getLast?_append]; rfl, rfl, rfl, ?_⟩
              have hdelta :
                  (if digitIsUnsigned x &&
                    ((digitBooleans .notEqual (trace ++ [event])).head?.getD false)
                    then (1 : Int) else 0) =
                  (if digitIsUnsigned x && first then (1 : Int) else 0) := by
                cases hu : digitIsUnsigned x with
                | false => simp [hu]
                | true => simp [hu, hfirstT hu]
              change count.val = wrapInt .i64 ((digitValues .ceilDiv (trace ++ [event])).length + _)
              rw [hdelta]
              simpa [batchDigitValues_append, digitValues, digitOutputs, digitCalls, event] using hcount
          | true =>
              simp only [ite_true, io_bind, batchDigitObserveDecimal_run]
              cases hc : ops.ceilDiv current b (next, nextTable) with
              | none => trivial
              | some result =>
                  cases result with
                  | error pair =>
                      rcases pair with ⟨error, final, finalTable⟩
                      let division : DigitEvent (DecimalWorld W) C P S :=
                        ⟨.ceilDiv, [.value current, .value b], (next, nextTable),
                          .error error, (final, finalTable)⟩
                      have hcoreD : BatchDNTrace initial (final, finalTable) x b
                          ((trace ++ [event]) ++ [division]) := by
                        apply batchDNTrace_append initial (next, nextTable) (final, finalTable)
                          x b (trace ++ [event]) .ceilDiv _ (.error error) hcore (Or.inr rfl)
                        constructor
                        · rw [batchDigitBooleans_append]
                          simp [event, digitBooleans, digitOutputs, digitCalls, Except.toOption]
                        · change ([.value current, .value b] : List (DigitAtom C P S)) =
                            [.value (digitNegativeCurrent x (trace ++ [event])), .value b]
                          rw [hcurrentT]
                      have hlengthD : 1 ≤ (digitCalls .notEqual
                          ((trace ++ [event]) ++ [division])).length := by
                        simpa [batchDigitCalls_append, digitCalls, division] using hlength
                      obtain ⟨hi, hw⟩ := batchDNPost_intro initial (final, finalTable) x b _ hcoreD hlengthD
                      refine ⟨hi, hw, ?_⟩
                      exact ⟨by
                        change digitErrors ((trace ++ [event]) ++ [division]) = [error]
                        rw [batchDigitErrors_append, herrT]
                        rfl, division,
                        by rw [List.getLast?_append]; rfl, rfl⟩
                  | ok pair =>
                      rcases pair with ⟨value, final, finalTable⟩
                      simp only [io_pure]
                      let division : DigitEvent (DecimalWorld W) C P S :=
                        ⟨.ceilDiv, [.value current, .value b], (next, nextTable),
                          .ok (.value value), (final, finalTable)⟩
                      have hcoreD : BatchDNTrace initial (final, finalTable) x b
                          ((trace ++ [event]) ++ [division]) := by
                        apply batchDNTrace_append initial (next, nextTable) (final, finalTable)
                          x b (trace ++ [event]) .ceilDiv _ (.ok (.value value)) hcore (Or.inr rfl)
                        constructor
                        · rw [batchDigitBooleans_append]
                          simp [event, digitBooleans, digitOutputs, digitCalls, Except.toOption]
                        · change ([.value current, .value b] : List (DigitAtom C P S)) =
                            [.value (digitNegativeCurrent x (trace ++ [event])), .value b]
                          rw [hcurrentT]
                      refine ⟨hcoreD, ?_, ?_, ?_, ?_⟩
                      · change digitErrors ((trace ++ [event]) ++ [division]) = []
                        rw [batchDigitErrors_append, herrT]
                        rfl
                      · intro hu
                        change (digitBooleans .notEqual ((trace ++ [event]) ++ [division])).head? = _
                        rw [batchDigitBooleans_append, show digitBooleans .notEqual [division] = [] from rfl,
                          List.append_nil]
                        exact hfirstT hu
                      · change digitNegativeCurrent x ((trace ++ [event]) ++ [division]) = value
                        unfold digitNegativeCurrent
                        rw [batchDigitValues_append, show digitValues .ceilDiv [division] = [value] from rfl]
                        rw [List.getLast?_append]
                        rfl
                      · have hinc := batchDNIncrement count (digitValues .ceilDiv trace).length
                          (if digitIsUnsigned x && first then 1 else 0) hcount
                        change _ = wrapInt .i64 ((digitValues .ceilDiv ((trace ++ [event]) ++ [division])).length + _)
                        rw [batchDigitValues_append, batchDigitValues_append,
                          show digitValues .ceilDiv [event] = [] from rfl, List.append_nil,
                          show digitValues .ceilDiv [division] = [value] from rfl]
                        simpa only [List.length_append, List.length_singleton, Int.natCast_add, Int.natCast_one] using hinc

private theorem batchDNLoop {W C P S : Type} (ops : DigitNegativeOps W C)
    (initial : DecimalWorld W) (x b : DigitValue C) (first : Bool)
    (state : DigitValue C × JInt64)
    (currentWorld : DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S)))
    (h : BatchDNInvariant initial x b first state currentWorld) :
    match JuliaLean.base.io.whileLoop
        (batchDNStep (observeDigitNegativeOps (P := P) (S := S) ops) b) state currentWorld with
    | none => True
    | some result => BatchDNPost initial x b result := by
  cases hrun : JuliaLean.base.io.whileLoop
      (batchDNStep (observeDigitNegativeOps (P := P) (S := S) ops) b) state currentWorld with
  | none => trivial
  | some result =>
      apply ioWhileLoop_invariant _ (BatchDNInvariant initial x b first)
        (BatchDNPost initial x b) _ state currentWorld result hrun h
      intro step world invariant
      have preserves := batchDNStep_preserves (P := P) (S := S) ops initial x b first
        step world invariant
      revert preserves
      cases batchDNStep (observeDigitNegativeOps (P := P) (S := S) ops) b step world with
      | none => exact id
      | some outcome =>
          cases outcome with
          | error _ => exact id
          | ok pair => rcases pair with ⟨choice, world⟩; cases choice <;> exact id

local macro "batch_dn_error" : tactic => `(tactic|
  (try simp only [io_bind, io_pure, List.nil_append, List.cons_append, Prod.fst, Prod.snd]
   refine ⟨⟨by simp [digitCalls, List.filter_cons], ?_, ?_⟩, ⟨rfl, rfl⟩, rfl, _, rfl, rfl⟩
   · intro call hcall
     cases call <;> simp_all [digitCalls, List.filter_cons]
   · apply batchCausal_sound
     simp_all [BatchCausalChain, DigitNegativeCausal, digitNegativeCurrent,
       digitBooleans, digitValues, digitOutputs, digitCalls, Except.toOption]))

local macro "batch_dn_call " "(" action:term ")"
    value:ident next:ident nextTable:ident : tactic => `(tactic|
  (try simp only [io_bind, io_pure, batchDigitObserveDecimal_run,
      List.nil_append, List.cons_append, Prod.fst, Prod.snd]
   rcases ($action) with _ | (⟨_, _, _⟩ | ⟨$value, $next, $nextTable⟩)
   · exact True.intro
   · batch_dn_error))

private theorem batchDigitNegative_polymorphic (W C P S : Type)
    (ops : DigitNegativeOps W C) (x b : DigitValue C) (world : W) (table : DecimalTable) :
    DigitDecimalExecution (digitsNegative (observeDigitNegativeOps (P := P) (S := S) ops) x b)
      world table
      (fun trace => 1 ≤ (digitCalls .notEqual trace).length ∧
        (∀ call, call ∈ [DigitCall.negBase, .floorDiv, .signed, .neg] → (digitCalls call trace).length ≤ 1) ∧
        (∀ before event after, trace = before ++ event :: after → DigitNegativeCausal x b before event))
      (DigitNegativeTerminal x) := by
  unfold DigitDecimalExecution digitsNegative
  let observed := observeDigitNegativeOps (P := P) (S := S) ops
  have step : (fun (state : DigitValue C × JInt64) => do
      if ← observed.notEqual state.1 (JuliaLean.base.int.lit .i64 0) then
        let next ← observed.ceilDiv state.1 b
        pure (.inr (next, JuliaLean.base.int.add state.2 (JuliaLean.base.int.lit .i64 1)))
      else pure (.inl state.2) : _ → JuliaLean.base.io.M _ (Sum JInt64 (DigitValue C × JInt64))) =
      batchDNStep observed b := rfl
  rw [step]
  cases hunsigned : digitIsUnsigned x with
  | false =>
      simp only [Bool.false_eq_true, ite_false, io_bind, io_pure]
      have hi : BatchDNInvariant (P := P) (S := S) (world, table) x b false
          (x, JuliaLean.base.int.lit .i64 0) ((world, []), table) := by
        refine ⟨⟨?_, trivial, rfl⟩, rfl, ?_, rfl, ?_⟩
        · intro call hcall; simp [digitCalls]
        · intro hu; rw [hunsigned] at hu; cases hu
        · rw [hunsigned]; rfl
      have hloop := batchDNLoop ops (world, table) x b false
        (x, JuliaLean.base.int.lit .i64 0) ((world, []), table) hi
      cases hl : JuliaLean.base.io.whileLoop
          (batchDNStep (observeDigitNegativeOps (P := P) (S := S) ops) b)
          (x, JuliaLean.base.int.lit .i64 0) ((world, []), table) with
      | none => simpa only [hl] using hloop
      | some result =>
          rw [hl] at hloop
          cases result with
          | error pair =>
              rcases pair with ⟨error, ⟨next, nextTrace⟩, nextTable⟩
              simpa only [hl, io_pure, BatchDNPost] using hloop
          | ok pair =>
              rcases pair with ⟨count, ⟨next, nextTrace⟩, nextTable⟩
              simpa only [hl, io_pure, BatchDNPost] using hloop
  | true =>
      simp only [ite_true, observeDigitNegativeOps]
      batch_dn_call (ops.notEqual x (JuliaLean.base.int.lit .i64 0) (world, table)) first w1 t1
      batch_dn_call (ops.negBase b (w1, t1)) negativeBase w2 t2
      batch_dn_call (ops.floorDiv x negativeBase (w2, t2)) quotient w3 t3
      batch_dn_call (ops.signed quotient (w3, t3)) signed w4 t4
      batch_dn_call (ops.neg signed (w4, t4)) negative w5 t5
      simp only [io_bind, io_pure, List.nil_append, List.cons_append, Prod.fst, Prod.snd]
      let count := JuliaLean.base.int.add (JuliaLean.base.int.lit .i64 0)
        (JuliaLean.base.int.ofBool .i64 first)
      let trace : List (DigitEvent (DecimalWorld W) C P S) :=
        [⟨.notEqual, [.value x, .native (JuliaLean.base.int.lit .i64 0)],
           (world, table), .ok (.boolean first), (w1, t1)⟩,
         ⟨.negBase, [.value b], (w1, t1), .ok (.value negativeBase), (w2, t2)⟩,
         ⟨.floorDiv, [.value x, .value negativeBase], (w2, t2), .ok (.value quotient), (w3, t3)⟩,
         ⟨.signed, [.value quotient], (w3, t3), .ok (.value signed), (w4, t4)⟩,
         ⟨.neg, [.value signed], (w4, t4), .ok (.value negative), (w5, t5)⟩]
      have hi : BatchDNInvariant (world, table) x b first (negative, count) ((w5, trace), t5) := by
        refine ⟨⟨?_, ?_, rfl⟩, rfl, ?_, ?_, ?_⟩
        · intro call hcall
          cases call <;> simp_all [digitCalls, trace]
        · simp [BatchCausalChain, DigitNegativeCausal, digitNegativeCurrent,
            digitBooleans, digitValues, digitOutputs, digitCalls, trace, hunsigned, Except.toOption]
        · intro hu
          rfl
        · rfl
        · change count.val = wrapInt .i64 ((0 : Int) +
            (if digitIsUnsigned x && first then 1 else 0))
          rw [hunsigned]
          cases first <;> rfl
      have hloop := batchDNLoop ops (world, table) x b first
        (negative, count) ((w5, trace), t5) hi
      cases hl : JuliaLean.base.io.whileLoop
          (batchDNStep (observeDigitNegativeOps (P := P) (S := S) ops) b)
          (negative, count) ((w5, trace), t5) with
      | none => simpa only [hl] using hloop
      | some result =>
          rw [hl] at hloop
          cases result with
          | error pair =>
              rcases pair with ⟨error, ⟨next, nextTrace⟩, nextTable⟩
              simpa only [hl, io_pure, BatchDNPost] using hloop
          | ok pair =>
              rcases pair with ⟨result, ⟨next, nextTrace⟩, nextTable⟩
              simpa only [hl, io_pure, BatchDNPost] using hloop


private theorem batchDigitNegative_accounting : DigitNegativeOpenInvariant := by
  intro W C ops x b world table
  exact batchDigitNegative_polymorphic W C Unit Unit ops x b world table

private def BatchDPStable {W C P S : Type} (initial final : DecimalWorld W)
    (x b : DigitValue C) (trace : List (DigitEvent (DecimalWorld W) C P S)) : Prop :=
  DigitPositiveBudget trace ∧ BatchCausalChain (DigitPositiveCausal x b) [] trace ∧
    BatchDigitWorlds initial final trace ∧ digitErrors trace = []

private def BatchDPPost {W C P S : Type} (initial : DecimalWorld W) (x b : DigitValue C) :
    Except
      (JuliaLean.base.io.Error × DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S)))
      (DigitValue C × DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S))) → Prop
  | .error (error, ((world, trace), table)) =>
      (DigitPositiveBudget trace ∧ ∀ before event after,
        trace = before ++ event :: after → DigitPositiveCausal x b before event) ∧
      DigitWorldAccounting initial (world, table) trace ∧
      DigitPositiveTerminal trace (.error error)
  | .ok (value, ((world, trace), table)) =>
      (DigitPositiveBudget trace ∧ ∀ before event after,
        trace = before ++ event :: after → DigitPositiveCausal x b before event) ∧
      DigitWorldAccounting initial (world, table) trace ∧
      DigitPositiveTerminal trace (.ok value)

private def BatchDPResult {W C P S R : Type} (initial : DecimalWorld W) (x b : DigitValue C)
    (post : R → DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S)) → Prop) :
    Option (Except
      (JuliaLean.base.io.Error × DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S)))
      (R × DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S)))) → Prop
  | none => True
  | some (.error failure) => BatchDPPost initial x b (.error failure)
  | some (.ok (value, world)) => post value world

private theorem batchDP_execution {W C P S : Type}
    (action : JuliaLean.base.io.M (DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S)))
      (DigitValue C)) (world : W) (table : DecimalTable) (x b : DigitValue C) :
    BatchDPResult (world, table) x b
      (fun value next => BatchDPPost (world, table) x b (.ok (value, next)))
      (action ((world, []), table)) →
    DigitDecimalExecution action world table
      (fun trace => DigitPositiveBudget trace ∧
        ∀ before event after, trace = before ++ event :: after → DigitPositiveCausal x b before event)
      DigitPositiveTerminal := by
  unfold DigitDecimalExecution
  rcases (action ((world, []), table)) with _ | (⟨_, ⟨⟨_, _⟩, _⟩⟩ | ⟨_, ⟨⟨_, _⟩, _⟩⟩) <;>
    exact id

private theorem batchDP_bind {W C P S A B : Type}
    (initial : DecimalWorld W) (x b : DigitValue C)
    (action : JuliaLean.base.io.M (DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S))) A)
    (next : A → JuliaLean.base.io.M (DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S))) B)
    (world : DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S)))
    (first : A → DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S)) → Prop)
    (post : B → DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S)) → Prop)
    (ha : BatchDPResult initial x b first (action world))
    (hn : ∀ value current, first value current → BatchDPResult initial x b post (next value current)) :
    BatchDPResult initial x b post ((action >>= next) world) := by
  simp only [io_bind]
  cases h : action world with
  | none => trivial
  | some result =>
      simp only [h, BatchDPResult] at ha
      cases result with
      | error failure => exact ha
      | ok success => exact hn success.1 success.2 ha

private theorem batchDP_pure {W C P S R : Type}
    (initial : DecimalWorld W) (x b : DigitValue C)
    (post : R → DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S)) → Prop)
    (value : R) (world : DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S)))
    (h : post value world) :
    BatchDPResult initial x b post
      ((pure value : JuliaLean.base.io.M _ R) world) := h

private theorem batchDP_loop_budget {W C P S : Type}
    (trace : List (DigitEvent W C P S)) (event : DigitEvent W C P S)
    (h : DigitPositiveBudget trace)
    (hc : event.call = .greaterMax ∨ event.call = .divide ∨
      event.call = .lessEqual ∨ event.call = .multiply) :
    DigitPositiveBudget (trace ++ [event]) := by
  rcases h with ⟨hz, hb, hu⟩
  rcases hc with hcall | hcall | hcall | hcall <;>
    refine ⟨?_, ?_, ?_⟩
  all_goals try simpa [batchDigitCalls_append, hcall] using hz
  all_goals try simpa [batchDigitCalls_append, hcall] using hb
  all_goals
    intro query hquery
    have hbound := hu query hquery
    cases query <;> simp_all [batchDigitCalls_append]

private theorem batchDP_call {W C P S R : Type}
    (initial : DecimalWorld W) (x b : DigitValue C)
    (call : DigitCall) (arguments : List (DigitAtom C P S)) (encode : R → DigitAtom C P S)
    (action : JuliaLean.base.io.M (DecimalWorld W) R)
    (world : W) (trace : List (DigitEvent (DecimalWorld W) C P S)) (table : DecimalTable)
    (post : R → DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S)) → Prop)
    (hs : BatchDPStable initial (world, table) x b trace)
    (hc : ∀ outcome next, DigitPositiveCausal x b trace ⟨call, arguments, (world, table), outcome, next⟩)
    (hb : ∀ outcome next, DigitPositiveBudget (trace ++ [⟨call, arguments, (world, table), outcome, next⟩]))
    (hp : ∀ value next nextTable,
      BatchDPStable initial (next, nextTable) x b
        (trace ++ [⟨call, arguments, (world, table), .ok (encode value), (next, nextTable)⟩]) →
      post value ((next, trace ++ [⟨call, arguments, (world, table),
        .ok (encode value), (next, nextTable)⟩]), nextTable)) :
    BatchDPResult initial x b post
      (digitObserveDecimal call arguments encode action ((world, trace), table)) := by
  rw [batchDigitObserveDecimal_run]
  rcases hs with ⟨hbudget, hchain, hworld, herr⟩
  cases h : action (world, table) with
  | none => trivial
  | some result =>
      cases result with
      | error pair =>
          rcases pair with ⟨error, next, nextTable⟩
          let event : DigitEvent (DecimalWorld W) C P S :=
            ⟨call, arguments, (world, table), .error error, (next, nextTable)⟩
          refine ⟨⟨hb _ _, ?_⟩, ?_, Or.inl ?_⟩
          · apply batchCausal_sound
            apply batchCausal_append_one _ [] trace event hchain
            exact hc _ _
          · apply batchDigitWorlds_accounting
            exact batchDigitWorlds_append initial (world, table) (next, nextTable)
              trace call arguments (.error error) hworld
          · exact ⟨by simp only [batchDigitErrors_append, herr, event, batchDigitErrors_error,
              List.nil_append], event, by rw [List.getLast?_append]; rfl, rfl⟩
      | ok pair =>
          rcases pair with ⟨value, next, nextTable⟩
          apply hp value next nextTable
          refine ⟨hb _ _, ?_, ?_, ?_⟩
          · apply batchCausal_append_one _ [] trace _ hchain
            exact hc _ _
          · exact batchDigitWorlds_append initial (world, table) (next, nextTable)
              trace call arguments (.ok (encode value)) hworld
          · simp only [batchDigitErrors_append, herr, batchDigitErrors_ok, List.nil_append]

private theorem batchDP_complete {W C P S : Type} (initial final : DecimalWorld W)
    (x b value : DigitValue C) (trace : List (DigitEvent (DecimalWorld W) C P S))
    (hs : BatchDPStable initial final x b trace)
    (ht : DigitPositiveTerminal trace (.ok value)) :
    BatchDPPost initial x b (.ok (value, ((final.1, trace), final.2))) := by
  exact ⟨⟨hs.1, batchCausal_sound _ _ hs.2.1⟩,
    batchDigitWorlds_accounting initial final trace hs.2.2.1, ht⟩

private def BatchDPLarge {W C P S : Type} (initial : DecimalWorld W)
    (x b converted : DigitValue C) (done : Bool)
    (state : DigitValue C × JInt64)
    (current : DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S))) : Prop :=
  let trace := current.1.2
  BatchDPStable initial (current.1.1, current.2) x b trace ∧
  digitValues .toInt trace = [converted] ∧ digitPositiveCurrent trace = some state.1 ∧
  (digitValues .divide trace).length = (digitBooleans .greaterMax trace).count true ∧
  (digitBooleans .greaterMax trace).count false = (if done then 1 else 0) ∧
  digitValues .multiply trace = [] ∧ digitBooleans .lessEqual trace = [] ∧
  state.2.val = wrapInt .i64 ((digitValues .divide trace).length : Int)

private def BatchDPSmall {W C P S : Type} (initial : DecimalWorld W)
    (x b converted reduced : DigitValue C)
    (state : DigitValue C × JInt64)
    (current : DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S))) : Prop :=
  let trace := current.1.2
  BatchDPStable initial (current.1.1, current.2) x b trace ∧
  digitValues .toInt trace = [converted] ∧
  (digitValues .divide trace).getLast? = some reduced ∧
  digitMultiplierCurrent trace = state.1 ∧
  (digitValues .divide trace).length = (digitBooleans .greaterMax trace).count true + 1 ∧
  (digitBooleans .greaterMax trace).count false = 1 ∧
  (digitValues .multiply trace).length = (digitBooleans .lessEqual trace).count true ∧
  (digitBooleans .lessEqual trace).count false = 0 ∧
  state.2.val = wrapInt .i64
    (((digitValues .divide trace).length + (digitValues .multiply trace).length : Nat) : Int)

private def batchDPLargeStep {W C P S : Type} (ops : DigitPositiveOps W C P S)
    (converted : DigitValue C) (state : DigitValue C × JInt64) :
    JuliaLean.base.io.M (DecimalWorld W) (Sum (DigitValue C × JInt64) (DigitValue C × JInt64)) := do
  if ← ops.greaterMax state.1 (JuliaLean.base.int.typemax .i64) then
    let next ← ops.divide state.1 converted
    pure (.inr (next, JuliaLean.base.int.add state.2 (JuliaLean.base.int.lit .i64 1)))
  else pure (.inl state)

private def batchDPSmallStep {W C P S : Type} (ops : DigitPositiveOps W C P S)
    (converted reduced : DigitValue C) (state : DigitValue C × JInt64) :
    JuliaLean.base.io.M (DecimalWorld W) (Sum JInt64 (DigitValue C × JInt64)) := do
  if ← ops.lessEqual state.1 reduced then
    let next ← ops.multiply state.1 converted
    pure (.inr (next, JuliaLean.base.int.add state.2 (JuliaLean.base.int.lit .i64 1)))
  else pure (.inl state.2)

private theorem batchDPCurrent_append_irrelevant {W C P S : Type}
    (trace : List (DigitEvent W C P S)) (event : DigitEvent W C P S)
    (ha : event.call ≠ .absolute) (hd : event.call ≠ .divide) :
    digitPositiveCurrent (trace ++ [event]) = digitPositiveCurrent trace := by
  rcases event with ⟨call, arguments, before, outcome, after⟩
  cases call <;> simp_all [digitPositiveCurrent, digitPositiveNormalized,
    batchDigitValues_append, digitValues, digitOutputs, digitCalls]

private theorem batchDPCurrent_divide {W C P S : Type}
    (trace : List (DigitEvent W C P S)) (arguments : List (DigitAtom C P S))
    (before after : W) (value : DigitValue C) :
    digitPositiveCurrent (trace ++ [⟨.divide, arguments, before, .ok (.value value), after⟩]) =
      some value := by
  rw [digitPositiveCurrent, batchDigitValues_append]
  have singleton : digitValues .divide
      [(⟨.divide, arguments, before, .ok (.value value), after⟩ : DigitEvent W C P S)] = [value] := rfl
  rw [singleton, List.getLast?_append]
  rfl

private theorem batchDP_call_map {W C P S R A : Type}
    (initial : DecimalWorld W) (x b : DigitValue C)
    (call : DigitCall) (arguments : List (DigitAtom C P S)) (encode : R → DigitAtom C P S)
    (action : JuliaLean.base.io.M (DecimalWorld W) R) (map : R → A)
    (world : W) (trace : List (DigitEvent (DecimalWorld W) C P S)) (table : DecimalTable)
    (post : A → DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S)) → Prop)
    (hs : BatchDPStable initial (world, table) x b trace)
    (hc : ∀ outcome next, DigitPositiveCausal x b trace ⟨call, arguments, (world, table), outcome, next⟩)
    (hb : ∀ outcome next, DigitPositiveBudget (trace ++ [⟨call, arguments, (world, table), outcome, next⟩]))
    (hp : ∀ value next nextTable,
      BatchDPStable initial (next, nextTable) x b
        (trace ++ [⟨call, arguments, (world, table), .ok (encode value), (next, nextTable)⟩]) →
      post (map value) ((next, trace ++ [⟨call, arguments, (world, table),
        .ok (encode value), (next, nextTable)⟩]), nextTable)) :
    BatchDPResult initial x b post
      ((do let value ← digitObserveDecimal call arguments encode action
           pure (map value)) ((world, trace), table)) := by
  apply batchDP_bind initial x b _ _ _ (fun value current => post (map value) current) post
  · exact batchDP_call initial x b call arguments encode action world trace table
      _ hs hc hb hp
  · intro value current h
    exact h

private theorem batchDPLargeStep_preserves {W C P S : Type}
    (ops : DigitPositiveOps W C P S) (initial : DecimalWorld W) (x b converted : DigitValue C)
    (state : DigitValue C × JInt64)
    (current : DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S)))
    (h : BatchDPLarge initial x b converted false state current) :
    BatchDPResult initial x b
      (fun result current => match result with
        | .inl state => BatchDPLarge initial x b converted true state current
        | .inr state => BatchDPLarge initial x b converted false state current)
      (batchDPLargeStep (observeDigitPositiveOps ops) converted state current) := by
  rcases state with ⟨value, count⟩
  rcases current with ⟨⟨world, trace⟩, table⟩
  rcases h with ⟨hs, hbase, hvalue, hdivs, hfalse, hmult, hless, hcount⟩
  unfold batchDPLargeStep observeDigitPositiveOps
  let first := fun test (current : DecimalWorld
      (W × List (DigitEvent (DecimalWorld W) C P S))) =>
    ∃ next nextTable, current = ((next, trace ++
      [⟨.greaterMax, [.value value, .native (JuliaLean.base.int.typemax .i64)],
        (world, table), .ok (.boolean test), (next, nextTable)⟩]), nextTable) ∧
      BatchDPStable initial (next, nextTable) x b (trace ++
        [⟨.greaterMax, [.value value, .native (JuliaLean.base.int.typemax .i64)],
          (world, table), .ok (.boolean test), (next, nextTable)⟩])
  apply batchDP_bind initial x b _ _ _ first
  · apply batchDP_call initial x b .greaterMax _ .boolean _ world trace table first hs
    · intro outcome next
      exact ⟨value, hvalue, rfl⟩
    · intro outcome next
      exact batchDP_loop_budget trace _ hs.1 (Or.inl rfl)
    · intro test next nextTable hnext
      exact ⟨next, nextTable, rfl, hnext⟩
  · rintro test _ ⟨next, nextTable, rfl, hnext⟩
    let event : DigitEvent (DecimalWorld W) C P S :=
      ⟨.greaterMax, [.value value, .native (JuliaLean.base.int.typemax .i64)],
        (world, table), .ok (.boolean test), (next, nextTable)⟩
    have hbaseT : digitValues .toInt (trace ++ [event]) = [converted] := by
      simpa [batchDigitValues_append, digitValues, digitOutputs, digitCalls, event] using hbase
    have hvalueT : digitPositiveCurrent (trace ++ [event]) = some value := by
      have ha : event.call ≠ .absolute := by
        change DigitCall.greaterMax ≠ .absolute
        decide
      have hd : event.call ≠ .divide := by
        change DigitCall.greaterMax ≠ .divide
        decide
      rw [batchDPCurrent_append_irrelevant trace event ha hd]
      exact hvalue
    cases test with
    | false =>
        simp only [Bool.false_eq_true, ite_false]
        apply batchDP_pure
        refine ⟨hnext, hbaseT, hvalueT, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [batchDigitValues_append, batchDigitBooleans_append,
            digitValues, digitBooleans, digitOutputs, digitCalls, event] using hdivs
        · simpa [batchDigitBooleans_append, digitBooleans, digitOutputs, digitCalls, event]
            using hfalse
        · simpa [batchDigitValues_append, digitValues, digitOutputs, digitCalls, event] using hmult
        · simpa [batchDigitBooleans_append, digitBooleans, digitOutputs, digitCalls, event] using hless
        · simpa [batchDigitValues_append, digitValues, digitOutputs, digitCalls, event] using hcount
    | true =>
        simp only [ite_true]
        apply batchDP_call_map initial x b .divide _ .value _
          (fun result => Sum.inr (result, JuliaLean.base.int.add count (JuliaLean.base.int.lit .i64 1)))
          next (trace ++ [event]) nextTable _ hnext
        · intro outcome final
          exact ⟨value, converted, hvalueT, hbaseT, rfl⟩
        · intro outcome final
          exact batchDP_loop_budget _ _ hnext.1 (Or.inr (Or.inl rfl))
        · intro result final finalTable hfinal
          let division : DigitEvent (DecimalWorld W) C P S :=
            ⟨.divide, [.value value, .value converted], (next, nextTable),
              .ok (.value result), (final, finalTable)⟩
          refine ⟨hfinal, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [batchDigitValues_append, digitValues, digitOutputs, digitCalls, division] using hbaseT
          · exact batchDPCurrent_divide _ _ _ _ _
          · simpa [batchDigitValues_append, batchDigitBooleans_append,
              digitValues, digitBooleans, digitOutputs, digitCalls, event, division]
              using hdivs
          · simpa [batchDigitBooleans_append, digitBooleans, digitOutputs, digitCalls, event, division] using hfalse
          · simpa [batchDigitValues_append, digitValues, digitOutputs, digitCalls, event, division] using hmult
          · simpa [batchDigitBooleans_append, digitBooleans, digitOutputs, digitCalls, event, division] using hless
          · have hi := batchDNIncrement count (digitValues .divide trace).length 0 (by simpa using hcount)
            simpa [batchDigitValues_append, digitValues, digitOutputs, digitCalls,
              event, division, Int.natCast_add, Int.add_zero] using hi

private theorem batchDPLarge_loop {W C P S : Type}
    (ops : DigitPositiveOps W C P S) (initial : DecimalWorld W) (x b converted : DigitValue C)
    (state : DigitValue C × JInt64)
    (current : DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S)))
    (h : BatchDPLarge initial x b converted false state current) :
    BatchDPResult initial x b (BatchDPLarge initial x b converted true)
      (JuliaLean.base.io.whileLoop
        (batchDPLargeStep (observeDigitPositiveOps ops) converted) state current) := by
  cases hr : JuliaLean.base.io.whileLoop
      (batchDPLargeStep (observeDigitPositiveOps ops) converted) state current with
  | none => trivial
  | some result =>
      apply ioWhileLoop_invariant _ (BatchDPLarge initial x b converted false)
        (fun result => BatchDPResult initial x b (BatchDPLarge initial x b converted true) (some result))
        _ state current result hr h
      intro step current hstep
      have hs := batchDPLargeStep_preserves ops initial x b converted step current hstep
      revert hs
      cases batchDPLargeStep (observeDigitPositiveOps ops) converted step current with
      | none => exact id
      | some outcome =>
          cases outcome with
          | error _ => exact id
          | ok pair => rcases pair with ⟨choice, world⟩; cases choice <;> exact id

private theorem batchDPSmallStep_preserves {W C P S : Type}
    (ops : DigitPositiveOps W C P S) (initial : DecimalWorld W)
    (x b converted reduced : DigitValue C) (state : DigitValue C × JInt64)
    (current : DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S)))
    (h : BatchDPSmall initial x b converted reduced state current) :
    BatchDPResult initial x b
      (fun result current => match result with
        | .inl count => BatchDPPost initial x b (.ok (.native .i64 count, current))
        | .inr state => BatchDPSmall initial x b converted reduced state current)
      (batchDPSmallStep (observeDigitPositiveOps ops) converted reduced state current) := by
  rcases state with ⟨value, count⟩
  rcases current with ⟨⟨world, trace⟩, table⟩
  rcases h with ⟨hs, hbase, hlast, hvalue, hdivs, hfalse, hmult, hless, hcount⟩
  unfold batchDPSmallStep observeDigitPositiveOps
  let first := fun test (current : DecimalWorld
      (W × List (DigitEvent (DecimalWorld W) C P S))) =>
    ∃ next nextTable, current = ((next, trace ++
      [⟨.lessEqual, [.value value, .value reduced],
        (world, table), .ok (.boolean test), (next, nextTable)⟩]), nextTable) ∧
      BatchDPStable initial (next, nextTable) x b (trace ++
        [⟨.lessEqual, [.value value, .value reduced],
          (world, table), .ok (.boolean test), (next, nextTable)⟩])
  apply batchDP_bind initial x b _ _ _ first
  · apply batchDP_call initial x b .lessEqual _ .boolean _ world trace table first hs
    · intro outcome next
      refine ⟨reduced, hlast, ?_⟩
      rw [hvalue]
    · intro outcome next
      exact batchDP_loop_budget trace _ hs.1 (Or.inr (Or.inr (Or.inl rfl)))
    · intro test next nextTable hnext
      exact ⟨next, nextTable, rfl, hnext⟩
  · rintro test _ ⟨next, nextTable, rfl, hnext⟩
    let event : DigitEvent (DecimalWorld W) C P S :=
      ⟨.lessEqual, [.value value, .value reduced],
        (world, table), .ok (.boolean test), (next, nextTable)⟩
    have hbaseT : digitValues .toInt (trace ++ [event]) = [converted] := by
      simpa [batchDigitValues_append, digitValues, digitOutputs, digitCalls, event] using hbase
    have hvalueT : digitMultiplierCurrent (trace ++ [event]) = value := by
      simpa [digitMultiplierCurrent, batchDigitValues_append,
        digitValues, digitOutputs, digitCalls, event] using hvalue
    cases test with
    | false =>
        simp only [Bool.false_eq_true, ite_false]
        apply batchDP_pure
        apply batchDP_complete initial (next, nextTable) x b (.native .i64 count) _ hnext
        refine ⟨hnext.2.2.2, event, List.getLast?_concat, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
        refine ⟨rfl, rfl, count, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [JInt.wrap, batchDigitValues_append, digitValues, digitOutputs, digitCalls, event]
            using hcount
        · simpa [batchDigitValues_append, batchDigitBooleans_append,
            digitValues, digitBooleans, digitOutputs, digitCalls, event] using hdivs
        · simpa [batchDigitBooleans_append, digitBooleans, digitOutputs, digitCalls, event] using hfalse
        · simpa [batchDigitValues_append, batchDigitBooleans_append,
            digitValues, digitBooleans, digitOutputs, digitCalls, event] using hmult
        · simpa [batchDigitBooleans_append, digitBooleans, digitOutputs, digitCalls, event]
            using hless
    | true =>
        simp only [ite_true]
        apply batchDP_call_map initial x b .multiply _ .value _
          (fun result => Sum.inr (result, JuliaLean.base.int.add count (JuliaLean.base.int.lit .i64 1)))
          next (trace ++ [event]) nextTable _ hnext
        · intro outcome final
          refine ⟨converted, hbaseT, ?_, ?_⟩
          · simp [batchDigitBooleans_append, digitBooleans, digitOutputs, digitCalls, event]
          · rw [hvalueT]
        · intro outcome final
          exact batchDP_loop_budget _ _ hnext.1 (Or.inr (Or.inr (Or.inr rfl)))
        · intro result final finalTable hfinal
          let product : DigitEvent (DecimalWorld W) C P S :=
            ⟨.multiply, [.value value, .value converted], (next, nextTable),
              .ok (.value result), (final, finalTable)⟩
          refine ⟨hfinal, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [batchDigitValues_append, digitValues, digitOutputs, digitCalls, product] using hbaseT
          · simpa [batchDigitValues_append, digitValues, digitOutputs, digitCalls, event, product] using hlast
          · simp [digitMultiplierCurrent, batchDigitValues_append, digitValues, digitOutputs, digitCalls, product]
          · simpa [batchDigitValues_append, batchDigitBooleans_append,
              digitValues, digitBooleans, digitOutputs, digitCalls, event, product] using hdivs
          · simpa [batchDigitBooleans_append, digitBooleans, digitOutputs, digitCalls, event, product] using hfalse
          · simpa [batchDigitValues_append, batchDigitBooleans_append,
              digitValues, digitBooleans, digitOutputs, digitCalls, event, product]
              using hmult
          · simpa [batchDigitBooleans_append, digitBooleans, digitOutputs, digitCalls, event, product] using hless
          · have hi := batchDNIncrement count
                (((digitValues .divide trace).length + (digitValues .multiply trace).length : Nat) : Int)
                0 (by simpa using hcount)
            simpa [batchDigitValues_append, digitValues, digitOutputs, digitCalls,
              event, product, Int.natCast_add, Int.natCast_one, Int.add_assoc] using hi

private theorem batchDPSmall_loop {W C P S : Type}
    (ops : DigitPositiveOps W C P S) (initial : DecimalWorld W)
    (x b converted reduced : DigitValue C) (state : DigitValue C × JInt64)
    (current : DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S)))
    (h : BatchDPSmall initial x b converted reduced state current) :
    BatchDPResult initial x b
      (fun count current => BatchDPPost initial x b (.ok (.native .i64 count, current)))
      (JuliaLean.base.io.whileLoop
        (batchDPSmallStep (observeDigitPositiveOps ops) converted reduced) state current) := by
  cases hr : JuliaLean.base.io.whileLoop
      (batchDPSmallStep (observeDigitPositiveOps ops) converted reduced) state current with
  | none => trivial
  | some result =>
      apply ioWhileLoop_invariant _ (BatchDPSmall initial x b converted reduced)
        (fun result => BatchDPResult initial x b
          (fun count current => BatchDPPost initial x b (.ok (.native .i64 count, current))) (some result))
        _ state current result hr h
      intro step current hstep
      have hs := batchDPSmallStep_preserves ops initial x b converted reduced step current hstep
      revert hs
      cases batchDPSmallStep (observeDigitPositiveOps ops) converted reduced step current with
      | none => exact id
      | some outcome =>
          cases outcome with
          | error _ => exact id
          | ok pair => rcases pair with ⟨choice, world⟩; cases choice <;> exact id

private def batchDPGeneric {W C P S : Type} (ops : DigitPositiveOps W C P S)
    (x converted : DigitValue C) : JuliaLean.base.io.M (DecimalWorld W) (DigitValue C) := do
  let (x, d) ← JuliaLean.base.io.whileLoop (batchDPLargeStep ops converted)
    (x, JuliaLean.base.int.lit .i64 0)
  let x ← ops.divide x converted
  let d := JuliaLean.base.int.add d (JuliaLean.base.int.lit .i64 1)
  let count ← JuliaLean.base.io.whileLoop (batchDPSmallStep ops converted x)
    (.native .i64 (JuliaLean.base.int.lit .i64 1), d)
  pure (.native .i64 count)

private theorem batchDPGeneric_accounting {W C P S : Type}
    (ops : DigitPositiveOps W C P S) (initial : DecimalWorld W)
    (x b converted normalized : DigitValue C)
    (current : DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S)))
    (h : BatchDPLarge initial x b converted false
      (normalized, JuliaLean.base.int.lit .i64 0) current) :
    BatchDPResult initial x b (fun result next => BatchDPPost initial x b (.ok (result, next)))
      (batchDPGeneric (observeDigitPositiveOps ops) normalized converted current) := by
  unfold batchDPGeneric
  apply batchDP_bind initial x b _ _ _ (BatchDPLarge initial x b converted true)
  · exact batchDPLarge_loop ops initial x b converted _ current h
  · rintro ⟨value, count⟩ ⟨⟨world, trace⟩, table⟩
      ⟨hs, hbase, hvalue, hdivs, hfalse, hmult, hless, hcount⟩
    let first := fun reduced (current : DecimalWorld
        (W × List (DigitEvent (DecimalWorld W) C P S))) =>
      BatchDPSmall initial x b converted reduced
        (.native .i64 (JuliaLean.base.int.lit .i64 1),
          JuliaLean.base.int.add count (JuliaLean.base.int.lit .i64 1)) current
    apply batchDP_bind initial x b _ _ _ first
    · apply batchDP_call initial x b .divide _ .value _ world trace table first hs
      · intro outcome next
        exact ⟨value, converted, hvalue, hbase, rfl⟩
      · intro outcome next
        exact batchDP_loop_budget _ _ hs.1 (Or.inr (Or.inl rfl))
      · intro reduced next nextTable hnext
        let event : DigitEvent (DecimalWorld W) C P S :=
          ⟨.divide, [.value value, .value converted], (world, table),
            .ok (.value reduced), (next, nextTable)⟩
        refine ⟨hnext, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [batchDigitValues_append, digitValues, digitOutputs, digitCalls, event] using hbase
        · simp [batchDigitValues_append, digitValues, digitOutputs, digitCalls, event]
        · change (digitValues .multiply (trace ++ [event])).getLast?.getD _ = _
          rw [batchDigitValues_append, hmult]
          simp [digitValues, digitOutputs, digitCalls, event]
        · simpa [batchDigitValues_append, batchDigitBooleans_append,
            digitValues, digitBooleans, digitOutputs, digitCalls, event]
            using hdivs
        · simpa [batchDigitBooleans_append, digitBooleans, digitOutputs, digitCalls, event] using hfalse
        · rw [batchDigitValues_append, batchDigitBooleans_append, hmult, hless]
          simp [digitValues, digitBooleans, digitOutputs, digitCalls, event]
        · rw [batchDigitBooleans_append, hless]
          simp [digitBooleans, digitOutputs, digitCalls, event]
        · have hi := batchDNIncrement count (digitValues .divide trace).length 0 (by simpa using hcount)
          rw [batchDigitValues_append, batchDigitValues_append, hmult]
          simpa [digitValues, digitOutputs, digitCalls, event, Int.natCast_add] using hi
    · intro reduced next hnext
      apply batchDP_bind initial x b _ _ _
        (fun count final => BatchDPPost initial x b (.ok (.native .i64 count, final)))
      · exact batchDPSmall_loop ops initial x b converted reduced _ next hnext
      · intro result final hfinal
        exact hfinal

private theorem batchDPMathematical_of_count {z count : Int} {base : Nat}
    (hz : 0 ≤ z) (hb : 0 < base)
    (hc : JuliaLean.Proofs.base.intfuncs.DigitCount z (base : Int) 0 count) :
    DigitMathematicalCount z.toNat base count.toNat := by
  rcases hc with ⟨hcount, _, hc⟩
  rw [if_pos (by omega : (0 : Int) < base)] at hc
  by_cases h : z = 0
  · have he := hc.1 h
    simp [DigitMathematicalCount, h, he]
  · obtain ⟨hpos, hup, hlow⟩ := hc.2 h
    rw [DigitMathematicalCount, if_neg (by omega)]
    have hzabs : (z.natAbs : Int) = (z.toNat : Int) := by omega
    rw [hzabs] at hup hlow
    refine ⟨by omega, ?_, ?_⟩
    · apply Int.ofNat_le.mp
      simpa only [Int.natCast_pow] using hlow (by omega)
    · apply Int.ofNat_lt.mp
      simpa only [Int.natCast_pow] using hup

private theorem batchDP_unsigned_count {t : IntTy} (value : JInt t)
    (ht : t.signed = false) (k : Nat) (hk : 0 < k) :
    let n := ((JuliaLean.base.int.top_set_bit value).val.toNat + k - 1) / k
    n ≤ 128 ∧ DigitMathematicalCount value.val.toNat (2 ^ k) n := by
  have h := JuliaLean.Derived.Topic4.Group12.NativeFormatWork.native_power_count ht value 0 k hk
  dsimp only at h ⊢
  have hm : max (0 : Int)
      ((((JuliaLean.base.int.top_set_bit value).val.toNat + k - 1) / k : Nat) : Int) =
      ((((JuliaLean.base.int.top_set_bit value).val.toNat + k - 1) / k : Nat) : Int) :=
    Int.max_eq_right (Int.natCast_nonneg _)
  change _ ≤ 128 ∧ JuliaLean.Proofs.base.intfuncs.DigitCount value.val ((2 : Int) ^ k) 0
    (max 0 (((((JuliaLean.base.int.top_set_bit value).val.toNat + k - 1) / k : Nat) : Int))) at h
  rw [hm] at h
  refine ⟨h.1, ?_⟩
  have hc := batchDPMathematical_of_count
    (JuliaLean.Proofs.base.int.nonneg_of_unsigned ht value)
    (Nat.pow_pos (by decide : 0 < (2 : Nat))) (by
      simpa only [Int.natCast_pow, Int.ofNat_two] using h.2)
  simpa only [Int.toNat_natCast] using hc

private theorem batchDP_native_count (value : DecimalUnsigned) (k : Nat) (hk : 0 < k) :
    let top := digitUnsignedNative JuliaLean.base.int.top_set_bit value
    let n := (top.val.toNat + k - 1) / k
    0 ≤ top.val ∧ top.val ≤ 128 ∧ n ≤ 128 ∧
      DigitMathematicalCount (decimalUnsignedMagnitude value) (2 ^ k) n := by
  cases value with
  | small value =>
      cases value with
      | u8 value =>
          have hb := JuliaLean.Proofs.base.int.topSetBit_proven .u8 value
          exact ⟨hb.1, Int.le_trans hb.2.1 (by decide),
            batchDP_unsigned_count value (by decide) k hk⟩
      | u16 value =>
          have hb := JuliaLean.Proofs.base.int.topSetBit_proven .u16 value
          exact ⟨hb.1, Int.le_trans hb.2.1 (by decide),
            batchDP_unsigned_count value (by decide) k hk⟩
      | u32 value =>
          have hb := JuliaLean.Proofs.base.int.topSetBit_proven .u32 value
          exact ⟨hb.1, Int.le_trans hb.2.1 (by decide),
            batchDP_unsigned_count value (by decide) k hk⟩
      | u64 value =>
          have hb := JuliaLean.Proofs.base.int.topSetBit_proven .u64 value
          exact ⟨hb.1, Int.le_trans hb.2.1 (by decide),
            batchDP_unsigned_count value (by decide) k hk⟩
  | u128 value =>
      have hb := JuliaLean.Proofs.base.int.topSetBit_proven .u128 value
      exact ⟨hb.1, hb.2.1, batchDP_unsigned_count value (by decide) k hk⟩

private theorem batchDP_unsigned_magnitude {t : IntTy} (value : JInt t) :
    decimalUnsignedMagnitude (digitUnsignedOfBits value) =
      (value.val % ((2 : Int) ^ t.bits)).toNat := by
  cases t <;>
    simp only [digitUnsignedOfBits, decimalUnsignedMagnitude, decimalUnsigned64Magnitude,
      JuliaLean.Proofs.base.int.unsigned_val] <;> rfl

private theorem batchDP_unsigned_assert {W C : Type} (value : DecimalUnsigned)
    (world : DecimalWorld W) :
    digitAssertUnsigned (C := C) (digitUnsignedValue value) world =
      some (.ok (digitUnsignedValue value, world)) := by
  cases value with
  | small value => cases value <;> rfl
  | u128 value => rfl

private theorem batchDP_eight (value : DecimalUnsigned) :
    let top := digitUnsignedNative JuliaLean.base.int.top_set_bit value
    ∃ count,
      JuliaLean.base.int.divSame (JuliaLean.base.int.add top (JuliaLean.base.int.lit .i64 2))
        (JuliaLean.base.int.lit .i64 3) = .ok count ∧
      0 ≤ count.val ∧ count.val ≤ 128 ∧
      DigitMathematicalCount (decimalUnsignedMagnitude value) 8 count.val.toNat := by
  dsimp only
  let top := digitUnsignedNative JuliaLean.base.int.top_set_bit value
  obtain ⟨ht0, ht128, hm, hmath⟩ := batchDP_native_count value 3 (by decide)
  change 0 ≤ top.val at ht0
  change top.val ≤ 128 at ht128
  have htcast : ((top.val.toNat : Nat) : Int) = top.val := Int.toNat_of_nonneg ht0
  have hadd : (JuliaLean.base.int.add top (JuliaLean.base.int.lit .i64 2)).val = top.val + 2 := by
    rw [JuliaLean.base.int.add, JuliaLean.Proofs.base.int.add_int_val]
    change wrapInt .i64 (top.val + 2) = top.val + 2
    apply wrapInt_of_inRange
    change -9223372036854775808 ≤ top.val + 2 ∧ top.val + 2 ≤ 9223372036854775807
    omega
  let count := JuliaLean.base.int.lit .i64 ((top.val + 2) / 3)
  have hc : count.val = (top.val + 2) / 3 := by
    apply JuliaLean.Proofs.base.int.lit_of_fits
    change -9223372036854775808 ≤ (top.val + 2) / 3 ∧
      (top.val + 2) / 3 ≤ 9223372036854775807
    omega
  refine ⟨count, ?_, by rw [hc]; omega, by rw [hc]; omega, ?_⟩
  · rw [JuliaLean.Proofs.base.int.divSame_eq, hadd,
      show (JuliaLean.base.int.lit .i64 3).val = 3 from rfl,
      if_neg (by omega), Int.tdiv_eq_ediv_of_nonneg (by omega)]
  · have he : ((top.val + 2) / 3).toNat = (top.val.toNat + 3 - 1) / 3 := by omega
    rw [hc, he]
    exact hmath

private theorem batchDP_hex_count (width : Nat) (zeros : Int)
    (hwidth : width ≤ 128) (hbytes : width / 8 * 8 = width)
    (hzeros : 0 ≤ zeros ∧ zeros ≤ (width : Int)) :
    wrapInt .i64 (((width / 4 : Nat) : Int) - zeros / 4) =
      (((((width : Int) - zeros).toNat + 3) / 4 : Nat) : Int) := by
  have h : ((width / 4 : Nat) : Int) - zeros / 4 =
      (((((width : Int) - zeros).toNat + 3) / 4 : Nat) : Int) := by omega
  rw [← h]
  apply wrapInt_of_inRange
  change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807
  omega

private theorem batchDP_hex_size {t : IntTy} (value : JInt t) :
    (JuliaLean.base.int.mul (JuliaLean.base.int.lit .i64 8)
      (JuliaLean.base.int.sizeof value)).val = (t.bits : Int) := by
  simp only [JuliaLean.base.int.sizeof]
  cases t <;> decide

private theorem batchDP_hex_shift {t : IntTy} (value : JInt t) :
    (JuliaLean.base.int.shl_Int (JuliaLean.base.int.sizeof value)
      (JuliaLean.base.int.lit .i64 1)).val = ((t.bits / 4 : Nat) : Int) := by
  simp only [JuliaLean.base.int.sizeof]
  cases t <;> decide

private theorem batchDP_hex_value {t : IntTy} (value : JInt t) :
    let top := JuliaLean.base.int.top_set_bit value
    let count := JuliaLean.base.int.sub
      (JuliaLean.base.int.shl_Int (JuliaLean.base.int.sizeof value) (JuliaLean.base.int.lit .i64 1))
      (JuliaLean.base.int.shr_Int (JuliaLean.base.int.leading_zeros value) (JuliaLean.base.int.lit .i64 2))
    count.val = (((top.val.toNat + 3) / 4 : Nat) : Int) := by
  dsimp only
  let zeros := JuliaLean.base.int.leading_zeros value
  have hz : 0 ≤ zeros.val ∧ zeros.val ≤ (t.bits : Int) := by
    dsimp only [zeros]
    rw [JuliaLean.Proofs.base.int.leading_zeros_val]
    split <;> omega
  have hbits : t.bits ≤ 128 := by cases t <;> decide
  have widthBytes : (t.bits / 8) * 8 = t.bits := by cases t <;> decide
  have htop : (JuliaLean.base.int.top_set_bit value).val = (t.bits : Int) - zeros.val := by
    unfold JuliaLean.base.int.top_set_bit
    rw [JuliaLean.base.int.sub, JuliaLean.Proofs.base.int.sub_int_val]
    rw [batchDP_hex_size value]
    apply wrapInt_of_inRange
    change -9223372036854775808 ≤ (t.bits : Int) - zeros.val ∧
      (t.bits : Int) - zeros.val ≤ 9223372036854775807
    omega
  have hzeroShift := opusBinGcd.shr_val zeros 2 (by decide)
  change (JuliaLean.base.int.shr_Int zeros (JuliaLean.base.int.lit .i64 2)).val = zeros.val / 4 at hzeroShift
  rw [JuliaLean.base.int.sub, JuliaLean.Proofs.base.int.sub_int_val,
    batchDP_hex_shift value, hzeroShift]
  rw [htop]
  exact batchDP_hex_count t.bits zeros.val hbits widthBytes hz

private theorem batchDP_sixteen (value : DecimalUnsigned) :
    let count := JuliaLean.base.int.sub
      (JuliaLean.base.int.shl_Int (digitUnsignedNative JuliaLean.base.int.sizeof value)
        (JuliaLean.base.int.lit .i64 1))
      (JuliaLean.base.int.shr_Int (digitUnsignedNative JuliaLean.base.int.leading_zeros value)
        (JuliaLean.base.int.lit .i64 2))
    0 ≤ count.val ∧ count.val ≤ 128 ∧
      DigitMathematicalCount (decimalUnsignedMagnitude value) 16 count.val.toNat := by
  have hv :
      (JuliaLean.base.int.sub
        (JuliaLean.base.int.shl_Int (digitUnsignedNative JuliaLean.base.int.sizeof value)
          (JuliaLean.base.int.lit .i64 1))
        (JuliaLean.base.int.shr_Int (digitUnsignedNative JuliaLean.base.int.leading_zeros value)
          (JuliaLean.base.int.lit .i64 2))).val =
      ((((digitUnsignedNative JuliaLean.base.int.top_set_bit value).val.toNat + 3) / 4 : Nat) : Int) := by
    cases value with
    | small value => cases value <;> exact batchDP_hex_value _
    | u128 value => exact batchDP_hex_value _
  obtain ⟨ht0, ht128, hm, hmath⟩ := batchDP_native_count value 4 (by decide)
  dsimp only
  rw [hv]
  refine ⟨Int.natCast_nonneg _, ?_, ?_⟩
  · have he : (digitUnsignedNative JuliaLean.base.int.top_set_bit value).val.toNat + 4 - 1 =
        (digitUnsignedNative JuliaLean.base.int.top_set_bit value).val.toNat + 3 := by omega
    rw [he] at hm
    exact Int.ofNat_le.mpr hm
  · rw [Int.toNat_natCast]
    have index : (digitUnsignedNative JuliaLean.base.int.top_set_bit value).val.toNat + 4 - 1 =
        (digitUnsignedNative JuliaLean.base.int.top_set_bit value).val.toNat + 3 := by omega
    rw [index] at hmath
    exact hmath

private theorem batchDPGeneric_from_prefix {W C P S : Type}
    (ops : DigitPositiveOps W C P S) (initial : DecimalWorld W)
    (x b converted normalized : DigitValue C) (world : W)
    (trace : List (DigitEvent (DecimalWorld W) C P S)) (table : DecimalTable)
    (hs : BatchDPStable initial (world, table) x b trace)
    (hb : digitValues .toInt trace = [converted])
    (hx : digitPositiveCurrent trace = some normalized)
    (hd : digitValues .divide trace = []) (hg : digitBooleans .greaterMax trace = [])
    (hm : digitValues .multiply trace = []) (hl : digitBooleans .lessEqual trace = []) :
    BatchDPResult initial x b (fun value next => BatchDPPost initial x b (.ok (value, next)))
      (batchDPGeneric (observeDigitPositiveOps ops) normalized converted ((world, trace), table)) := by
  apply batchDPGeneric_accounting
  refine ⟨hs, hb, hx, ?_, ?_, hm, hl, ?_⟩
  · simp [hd, hg]
  · simp [hg]
  · rw [hd]
    rfl

local macro "batch_dp_budget" : tactic => `(tactic|
  (refine ⟨by simp [digitCalls], by simp [digitCalls], ?_⟩
   intro query hquery
   cases query <;> simp_all [digitCalls]))

private theorem batchDP_subtype_value {A : Type} {p : A → Prop} (x : Subtype p) :
    ∃ v, ∃ h : p v, x = ⟨v, h⟩ :=
  ⟨x.val, x.property, rfl⟩

private theorem batchDP_native_top_witness {t : IntTy} (source : JInt t) :
    ∃ (u : IntTy) (a : Int) (h : u.min ≤ a ∧ a ≤ u.max),
      (t = u ∧ HEq source (⟨a, h⟩ : JInt u)) ∧
      digitUnsignedNative JuliaLean.base.int.top_set_bit (digitUnsignedOfBits source) =
        digitUnsignedNative JuliaLean.base.int.top_set_bit (digitUnsignedOfBits (⟨a, h⟩ : JInt u)) :=
  ⟨t, source.val, source.property, ⟨rfl, HEq.rfl⟩, rfl⟩

local macro "batch_dp_chain" : tactic => `(tactic|
  (simp [BatchCausalChain, DigitPositiveCausal, digitPositiveNormalized,
    digitPositiveCurrent, digitMultiplierCurrent, digitBooleans, digitValues,
    digitPairs, digitIterations, digitOutputs, digitCalls, Except.toOption,
    batchDP_subtype_value, batchDP_native_top_witness]))

local macro "batch_dp_stable" : tactic => `(tactic|
  (refine ⟨?_, ?_, rfl, rfl⟩
   · batch_dp_budget
   · batch_dp_chain))

local macro "batch_dp_error" : tactic => `(tactic|
  (try simp only [io_bind, io_pure, List.nil_append, List.cons_append, Prod.fst, Prod.snd]
   refine ⟨⟨?_, ?_⟩, ⟨rfl, rfl⟩, Or.inl ⟨rfl, _, rfl, rfl⟩⟩
   · batch_dp_budget
   · apply batchCausal_sound
     batch_dp_chain))

local macro "batch_dp_call " "(" action:term ")"
    value:ident next:ident nextTable:ident : tactic => `(tactic|
  (try simp only [io_bind, io_pure, batchDigitObserveDecimal_run,
      List.nil_append, List.cons_append, Prod.fst, Prod.snd]
   rcases ($action) with _ | (⟨_, _, _⟩ | ⟨$value, $next, $nextTable⟩)
   · exact True.intro
   · batch_dp_error
   dsimp only))

local macro "batch_dp_finish" : tactic => `(tactic|
  (try simp only [io_bind, io_pure, List.nil_append, List.cons_append, Prod.fst, Prod.snd]
   refine ⟨⟨?_, ?_⟩, ⟨rfl, rfl⟩, ?_⟩
   · batch_dp_budget
   · apply batchCausal_sound
     batch_dp_chain
   · simp [DigitPositiveTerminal, digitErrors, digitIterations, digitOutputs, digitCalls]))

local macro "batch_dp_generic " ops:ident : tactic => `(tactic|
  (have certificate := batchDPGeneric_from_prefix $ops
   simp only [batchDPGeneric, batchDPLargeStep, batchDPSmallStep, observeDigitPositiveOps,
     io_bind, io_pure, Prod.fst, Prod.snd] at certificate
   apply certificate
   · batch_dp_stable
   all_goals simp [digitPositiveCurrent, digitPositiveNormalized, digitValues,
     digitBooleans, digitOutputs, digitCalls]))

private theorem batchDP_exact_fast {W C P S : Type}
    (trace : List (DigitEvent W C P S)) (event : DigitEvent W C P S)
    (type : IntTy) (source : JInt type) (base : DigitValue C) (literal count : JInt64)
    (herr : digitErrors trace = []) (hlast : trace.getLast? = some event)
    (hcall : event.call = .baseEqual) (hout : event.outcome = .ok (.boolean true))
    (hsource : digitValues .absolute trace = [.native type source])
    (hargs : event.arguments = [.value base, .native literal])
    (hlo : 0 ≤ count.val) (hhi : count.val ≤ 128)
    (hlit : literal.val = 2 ∨ literal.val = 8 ∨ literal.val = 16)
    (hm : DigitMathematicalCount (source.val % ((2 : Int) ^ type.bits)).toNat
      literal.val.toNat count.val.toNat) :
    DigitPositiveTerminal trace (.ok (.native .i64 count)) := by
  refine ⟨herr, event, hlast, Or.inr (Or.inl ⟨hcall, hout, count, rfl, hlo, hhi, ?_⟩)⟩
  refine ⟨type, source, base, literal, hsource, hargs, ?_⟩
  rw [if_neg (by rcases hlit with h | h | h <;> omega)]
  exact ⟨hlit, hm⟩

local macro "batch_dp_exact " type:ident source:ident base:ident
    literal:num count:ident hlo:ident hhi:ident hm:ident : tactic => `(tactic|
  (try simp only [io_bind, io_pure, List.nil_append, List.cons_append, Prod.fst, Prod.snd]
   refine ⟨⟨?_, ?_⟩, ⟨rfl, rfl⟩, ?_⟩
   · batch_dp_budget
   · apply batchCausal_sound
     batch_dp_chain
   · apply batchDP_exact_fast _ _ $type $source $base
       (JuliaLean.base.int.lit .i64 $literal) $count
       rfl rfl rfl rfl
     · simp [digitValues, digitOutputs, digitCalls]
     · rfl
     · exact $hlo
     · exact $hhi
     · decide
     · simpa only [← batchDP_unsigned_magnitude,
         show (JuliaLean.base.int.lit .i64 $literal).val.toNat = $literal from rfl] using $hm))

private theorem batchDP_decimal {W C P S : Type}
    (initial : DecimalWorld W) (x b converted : DigitValue C)
    (type : IntTy) (source : JInt type) (world : W)
    (trace : List (DigitEvent (DecimalWorld W) C P S)) (table : DecimalTable)
    (event : DigitEvent (DecimalWorld W) C P S)
    (hs : BatchDPStable initial (world, table) x b trace)
    (hlast : trace.getLast? = some event) (hcall : event.call = .baseEqual)
    (hout : event.outcome = .ok (.boolean true))
    (hsource : digitValues .absolute trace = [.native type source])
    (hargs : event.arguments = [.value converted, .native (JuliaLean.base.int.lit .i64 10)]) :
    BatchDPResult initial x b (fun result next => BatchDPPost initial x b (.ok (result, next)))
      ((do let count ← decimalUnsigned (digitUnsignedOfBits source)
           pure (show DigitValue C from .native .i64 count)) ((world, trace), table)) := by
  obtain ⟨outcome, hr, ho⟩ := decimalUnsignedCurrentTable_proven
    (W × List (DigitEvent (DecimalWorld W) C P S)) (digitUnsignedOfBits source) ((world, trace), table)
  simp only [io_bind, hr]
  cases outcome with
  | error pair =>
      rcases pair with ⟨error, final⟩
      rcases ho with ⟨rfl, rfl, hshort⟩
      refine ⟨⟨hs.1, batchCausal_sound _ _ hs.2.1⟩,
        batchDigitWorlds_accounting _ _ _ hs.2.2.1, Or.inr ?_⟩
      exact ⟨hs.2.2.2, rfl, event, converted, hlast, hcall, hout, hargs⟩
  | ok pair =>
      rcases pair with ⟨count, final⟩
      rcases ho with ⟨rfl, hlo, hhi, expected, hm, hdiff, hstandard⟩
      simp only [io_pure]
      apply batchDP_complete initial (world, table) x b _ trace hs
      refine ⟨hs.2.2.2, event, hlast,
        Or.inr (Or.inl ⟨hcall, hout, count, rfl, hlo, by omega, ?_⟩)⟩
      refine ⟨type, source, converted, JuliaLean.base.int.lit .i64 10,
        hsource, hargs, ?_⟩
      change ∃ expected, DigitMathematicalCount
        (source.val % ((2 : Int) ^ type.bits)).toNat 10 expected ∧
        (count.val - (expected : Int)).natAbs ≤ 1
      refine ⟨expected, ?_, hdiff⟩
      simpa only [DigitMathematicalCount, DecimalMathematicalCount, batchDP_unsigned_magnitude] using hm

set_option maxHeartbeats 800000 in
private theorem batchDigitPositive_accounting : DigitPositiveOpenInvariant := by
  intro W C P S ops x b world table
  refine batchDP_execution _ world table x b ?_
  unfold digitsPositive
  simp only [observeDigitPositiveOps]
  batch_dp_call (ops.initialZero x (JuliaLean.base.int.lit .i64 0) (world, table)) initial w1 t1
  cases initial with
  | true =>
      simp only [ite_true]
      batch_dp_finish
  | false =>
      simp only [Bool.false_eq_true, ite_false]
      batch_dp_call (ops.toInt b (w1, t1)) converted w2 t2
      batch_dp_call (ops.abs x (w2, t2)) absolute w3 t3
      cases absolute with
      | boolean value =>
          simp only [io_bind, io_pure, List.nil_append, List.cons_append, Prod.fst, Prod.snd]
          batch_dp_generic ops
      | customUnsigned value =>
          simp only [io_bind, io_pure, List.nil_append, List.cons_append, Prod.fst, Prod.snd]
          batch_dp_generic ops
      | other value =>
          simp only [io_bind, io_pure, List.nil_append, List.cons_append, Prod.fst, Prod.snd]
          batch_dp_generic ops
      | native type source =>
          simp only [io_bind, batchDP_unsigned_assert, io_pure,
            List.nil_append, List.cons_append, Prod.fst, Prod.snd]
          batch_dp_call (ops.baseEqual converted (JuliaLean.base.int.lit .i64 2) (w3, t3)) binary w4 t4
          cases binary with
          | true =>
              simp only [ite_true]
              let count := digitUnsignedNative JuliaLean.base.int.top_set_bit (digitUnsignedOfBits source)
              have hcounts := batchDP_native_count (digitUnsignedOfBits source) 1 (by decide)
              have hlo : 0 ≤ count.val := hcounts.1
              have hhi : count.val ≤ 128 := hcounts.2.1
              have hm : DigitMathematicalCount (decimalUnsignedMagnitude (digitUnsignedOfBits source))
                  2 count.val.toNat := by simpa using hcounts.2.2.2
              batch_dp_exact type source converted 2 count hlo hhi hm
          | false =>
              simp only [Bool.false_eq_true, ite_false]
              batch_dp_call (ops.baseEqual converted (JuliaLean.base.int.lit .i64 8) (w4, t4)) octal w5 t5
              cases octal with
              | true =>
                  simp only [ite_true]
                  obtain ⟨count, hdivide, hlo, hhi, hm⟩ := batchDP_eight (digitUnsignedOfBits source)
                  simp only [io_bind, JuliaLean.base.io.liftJl, hdivide, io_pure]
                  batch_dp_exact type source converted 8 count hlo hhi hm
              | false =>
                  simp only [Bool.false_eq_true, ite_false]
                  batch_dp_call (ops.baseEqual converted (JuliaLean.base.int.lit .i64 16) (w5, t5)) hexadecimal w6 t6
                  cases hexadecimal with
                  | true =>
                      simp only [ite_true]
                      let count := JuliaLean.base.int.sub
                        (JuliaLean.base.int.shl_Int
                          (digitUnsignedNative JuliaLean.base.int.sizeof (digitUnsignedOfBits source))
                          (JuliaLean.base.int.lit .i64 1))
                        (JuliaLean.base.int.shr_Int
                          (digitUnsignedNative JuliaLean.base.int.leading_zeros (digitUnsignedOfBits source))
                          (JuliaLean.base.int.lit .i64 2))
                      obtain ⟨hlo, hhi, hm⟩ := batchDP_sixteen (digitUnsignedOfBits source)
                      batch_dp_exact type source converted 16 count hlo hhi hm
                  | false =>
                      simp only [Bool.false_eq_true, ite_false]
                      batch_dp_call (ops.baseEqual converted (JuliaLean.base.int.lit .i64 10) (w6, t6)) decimal w7 t7
                      cases decimal with
                      | true =>
                          simp only [ite_true, io_bind, io_pure,
                            List.nil_append, List.cons_append, Prod.fst, Prod.snd]
                          have certificate := @batchDP_decimal W C P S (world, table) x b converted type source w7
                          simp only [io_bind, io_pure] at certificate
                          apply certificate _ t7 _
                          · batch_dp_stable
                          · rfl
                          · rfl
                          · rfl
                          · simp [digitValues, digitOutputs, digitCalls]
                          · rfl
                      | false =>
                          simp only [Bool.false_eq_true, ite_false]
                          batch_dp_call (ops.ispow2 converted (w7, t7)) power w8 t8
                          cases power with
                          | false =>
                              simp only [Bool.false_eq_true, ite_false, io_bind, io_pure,
                                List.nil_append, List.cons_append, Prod.fst, Prod.snd]
                              batch_dp_generic ops
                          | true =>
                              simp only [ite_true]
                              batch_dp_call (ops.trailingZeros converted (w8, t8)) zeros w9 t9
                              batch_dp_call (ops.divrem
                                (digitUnsignedNative JuliaLean.base.int.top_set_bit (digitUnsignedOfBits source))
                                zeros (w9, t9)) pair w10 t10
                              batch_dp_call (ops.indexedFirst pair (JuliaLean.base.int.lit .i64 1) (w10, t10)) first w11 t11
                              rcases first with ⟨quotient, state⟩
                              batch_dp_call (ops.indexedSecond pair (JuliaLean.base.int.lit .i64 2) state (w11, t11)) remainder w12 t12
                              batch_dp_call (ops.iszero remainder (w12, t12)) remainderZero w13 t13
                              cases remainderZero with
                              | true =>
                                  simp only [ite_true]
                                  batch_dp_finish
                              | false =>
                                  simp only [Bool.false_eq_true, ite_false]
                                  batch_dp_call (ops.addOne quotient (JuliaLean.base.int.lit .i64 1) (w13, t13)) result w14 t14
                                  batch_dp_finish


private def batchIOMapWorld {W A : Type} (transform : W → W) :
    Except (JuliaLean.base.io.Error × W) (A × W) → Except (JuliaLean.base.io.Error × W) (A × W)
  | .error (error, world) => .error (error, transform world)
  | .ok (value, world) => .ok (value, transform world)

private def BatchIOMorphism {W A : Type} (transform : W → W)
    (action : JuliaLean.base.io.M W A) : Prop :=
  ∀ world result, action (transform world) = some result →
    ∃ original, action world = some original ∧ result = batchIOMapWorld transform original

private theorem batchIOMorphism_pure {W A : Type} (transform : W → W) (value : A) :
    BatchIOMorphism transform (pure value) := by
  intro world result h
  simp only [io_pure] at h
  cases h
  exact ⟨.ok (value, world), rfl, rfl⟩

private theorem batchIOMorphism_throw {W A : Type} (transform : W → W)
    (error : JuliaLean.base.io.Error) : BatchIOMorphism transform (throw error : JuliaLean.base.io.M W A) := by
  intro world result h
  simp only [io_throw] at h
  cases h
  exact ⟨.error (error, world), rfl, rfl⟩

private theorem batchIOMorphism_lift {W A : Type} (transform : W → W) (action : Jl A) :
    BatchIOMorphism transform (JuliaLean.base.io.liftJl action) := by
  cases action with
  | ok value => exact batchIOMorphism_pure transform value
  | error error => exact batchIOMorphism_throw transform (.jl error)

private theorem batchIOMorphism_bind {W A B : Type} (transform : W → W)
    (action : JuliaLean.base.io.M W A) (next : A → JuliaLean.base.io.M W B)
    (ha : BatchIOMorphism transform action)
    (hn : ∀ value, BatchIOMorphism transform (next value)) :
    BatchIOMorphism transform (action >>= next) := by
  intro world result hrun
  cases hr : action (transform world) with
  | none => simp [io_bind, hr] at hrun
  | some current =>
      obtain ⟨original, ho, he⟩ := ha world current hr
      cases original with
      | error pair =>
          rcases pair with ⟨error, nextWorld⟩
          cases he
          simp only [io_bind, hr] at hrun
          cases hrun
          exact ⟨.error (error, nextWorld), by simp only [io_bind, ho], rfl⟩
      | ok pair =>
          rcases pair with ⟨value, nextWorld⟩
          cases he
          simp only [io_bind, hr] at hrun
          obtain ⟨final, hf, hmap⟩ := hn value nextWorld result hrun
          exact ⟨final, by simpa only [io_bind, ho] using hf, hmap⟩

private theorem batchIOMorphism_if {W A : Type} (transform : W → W)
    (condition : Prop) [Decidable condition] (yes no : JuliaLean.base.io.M W A)
    (hy : BatchIOMorphism transform yes) (hn : BatchIOMorphism transform no) :
    BatchIOMorphism transform (if condition then yes else no) := by
  split <;> assumption

private theorem batchIOMorphism_while {W S A : Type} (transform : W → W)
    (step : S → JuliaLean.base.io.M W (Sum A S))
    (hstep : ∀ state, BatchIOMorphism transform (step state)) (state : S) :
    BatchIOMorphism transform (JuliaLean.base.io.whileLoop step state) := by
  have h : ∀ state current result, JuliaLean.base.io.whileLoop step state current = some result →
      ∀ world, current = transform world →
        ∃ original, JuliaLean.base.io.whileLoop step state world = some original ∧
          result = batchIOMapWorld transform original := by
    apply JuliaLean.base.io.whileLoop.fixpoint_induct step
      (fun loop => ∀ state current result, loop state current = some result →
        ∀ world, current = transform world →
          ∃ original, JuliaLean.base.io.whileLoop step state world = some original ∧
            result = batchIOMapWorld transform original)
    · refine Lean.Order.admissible_pi_apply
        (fun (state : S) (f : JuliaLean.base.io.M W A) =>
          ∀ current result, f current = some result →
            ∀ world, current = transform world →
              ∃ original, JuliaLean.base.io.whileLoop step state world = some original ∧
                result = batchIOMapWorld transform original) ?_
      intro state
      refine Lean.Order.admissible_pi_apply
        (fun (current : W) (r : Option (Except (JuliaLean.base.io.Error × W) (A × W))) =>
          ∀ result, r = some result → ∀ world, current = transform world →
            ∃ original, JuliaLean.base.io.whileLoop step state world = some original ∧
              result = batchIOMapWorld transform original) ?_
      intro current
      refine Lean.Order.admissible_pi
        (fun (r : Option (Except (JuliaLean.base.io.Error × W) (A × W)))
          (result : Except (JuliaLean.base.io.Error × W) (A × W)) =>
          r = some result → ∀ world, current = transform world →
            ∃ original, JuliaLean.base.io.whileLoop step state world = some original ∧
              result = batchIOMapWorld transform original) ?_
      intro result
      exact Lean.Order.Option.admissible_eq_some _ result
    · intro loop ih state current result hrun world heq
      subst current
      cases hs : step state (transform world) with
      | none => simp [hs] at hrun
      | some selected =>
          obtain ⟨original, ho, he⟩ := hstep state world selected hs
          cases original with
          | error pair =>
              rcases pair with ⟨error, next⟩
              cases he
              simp [hs] at hrun
              cases hrun
              refine ⟨.error (error, next), ?_, rfl⟩
              rw [JuliaLean.base.io.whileLoop.eq_def]
              simp only [io_bind, ho]
          | ok pair =>
              rcases pair with ⟨branch, next⟩
              cases branch with
              | inl value =>
                  cases he
                  simp [hs] at hrun
                  cases hrun
                  refine ⟨.ok (value, next), ?_, rfl⟩
                  rw [JuliaLean.base.io.whileLoop.eq_def]
                  simp only [io_bind, ho, io_pure]
              | inr successor =>
                  cases he
                  simp [hs] at hrun
                  obtain ⟨final, hf, hm⟩ := ih successor (transform next) result hrun next rfl
                  refine ⟨final, ?_, hm⟩
                  rw [JuliaLean.base.io.whileLoop.eq_def]
                  simpa only [io_bind, ho] using hf
  intro world result hr
  exact h state (transform world) result hr world rfl

private def batchDigitPrefix {W C P S : Type}
    (prior : List (DigitEvent (DecimalWorld W) C P S))
    (current : DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S))) :=
  ((current.1.1, prior ++ current.1.2), current.2)

private theorem batchDigitPrefix_observe {W C P S R : Type}
    (prior : List (DigitEvent (DecimalWorld W) C P S))
    (call : DigitCall) (arguments : List (DigitAtom C P S)) (encode : R → DigitAtom C P S)
    (action : JuliaLean.base.io.M (DecimalWorld W) R) :
    BatchIOMorphism (batchDigitPrefix prior) (digitObserveDecimal call arguments encode action) := by
  rintro ⟨⟨world, trace⟩, table⟩ result hr
  simp only [batchDigitPrefix, batchDigitObserveDecimal_run] at hr ⊢
  cases h : action (world, table) with
  | none => simp [h] at hr
  | some selected =>
      cases selected with
      | error pair =>
          rcases pair with ⟨error, next, nextTable⟩
          simp only [h] at hr
          cases hr
          refine ⟨.error (error, ((next, trace ++
            [⟨call, arguments, (world, table), .error error, (next, nextTable)⟩]), nextTable)), ?_, ?_⟩
          · simp only [h]
          · simp only [batchIOMapWorld, batchDigitPrefix, List.append_assoc]
      | ok pair =>
          rcases pair with ⟨value, next, nextTable⟩
          simp only [h] at hr
          cases hr
          refine ⟨.ok (value, ((next, trace ++
            [⟨call, arguments, (world, table), .ok (encode value), (next, nextTable)⟩]), nextTable)), ?_, ?_⟩
          · simp only [h]
          · simp only [batchIOMapWorld, batchDigitPrefix, List.append_assoc]

private theorem batchDigitPrefix_read {W C P S : Type}
    (prior : List (DigitEvent (DecimalWorld W) C P S)) (index : JInt64) :
    BatchIOMorphism (batchDigitPrefix prior) (decimalReadTable index) := by
  rintro ⟨⟨world, trace⟩, table⟩ result hr
  simp only [decimalReadTable, io_bind, JuliaLean.base.io.getWorld, batchDigitPrefix] at hr ⊢
  cases h : (JuliaLean.base.array.mutableGet table.handle index).run table.memory with
  | mk outcome memory =>
      cases outcome with
      | error error =>
          simp only [h, io_throw] at hr
          cases hr
          exact ⟨.error (decimalArrayError error, ((world, trace), table)), by simp only [h, io_throw], rfl⟩
      | ok value =>
          simp only [h, io_pure] at hr
          cases hr
          exact ⟨.ok (value, ((world, trace), table)), by simp only [h, io_pure], rfl⟩

private theorem batchDigitPrefix_bit64 {W C P S : Type}
    (prior : List (DigitEvent (DecimalWorld W) C P S)) {t : IntTy} (value : JInt t) :
    BatchIOMorphism (batchDigitPrefix prior) (bitDigits64Body value) := by
  unfold bitDigits64Body
  apply batchIOMorphism_bind
  · exact batchDigitPrefix_read _ _
  · intro result
    exact batchIOMorphism_pure _ _

private theorem batchDigitPrefix_decimal {W C P S : Type}
    (prior : List (DigitEvent (DecimalWorld W) C P S)) (value : DecimalUnsigned) :
    BatchIOMorphism (batchDigitPrefix prior) (decimalUnsigned value) := by
  cases value with
  | small value =>
      cases value <;> exact batchDigitPrefix_bit64 _ _
  | u128 value =>
      unfold decimalUnsigned bitDigits128
      apply batchIOMorphism_bind
      · apply batchIOMorphism_while
        intro state
        split
        · apply batchIOMorphism_bind
          · exact batchIOMorphism_lift _ _
          · intro result
            exact batchIOMorphism_pure _ _
        · exact batchIOMorphism_pure _ _
      · rintro ⟨reduced, count⟩
        apply batchIOMorphism_bind
        · exact batchIOMorphism_lift _ _
        · intro narrowed
          apply batchIOMorphism_bind
          · exact batchDigitPrefix_bit64 _ _
          · intro digits
            exact batchIOMorphism_pure _ _

private theorem batchDigitPrefix_assert {W C P S : Type}
    (prior : List (DigitEvent (DecimalWorld W) C P S)) (value : DigitValue C) :
    BatchIOMorphism (batchDigitPrefix prior) (digitAssertUnsigned value) := by
  unfold digitAssertUnsigned
  apply batchIOMorphism_if
  · exact batchIOMorphism_pure _ _
  · exact batchIOMorphism_throw _ _

local syntax "batch_digit_sim" : tactic
macro_rules
| `(tactic| batch_digit_sim) => `(tactic|
  first
  | exact batchDigitPrefix_observe _ _ _ _ _
  | exact batchDigitPrefix_assert _ _
  | exact batchDigitPrefix_decimal _ _
  | exact batchIOMorphism_pure _ _
  | exact batchIOMorphism_throw _ _
  | exact batchIOMorphism_lift _ _
  | (apply batchIOMorphism_bind
     · batch_digit_sim
     · intro value
       batch_digit_sim)
  | (apply batchIOMorphism_if
     · batch_digit_sim
     · batch_digit_sim)
  | (apply batchIOMorphism_while
     intro state
     batch_digit_sim)
  | (split <;> batch_digit_sim))

private theorem batchDigitPrefix_negative {W C P S : Type}
    (ops : DigitNegativeOps W C) (prior : List (DigitEvent (DecimalWorld W) C P S))
    (x b : DigitValue C) :
    BatchIOMorphism (batchDigitPrefix prior)
      (digitsNegative (observeDigitNegativeOps (P := P) (S := S) ops) x b) := by
  unfold digitsNegative observeDigitNegativeOps
  batch_digit_sim

private theorem batchDigitPrefix_positive {W C P S : Type}
    (ops : DigitPositiveOps W C P S) (prior : List (DigitEvent (DecimalWorld W) C P S))
    (x b : DigitValue C) :
    BatchIOMorphism (batchDigitPrefix prior) (digitsPositive (observeDigitPositiveOps ops) x b) := by
  unfold digitsPositive observeDigitPositiveOps
  dsimp only
  batch_digit_sim

private theorem batchDigitWorlds_of_accounting {W C P S : Type} (initial final : W)
    (trace : List (DigitEvent W C P S)) (h : DigitWorldAccounting initial final trace) :
    BatchDigitWorlds initial final trace := by
  revert h
  induction trace generalizing initial with
  | nil =>
      intro h
      have he : final = initial := h.2
      subst final
      rfl
  | cons event rest ih =>
      intro h
      have hhead : event.before = initial ∧
          rest.map DigitEvent.before = (event.after :: rest.map DigitEvent.after).take rest.length := by
        simpa only [DigitWorldAccounting, List.map_cons, List.length_cons,
          List.take_succ_cons, List.cons.injEq] using h.1
      have htail : DigitWorldAccounting event.after final rest := by
        refine ⟨hhead.2, ?_⟩
        cases rest with
        | nil => simpa using h.2
        | cons next tail =>
            have hlast := List.getLast?_eq_some_getLast (List.cons_ne_nil next tail)
            simpa [DigitWorldAccounting, List.getLast?_cons_cons, hlast] using h.2
      have hi := ih event.after htail
      change (event.before :: rest.map DigitEvent.before) ++ [final] =
        initial :: event.after :: rest.map DigitEvent.after
      rw [List.cons_append, hi, hhead.1]

private theorem batchDigitWorlds_join {W C P S : Type} (initial middle final : W)
    (prior trace : List (DigitEvent W C P S))
    (hp : BatchDigitWorlds initial middle prior)
    (ht : BatchDigitWorlds middle final trace) :
    BatchDigitWorlds initial final (prior ++ trace) := by
  unfold BatchDigitWorlds at hp ht ⊢
  rw [List.map_append, List.map_append, List.append_assoc, ht,
    ← List.singleton_append, ← List.append_assoc, hp]
  rfl

private theorem batchCausal_join {A : Type} (condition : List A → A → Prop)
    (prior xs ys : List A) (hx : BatchCausalChain condition prior xs)
    (hy : BatchCausalChain condition (prior ++ xs) ys) :
    BatchCausalChain condition prior (xs ++ ys) := by
  revert hx hy
  induction xs generalizing prior with
  | nil =>
      intro hx hy
      simpa [BatchCausalChain] using hy
  | cons first rest ih =>
      intro hx hy
      refine ⟨hx.1, ih (prior ++ [first]) hx.2 ?_⟩
      simpa only [List.append_assoc, List.singleton_append] using hy

private theorem batchCausal_from_splits {A : Type} (condition : List A → A → Prop)
    (prior trace : List A)
    (h : ∀ before event after, trace = before ++ event :: after → condition (prior ++ before) event) :
    BatchCausalChain condition prior trace := by
  revert h
  induction trace generalizing prior with
  | nil => intro h; trivial
  | cons first rest ih =>
      intro h
      refine ⟨by simpa using h [] first rest rfl, ?_⟩
      apply ih
      intro before event after heq
      have hn := h (first :: before) event after (by simp only [List.cons_append, heq])
      simpa only [List.append_assoc, List.singleton_append] using hn

private def BatchDDKind (negative : Bool) (call : DigitCall) : Bool :=
  if negative then digitNegativeCall call else digitPositiveCall call

private theorem digitPositiveCall_not_negative (call : DigitCall)
    (h : digitPositiveCall call = true) : digitNegativeCall call = false := by
  cases call <;> simp_all [digitPositiveCall, digitNegativeCall]

private theorem batchDDKind_of_event {W C P S : Type} (negative : Bool)
    (x b : DigitValue C) (before : List (DigitEvent W C P S)) (event : DigitEvent W C P S)
    (h : if negative then DigitNegativeCausal x b before event else DigitPositiveCausal x b before event) :
    BatchDDKind negative event.call = true := by
  rcases event with ⟨call, arguments, beforeWorld, outcome, after⟩
  cases negative <;> cases call <;>
    simp_all [BatchDDKind, DigitNegativeCausal, DigitPositiveCausal,
      digitNegativeCall, digitPositiveCall]

private theorem batchDD_member_split {A : Type} (trace : List A) (event : A)
    (h : event ∈ trace) : ∃ before after, trace = before ++ event :: after := by
  revert h
  induction trace with
  | nil => intro h; cases h
  | cons first rest ih =>
      intro h
      rcases List.mem_cons.mp h with he | hr
      · subst first
        exact ⟨[], rest, rfl⟩
      · obtain ⟨before, after, he⟩ := ih hr
        exact ⟨first :: before, after, by simp only [List.cons_append, he]⟩

private theorem batchDDKind_of_causal {W C P S : Type} (negative : Bool)
    (x b : DigitValue C) (trace : List (DigitEvent W C P S))
    (h : ∀ before event after, trace = before ++ event :: after →
      if negative then DigitNegativeCausal x b before event else DigitPositiveCausal x b before event) :
    ∀ event ∈ trace, BatchDDKind negative event.call = true := by
  intro event he
  obtain ⟨before, after, htrace⟩ := batchDD_member_split trace event he
  exact batchDDKind_of_event negative x b before event (h before event after htrace)

private theorem batchDDKind_prefix {W C P S : Type} (negative : Bool)
    (trace before : List (DigitEvent W C P S)) (event : DigitEvent W C P S) (after : List (DigitEvent W C P S))
    (hk : ∀ e ∈ trace, BatchDDKind negative e.call = true)
    (heq : trace = before ++ event :: after) :
    ∀ e ∈ before, BatchDDKind negative e.call = true := by
  intro e he
  apply hk e
  rw [heq]
  exact List.mem_append_left _ he

private theorem batchDDKind_clean {W C P S : Type} (negative : Bool)
    (trace : List (DigitEvent W C P S))
    (hk : ∀ event ∈ trace, BatchDDKind negative event.call = true) :
    digitCalls .lessBase trace = [] ∧ digitCalls .greaterBase trace = [] ∧
    digitCalls .negativeOverride trace = [] ∧ digitCalls .positiveOverride trace = [] ∧
    digitBooleans .lessBase trace = [] ∧ digitBooleans .greaterBase trace = [] ∧
    trace.filter (fun event => BatchDDKind negative event.call) = trace := by
  have noOuter (call : DigitCall)
      (hc : call ∈ [.lessBase, .greaterBase, .negativeOverride, .positiveOverride]) :
      digitCalls call trace = [] := by
    unfold digitCalls
    apply List.filter_eq_nil_iff.mpr
    intro event he hm
    have eq : event.call = call := beq_iff_eq.mp hm
    have h := hk event he
    rw [eq] at h
    cases call <;> cases negative <;>
      simp_all [BatchDDKind, digitNegativeCall, digitPositiveCall]
  have hl := noOuter .lessBase (by simp)
  have hg := noOuter .greaterBase (by simp)
  refine ⟨hl, hg, noOuter .negativeOverride (by simp), noOuter .positiveOverride (by simp),
    ?_, ?_, List.filter_eq_self.mpr hk⟩
  · simp [digitBooleans, digitOutputs, hl]
  · simp [digitBooleans, digitOutputs, hg]

private theorem batchDDLast {A : Type} (prior trace : List A) (hne : trace ≠ []) :
    (prior ++ trace).getLast? = trace.getLast? := by
  rw [List.getLast?_append, List.getLast?_eq_some_getLast hne] <;> rfl

private theorem batchDDNegative_nonempty {W C P S : Type} (x : DigitValue C)
    (trace : List (DigitEvent W C P S)) (result : Except JuliaLean.base.io.Error (DigitValue C))
    (h : DigitNegativeTerminal x trace result) : trace ≠ [] := by
  intro he
  subst trace
  cases result <;> simp [DigitNegativeTerminal, DigitSelectedError, digitErrors] at h

private theorem batchDDPositive_nonempty {W C P S : Type}
    (trace : List (DigitEvent W C P S)) (result : Except JuliaLean.base.io.Error (DigitValue C))
    (h : DigitPositiveTerminal trace result) : trace ≠ [] := by
  intro he
  subst trace
  cases result <;> simp [DigitPositiveTerminal, DigitSelectedError, DigitDecimalBoundsError, digitErrors] at h

private def BatchDDOuter {W C P S : Type} (trace : List (DigitEvent W C P S)) : Prop :=
  ∀ event ∈ trace, (event.call = .lessBase ∨ event.call = .greaterBase) ∧
    ∃ value, event.outcome = .ok (.boolean value)

private theorem batchDDNegative_terminal {W C P S : Type} (x : DigitValue C)
    (prior trace : List (DigitEvent W C P S)) (result : Except JuliaLean.base.io.Error (DigitValue C))
    (hp : BatchDDOuter prior) (ht : DigitNegativeTerminal x trace result) :
    DigitNegativeTerminal x (prior ++ trace) result := by
  revert hp
  induction prior with
  | nil => intro hp; simpa using ht
  | cons event rest ih =>
      intro hp
      obtain ⟨hc, value, ho⟩ := hp event (by simp)
      have hr := ih (fun e he => hp e (by simp [he]))
      have hn := batchDDNegative_nonempty x (rest ++ trace) result hr
      have hl : (event :: (rest ++ trace)).getLast? = (rest ++ trace).getLast? :=
        batchDDLast [event] (rest ++ trace) hn
      cases result with
      | error error =>
          rcases hc with hc | hc <;>
            simpa [DigitNegativeTerminal, DigitSelectedError, digitErrors, ho, hc, hl] using hr
      | ok value =>
          rcases hc with hc | hc <;>
            simpa [DigitNegativeTerminal, digitErrors, digitValues, digitBooleans,
              digitOutputs, digitCalls, ho, hc, hl] using hr

private theorem batchDDPositive_terminal {W C P S : Type}
    (prior trace : List (DigitEvent W C P S)) (result : Except JuliaLean.base.io.Error (DigitValue C))
    (hp : BatchDDOuter prior) (ht : DigitPositiveTerminal trace result) :
    DigitPositiveTerminal (prior ++ trace) result := by
  revert hp
  induction prior with
  | nil => intro hp; simpa using ht
  | cons event rest ih =>
      intro hp
      obtain ⟨hc, value, ho⟩ := hp event (by simp)
      have hr := ih (fun e he => hp e (by simp [he]))
      have hn := batchDDPositive_nonempty (rest ++ trace) result hr
      have hl : (event :: (rest ++ trace)).getLast? = (rest ++ trace).getLast? :=
        batchDDLast [event] (rest ++ trace) hn
      cases result with
      | error error =>
          rcases hc with hc | hc <;>
            simpa [DigitPositiveTerminal, DigitSelectedError, DigitDecimalBoundsError,
              digitErrors, ho, hc, hl] using hr
      | ok value =>
          rcases hc with hc | hc <;>
            simpa [DigitPositiveTerminal, DigitNativeFastCount, digitErrors, digitValues,
              digitIterations, digitBooleans, digitOutputs, digitCalls, ho, hc, hl] using hr

private theorem batchDDOuter_filters {W C P S : Type} (trace : List (DigitEvent W C P S))
    (h : BatchDDOuter trace) :
    trace.filter (fun event => digitNegativeCall event.call) = [] ∧
    trace.filter (fun event => digitPositiveCall event.call) = [] := by
  revert h
  induction trace with
  | nil => intro h; simp
  | cons event rest ih =>
      intro h
      obtain ⟨hc, value, ho⟩ := h event (by simp)
      have hr := ih (fun e he => h e (by simp [he]))
      rcases hc with hc | hc <;>
        simp_all [digitNegativeCall, digitPositiveCall]

private def BatchDDPrefix {W C P S : Type} (decimal negative : Bool)
    (initial middle : DecimalWorld W) (x b : DigitValue C)
    (prior : List (DigitEvent (DecimalWorld W) C P S)) : Prop :=
  BatchDDOuter prior ∧ BatchCausalChain (DigitDispatchCausal decimal x b) [] prior ∧
  BatchDigitWorlds initial middle prior ∧
  (digitCalls .lessBase prior).length = (if decimal then 0 else 1) ∧
  (digitCalls .greaterBase prior).length ≤ 1 ∧
  digitCalls .negativeOverride prior = [] ∧ digitCalls .positiveOverride prior = [] ∧
  (if negative then decimal = false ∧ digitBooleans .lessBase prior = [true]
   else decimal = true ∨ (digitBooleans .lessBase prior = [false] ∧ digitBooleans .greaterBase prior = [true]))

private def BatchDDInvariant {W C P S : Type} (decimal : Bool) (x b : DigitValue C)
    (trace : List (DigitEvent W C P S)) : Prop :=
  (digitCalls .lessBase trace).length = (if decimal then 0 else 1) ∧
  (digitCalls .greaterBase trace).length ≤ 1 ∧
  (digitCalls .negativeOverride trace).length + (digitCalls .positiveOverride trace).length ≤ 1 ∧
  (∀ before event after, trace = before ++ event :: after → DigitDispatchCausal decimal x b before event)

private def BatchDDPost {W C P S : Type} (initial : DecimalWorld W) (decimal : Bool) (x b : DigitValue C) :
    Except
      (JuliaLean.base.io.Error × DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S)))
      (DigitValue C × DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S))) → Prop
  | .error (error, ((world, trace), table)) =>
      BatchDDInvariant decimal x b trace ∧ DigitWorldAccounting initial (world, table) trace ∧
        DigitDispatchTerminal x trace (.error error)
  | .ok (value, ((world, trace), table)) =>
      BatchDDInvariant decimal x b trace ∧ DigitWorldAccounting initial (world, table) trace ∧
        DigitDispatchTerminal x trace (.ok value)

private theorem batchDD_execution {W C P S : Type}
    (action : JuliaLean.base.io.M (DecimalWorld (W × List (DigitEvent (DecimalWorld W) C P S)))
      (DigitValue C)) (world : W) (table : DecimalTable) (decimal : Bool) (x b : DigitValue C) :
    (match action ((world, []), table) with
      | none => True
      | some result => BatchDDPost (world, table) decimal x b result) →
    DigitDecimalExecution action world table (BatchDDInvariant decimal x b)
      (DigitDispatchTerminal x) := by
  unfold DigitDecimalExecution
  rcases (action ((world, []), table)) with _ | (⟨_, ⟨⟨_, _⟩, _⟩⟩ | ⟨_, ⟨⟨_, _⟩, _⟩⟩) <;>
    exact id

private theorem batchDD_join {W C P S : Type} (decimal negative : Bool)
    (initial middle final : DecimalWorld W) (x b : DigitValue C)
    (prior trace : List (DigitEvent (DecimalWorld W) C P S))
    (result : Except JuliaLean.base.io.Error (DigitValue C))
    (hp : BatchDDPrefix decimal negative initial middle x b prior)
    (hc : ∀ before event after, trace = before ++ event :: after →
      if negative then DigitNegativeCausal x b before event else DigitPositiveCausal x b before event)
    (hw : DigitWorldAccounting middle final trace)
    (ht : if negative then DigitNegativeTerminal x trace result else DigitPositiveTerminal trace result) :
    BatchDDInvariant decimal x b (prior ++ trace) ∧
      DigitWorldAccounting initial final (prior ++ trace) ∧
      DigitDispatchTerminal x (prior ++ trace) result := by
  rcases hp with ⟨houter, hpchain, hpworld, hless, hgreater, hn, hp, hselected⟩
  have hk := batchDDKind_of_causal negative x b trace hc
  obtain ⟨hlessT, hgreaterT, hnT, hpT, hlessBool, hgreaterBool, hfilter⟩ :=
    batchDDKind_clean negative trace hk
  obtain ⟨hfilterN, hfilterP⟩ := batchDDOuter_filters prior houter
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [batchDigitCalls_append, hlessT, List.append_nil] using hless
  · simpa only [batchDigitCalls_append, hgreaterT, List.append_nil] using hgreater
  · simp only [batchDigitCalls_append, hn, hp, hnT, hpT, List.append_nil, List.length_nil]
    omega
  · apply batchCausal_sound
    apply batchCausal_join (DigitDispatchCausal decimal x b) [] prior trace hpchain
    apply batchCausal_from_splits
    intro before event after heq
    have he := hc before event after heq
    have hkind := hk event (by rw [heq]; simp)
    have hbk := batchDDKind_prefix negative trace before event after hk heq
    obtain ⟨_, _, _, _, hlessB, hgreaterB, hfilterB⟩ := batchDDKind_clean negative before hbk
    cases negative with
    | true =>
        have hn : digitNegativeCall event.call = true := hkind
        change DigitDispatchCausal decimal x b (prior ++ before) event
        simp only [DigitDispatchCausal, hn, ite_true]
        refine ⟨hselected.1, ?_, ?_⟩
        · rw [batchDigitBooleans_append, hselected.2, hlessB, List.append_nil]
        · rw [List.filter_append, hfilterN]
          change before.filter (fun e => digitNegativeCall e.call) = before at hfilterB
          rw [List.nil_append, hfilterB]
          exact he
    | false =>
        have hp : digitPositiveCall event.call = true := hkind
        have hn := digitPositiveCall_not_negative event.call hp
        change DigitDispatchCausal decimal x b (prior ++ before) event
        simp only [DigitDispatchCausal, hn, hp, Bool.false_eq_true, ite_false, ite_true]
        refine ⟨?_, ?_⟩
        · simpa only [batchDigitBooleans_append, hlessB, hgreaterB, List.append_nil,
            Bool.false_eq_true, ite_false] using hselected
        · rw [List.filter_append, hfilterP]
          change before.filter (fun e => digitPositiveCall e.call) = before at hfilterB
          rw [List.nil_append, hfilterB]
          exact he
  · exact batchDigitWorlds_accounting _ _ _ (batchDigitWorlds_join initial middle final prior trace
      hpworld (batchDigitWorlds_of_accounting middle final trace hw))
  · cases negative with
    | true =>
        have h := batchDDNegative_terminal x prior trace result houter ht
        cases result with
        | ok value => exact Or.inl h
        | error error => exact Or.inl h
    | false =>
        have h := batchDDPositive_terminal prior trace result houter ht
        cases result with
        | ok value => exact Or.inr (Or.inl h)
        | error error =>
            rcases h with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)

private theorem batchDD_default_negative {W C P S : Type}
    (ops : DigitNegativeOps W C) (decimal : Bool) (initial : DecimalWorld W)
    (x b : DigitValue C) (world : W) (table : DecimalTable)
    (prior : List (DigitEvent (DecimalWorld W) C P S))
    (hp : BatchDDPrefix decimal true initial (world, table) x b prior) :
    match digitsNegative (observeDigitNegativeOps (P := P) (S := S) ops) x b ((world, prior), table) with
    | none => True
    | some result => BatchDDPost initial decimal x b result := by
  cases hr : digitsNegative (observeDigitNegativeOps (P := P) (S := S) ops) x b ((world, prior), table) with
  | none => trivial
  | some result =>
      obtain ⟨original, ho, he⟩ := batchDigitPrefix_negative ops prior x b ((world, []), table) result
        (by simpa only [batchDigitPrefix, List.append_nil] using hr)
      have h := batchDigitNegative_polymorphic W C P S ops x b world table
      unfold DigitDecimalExecution at h
      rw [ho] at h
      cases original with
      | error pair =>
          rcases pair with ⟨error, ⟨final, trace⟩, finalTable⟩
          cases he
          exact batchDD_join decimal true initial (world, table) (final, finalTable) x b prior trace
            (.error error) hp h.1.2.2 h.2.1 h.2.2
      | ok pair =>
          rcases pair with ⟨value, ⟨final, trace⟩, finalTable⟩
          cases he
          exact batchDD_join decimal true initial (world, table) (final, finalTable) x b prior trace
            (.ok value) hp h.1.2.2 h.2.1 h.2.2

private theorem batchDD_default_positive {W C P S : Type}
    (ops : DigitPositiveOps W C P S) (decimal : Bool) (initial : DecimalWorld W)
    (x b : DigitValue C) (world : W) (table : DecimalTable)
    (prior : List (DigitEvent (DecimalWorld W) C P S))
    (hp : BatchDDPrefix decimal false initial (world, table) x b prior) :
    match digitsPositive (observeDigitPositiveOps ops) x b ((world, prior), table) with
    | none => True
    | some result => BatchDDPost initial decimal x b result := by
  cases hr : digitsPositive (observeDigitPositiveOps ops) x b ((world, prior), table) with
  | none => trivial
  | some result =>
      obtain ⟨original, ho, he⟩ := batchDigitPrefix_positive ops prior x b ((world, []), table) result
        (by simpa only [batchDigitPrefix, List.append_nil] using hr)
      have h := batchDigitPositive_accounting W C P S ops x b world table
      unfold DigitDecimalExecution at h
      rw [ho] at h
      cases original with
      | error pair =>
          rcases pair with ⟨error, ⟨final, trace⟩, finalTable⟩
          cases he
          exact batchDD_join decimal false initial (world, table) (final, finalTable) x b prior trace
            (.error error) hp h.1.2 h.2.1 h.2.2
      | ok pair =>
          rcases pair with ⟨value, ⟨final, trace⟩, finalTable⟩
          cases he
          exact batchDD_join decimal false initial (world, table) (final, finalTable) x b prior trace
            (.ok value) hp h.1.2 h.2.1 h.2.2

private theorem batchDDOuter_errors {W C P S : Type} (trace : List (DigitEvent W C P S))
    (h : BatchDDOuter trace) : digitErrors trace = [] := by
  revert h
  induction trace with
  | nil => intro h; rfl
  | cons event rest ih =>
      intro h
      obtain ⟨_, value, ho⟩ := h event (by simp)
      have hr := ih (fun e he => h e (by simp [he]))
      simpa only [digitErrors, List.filterMap_cons, ho] using hr

private theorem batchDDPrefix_invariant {W C P S : Type} (decimal negative : Bool)
    (initial middle : DecimalWorld W) (x b : DigitValue C)
    (prior : List (DigitEvent (DecimalWorld W) C P S))
    (hp : BatchDDPrefix decimal negative initial middle x b prior) :
    BatchDDInvariant decimal x b prior := by
  rcases hp with ⟨houter, hchain, hworld, hless, hgreater, hn, hp, hselected⟩
  exact ⟨hless, hgreater, by simp only [hn, hp, List.length_nil]; omega,
    batchCausal_sound _ _ hchain⟩

private theorem batchDD_bool {W C P S : Type} (decimal negative : Bool)
    (initial middle : DecimalWorld W) (value : Bool) (b : DigitValue C)
    (prior : List (DigitEvent (DecimalWorld W) C P S))
    (hp : BatchDDPrefix decimal negative initial middle (.boolean value) b prior) :
    BatchDDPost initial decimal (.boolean value) b
      (.ok (.native .i64 (JuliaLean.base.int.ofBool .i64 value), ((middle.1, prior), middle.2))) := by
  refine ⟨batchDDPrefix_invariant decimal negative _ _ _ _ _ hp,
    batchDigitWorlds_accounting _ _ _ hp.2.2.1, Or.inr (Or.inr (Or.inr ?_))⟩
  exact ⟨batchDDOuter_errors prior hp.1, value, rfl, rfl⟩

private theorem batchDD_override {W C P S : Type} (decimal negative : Bool)
    (initial : DecimalWorld W) (x b : DigitValue C) (world : W) (table : DecimalTable)
    (prior : List (DigitEvent (DecimalWorld W) C P S))
    (callee : DigitValue C → DigitValue C → JuliaLean.base.io.M (DecimalWorld W) (DigitValue C))
    (hp : BatchDDPrefix decimal negative initial (world, table) x b prior) :
    match digitObserveDecimal (if negative then .negativeOverride else .positiveOverride)
        [.value x, .value b] .value (callee x b) ((world, prior), table) with
    | none => True
    | some result => BatchDDPost initial decimal x b result := by
  rcases hp with ⟨houter, hpchain, hpworld, hless, hgreater, hn, hp, hselected⟩
  have herr := batchDDOuter_errors prior houter
  have hcausal (outcome : Except JuliaLean.base.io.Error (DigitAtom C P S)) (next : DecimalWorld W) :
      DigitDispatchCausal decimal x b prior
        ⟨(if negative then .negativeOverride else .positiveOverride),
          [.value x, .value b], (world, table), outcome, next⟩ := by
    cases negative with
    | false =>
        exact ⟨hselected, rfl⟩
    | true =>
        exact ⟨hselected.1, hselected.2, rfl⟩
  have hinvariant (outcome : Except JuliaLean.base.io.Error (DigitAtom C P S)) (next : DecimalWorld W) :
      BatchDDInvariant decimal x b (prior ++
        [⟨(if negative then .negativeOverride else .positiveOverride),
          [.value x, .value b], (world, table), outcome, next⟩]) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases negative <;> simpa [batchDigitCalls_append, digitCalls] using hless
    · cases negative <;> simpa [batchDigitCalls_append, digitCalls] using hgreater
    · simp only [batchDigitCalls_append, hn, hp, List.length_append, List.length_nil,
        batchDigitCalls_singleton]
      cases negative <;> simp
    · apply batchCausal_sound
      apply batchCausal_append_one _ [] prior _ hpchain
      exact hcausal outcome next
  rw [batchDigitObserveDecimal_run]
  cases h : callee x b (world, table) with
  | none => trivial
  | some result =>
      cases result with
      | error pair =>
          rcases pair with ⟨error, next, nextTable⟩
          refine ⟨hinvariant _ _, ?_, Or.inl ?_⟩
          · exact batchDigitWorlds_accounting _ _ _
              (batchDigitWorlds_append initial (world, table) (next, nextTable) prior _ _ _ hpworld)
          · refine ⟨?_, _, List.getLast?_concat, rfl⟩
            rw [batchDigitErrors_append, herr]
            rfl
      | ok pair =>
          rcases pair with ⟨value, next, nextTable⟩
          refine ⟨hinvariant _ _, ?_, Or.inr (Or.inr (Or.inl ?_))⟩
          · exact batchDigitWorlds_accounting _ _ _
              (batchDigitWorlds_append initial (world, table) (next, nextTable) prior _ _ _ hpworld)
          · refine ⟨?_, _, List.getLast?_concat, ?_, rfl⟩
            · rw [batchDigitErrors_append, herr]
              rfl
            cases negative <;> simp

private theorem batchDD_selected_negative {W C P S : Type}
    (ops : DigitDispatchOps W C P S) (decimal : Bool) (initial : DecimalWorld W)
    (x b : DigitValue C) (world : W) (table : DecimalTable)
    (prior : List (DigitEvent (DecimalWorld W) C P S))
    (hp : BatchDDPrefix decimal true initial (world, table) x b prior) :
    match digitsNegativeSelected (observeDigitDispatchOps ops) x b ((world, prior), table) with
    | none => True
    | some result => BatchDDPost initial decimal x b result := by
  unfold digitsNegativeSelected observeDigitDispatchOps
  dsimp only
  cases hs : ops.selectNegative x b with
  | custom callee => exact batchDD_override decimal true initial x b world table prior callee hp
  | base =>
      cases x with
      | boolean value => exact batchDD_bool decimal true initial (world, table) value b prior hp
      | native type value => exact batchDD_default_negative ops.negative decimal initial _ b world table prior hp
      | customUnsigned value => exact batchDD_default_negative ops.negative decimal initial _ b world table prior hp
      | other value => exact batchDD_default_negative ops.negative decimal initial _ b world table prior hp

private theorem batchDD_selected_positive {W C P S : Type}
    (ops : DigitDispatchOps W C P S) (decimal : Bool) (initial : DecimalWorld W)
    (x b : DigitValue C) (world : W) (table : DecimalTable)
    (prior : List (DigitEvent (DecimalWorld W) C P S))
    (hp : BatchDDPrefix decimal false initial (world, table) x b prior) :
    match digitsPositiveSelected (observeDigitDispatchOps ops) x b ((world, prior), table) with
    | none => True
    | some result => BatchDDPost initial decimal x b result := by
  unfold digitsPositiveSelected observeDigitDispatchOps
  dsimp only
  cases hs : ops.selectPositive x b with
  | custom callee => exact batchDD_override decimal false initial x b world table prior callee hp
  | base =>
      cases x with
      | boolean value => exact batchDD_bool decimal false initial (world, table) value b prior hp
      | native type value => exact batchDD_default_positive ops.positive decimal initial _ b world table prior hp
      | customUnsigned value => exact batchDD_default_positive ops.positive decimal initial _ b world table prior hp
      | other value => exact batchDD_default_positive ops.positive decimal initial _ b world table prior hp

local macro "batch_dd_causal" : tactic => `(tactic|
  (apply batchCausal_sound
   simp [BatchCausalChain, DigitDispatchCausal, digitNegativeCall, digitPositiveCall,
     digitBooleans, digitOutputs, digitCalls]))

local macro "batch_dd_prefix" : tactic => `(tactic|
  (simp [BatchDDPrefix, BatchDDOuter, BatchCausalChain, BatchDigitWorlds,
    DigitDispatchCausal, digitNegativeCall, digitPositiveCall,
    digitCalls, digitBooleans, digitOutputs]))

local macro "batch_dd_error" : tactic => `(tactic|
  (try simp only [io_bind, io_pure, List.nil_append, List.cons_append, Prod.fst, Prod.snd]
   refine ⟨⟨rfl, by simp [digitCalls], by simp [digitCalls], ?_⟩, ⟨rfl, rfl⟩,
     Or.inl ⟨rfl, _, rfl, rfl⟩⟩
   batch_dd_causal))

local macro "batch_dd_call " "(" action:term ")"
    value:ident next:ident nextTable:ident : tactic => `(tactic|
  (try simp only [io_bind, io_pure, batchDigitObserveDecimal_run,
      List.nil_append, List.cons_append, Prod.fst, Prod.snd]
   rcases ($action) with _ | (⟨_, _, _⟩ | ⟨$value, $next, $nextTable⟩)
   · exact True.intro
   · batch_dd_error
   dsimp only))

private theorem batchDigitDispatch_accounting : DigitDispatchAndDecimalInvariant := by
  intro W C P S ops decimal x originalBase world table
  refine batchDD_execution _ world table decimal x _ ?_
  cases decimal with
  | true =>
      simp only [ite_true, digitsDecimal]
      apply batchDD_selected_positive ops true (world, table) x
        (.native .i64 (JuliaLean.base.int.lit .i64 10)) world table []
      batch_dd_prefix
  | false =>
      simp only [Bool.false_eq_true, ite_false, digitsZero, observeDigitDispatchOps]
      batch_dd_call (ops.lessBase originalBase (JuliaLean.base.int.lit .i64 (-1)) (world, table)) less w1 t1
      cases less with
      | true =>
          simp only [ite_true, io_bind, io_pure, List.nil_append, List.cons_append, Prod.fst, Prod.snd]
          apply batchDD_selected_negative ops false (world, table) x originalBase w1 t1 _
          batch_dd_prefix
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          batch_dd_call (ops.greaterBase originalBase (JuliaLean.base.int.lit .i64 1) (w1, t1)) greater w2 t2
          cases greater with
          | true =>
              simp only [ite_true, io_bind, io_pure, List.nil_append, List.cons_append, Prod.fst, Prod.snd]
              apply batchDD_selected_positive ops false (world, table) x originalBase w2 t2 _
              batch_dd_prefix
          | false =>
              simp only [Bool.false_eq_true, ite_false, io_throw,
                List.nil_append, List.cons_append, Prod.fst, Prod.snd]
              refine ⟨⟨rfl, by simp [digitCalls], by simp [digitCalls], ?_⟩, ⟨rfl, rfl⟩,
                Or.inr (Or.inr ⟨rfl, rfl, _, rfl, rfl, rfl⟩)⟩
              batch_dd_causal


theorem digitNegativeOpenInvariant_proven : DigitNegativeOpenInvariant := by
  apply batchDigitNegative_accounting

theorem digitPositiveOpenInvariant_proven : DigitPositiveOpenInvariant := by
  apply batchDigitPositive_accounting

theorem digitDispatchAndDecimalInvariant_proven : DigitDispatchAndDecimalInvariant := by
  apply batchDigitDispatch_accounting

end JuliaLean.Proofs.base.intfuncs.Models2Group16
