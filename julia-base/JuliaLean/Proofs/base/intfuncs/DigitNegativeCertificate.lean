import JuliaLean.Proofs.base.intfuncs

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
attribute [local simp] List.filter_cons

private def BatchCausalChain {A : Type} (condition : List A → A → Prop)
    (prior : List A) : List A → Prop
  | [] => True
  | event :: rest => condition prior event ∧
      BatchCausalChain condition (prior ++ [event]) rest

private theorem batchCausal_append_one {A : Type}
    (condition : List A → A → Prop) (prior trace : List A) (event : A) :
    BatchCausalChain condition prior trace →
    condition (prior ++ trace) event →
    BatchCausalChain condition prior (trace ++ [event]) := by
  induction trace generalizing prior with
  | nil => intro h he; simpa [BatchCausalChain] using he
  | cons first rest ih =>
      intro h he
      refine ⟨h.1, ih (prior ++ [first]) h.2 ?_⟩
      simpa [List.append_assoc] using he

private theorem batchCausal_split {A : Type}
    (condition : List A → A → Prop) (prior before : List A)
    (event : A) (after : List A) :
    BatchCausalChain condition prior (before ++ event :: after) →
      condition (prior ++ before) event := by
  induction before generalizing prior with
  | nil => intro h; simpa using h.1
  | cons first rest ih =>
      intro h
      simpa [List.append_assoc] using ih (prior ++ [first]) h.2

private theorem batchCausal_sound {A : Type}
    (condition : List A → A → Prop) (trace : List A)
    (h : BatchCausalChain condition [] trace) :
    ∀ before event after, trace = before ++ event :: after → condition before event := by
  intro before event after heq
  subst trace
  simpa using batchCausal_split condition [] before event after h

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


theorem DigitNegativeOpenInvariant_proven : DigitNegativeOpenInvariant := by
  intro W C ops x b world table
  exact batchDigitNegative_polymorphic W C Unit Unit ops x b world table

end JuliaLean.Proofs.base.intfuncs.Models2Group16
