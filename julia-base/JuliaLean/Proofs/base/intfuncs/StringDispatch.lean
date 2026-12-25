import JuliaLean.Proofs.base.intfuncs

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean
open JuliaLean.base.intfuncs.Models2Group16

private theorem topic37Bind {W A B : Type}
    (action : JuliaLean.base.io.M W A) (next : A → JuliaLean.base.io.M W B)
    (world : W) :
    (action >>= next) world =
      match action world with
      | none => none
      | some (.error failure) => some (.error failure)
      | some (.ok (value, after)) => next value after := by
  change (action world).bind (fun result => match result with
    | .error failure => some (.error failure)
    | .ok (value, after) => next value after) = _
  cases action world with
  | none => rfl
  | some result => cases result <;> rfl

private theorem topic37Pure {W A : Type} (value : A) (world : W) :
    (pure value : JuliaLean.base.io.M W A) world =
      some (.ok (value, world)) := rfl

private theorem topic37Throw {W A : Type}
    (error : JuliaLean.base.io.Error) (world : W) :
    (throw error : JuliaLean.base.io.M W A) world =
      some (.error (error, world)) := rfl

private theorem topic37WrapperObserve {W Atom R : Type} (call : WrapperCall)
    (arguments : List Atom) (encode : R → Atom)
    (action : JuliaLean.base.io.M W R)
    (world : W) (trace : List (WrapperEvent W Atom)) :
    wrapperObserve call arguments encode action (world, trace) =
      match action world with
      | none => none
      | some (.ok (value, after)) =>
          some (.ok (value,
            (after, trace ++ [⟨call, arguments, world, .ok (encode value), after⟩])))
      | some (.error (error, after)) =>
          some (.error (error,
            (after, trace ++ [⟨call, arguments, world, .error error, after⟩]))) := rfl

private def topic37CausalChain {A : Type} (condition : List A → A → Prop)
    (prior : List A) : List A → Prop
  | [] => True
  | event :: rest =>
      condition prior event ∧ topic37CausalChain condition (prior ++ [event]) rest

private theorem topic37CausalChain_split {A : Type}
    (condition : List A → A → Prop) (prior before : List A)
    (event : A) (after : List A) :
    topic37CausalChain condition prior (before ++ event :: after) →
      condition (prior ++ before) event := by
  induction before generalizing prior with
  | nil =>
      intro h
      simpa only [List.append_nil] using h.1
  | cons first rest ih =>
      intro h
      have tail := ih (prior ++ [first]) h.2
      simpa only [List.append_assoc, List.singleton_append] using tail

private theorem topic37CausalChain_sound {A : Type}
    (condition : List A → A → Prop) (trace : List A)
    (h : topic37CausalChain condition [] trace) :
    ∀ before event after, trace = before ++ event :: after →
      condition before event := by
  intro before event after equal
  subst trace
  simpa only [List.nil_append] using
    topic37CausalChain_split condition [] before event after h

private theorem topic37I64Two : (JuliaLean.base.int.lit .i64 2).val = 2 :=
  opusBinGcd.lit_i64_nat 2 (by decide)

private theorem topic37I64Eight : (JuliaLean.base.int.lit .i64 8).val = 8 :=
  opusBinGcd.lit_i64_nat 8 (by decide)

private theorem topic37I64Ten : (JuliaLean.base.int.lit .i64 10).val = 10 :=
  opusBinGcd.lit_i64_nat 10 (by decide)

private theorem topic37I64Sixteen : (JuliaLean.base.int.lit .i64 16).val = 16 :=
  opusBinGcd.lit_i64_nat 16 (by decide)

private theorem topic37WrapperCall_eq (a b : WrapperCall) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

private theorem topic37LiteralWitness (kind : IntegerFormat) (literal : JInt64) (value : Int)
    (fits : literal.val = value)
    (matching : value = match kind with
      | .binary => 2 | .octal => 8 | .decimal => 10 | .hexadecimal => 16) :
    ∃ actual n, (∃ h, literal = (⟨n, h⟩ : JInt64)) ∧
      (n = match actual with
        | .binary => 2 | .octal => 8 | .decimal => 10 | .hexadecimal => 16) ∧ kind = actual := by
  exact ⟨kind, literal.val, ⟨literal.property, by cases literal; rfl⟩, fits.trans matching, rfl⟩

local macro "topic37_string_finish" : tactic => `(tactic|
  (try simp only [topic37Bind, topic37Pure, topic37Throw, List.nil_append, List.cons_append,
      stringPadObservation, Prod.fst, Prod.snd]
   first
   | exact True.intro
   | refine ⟨?_, ?_, ?_⟩
     · refine ⟨by exact of_decide_eq_true rfl, by exact of_decide_eq_true rfl, rfl,
         by exact of_decide_eq_true rfl, ?_, by exact of_decide_eq_true rfl, ?_⟩
       · intro call different
         cases call <;> first | contradiction | exact of_decide_eq_true rfl
       · apply topic37CausalChain_sound
         simp [topic37CausalChain, StringIntegerCausal, StringMagnitudeOrigin,
           StringFormatterLiteral, stringObservedValues, stringObservedBooleans,
           stringObservedIterations, wrapperOutputs, wrapperCalls, stringPadObservation,
           List.filter, List.filterMap, List.nil_append, List.cons_append,
           Except.toOption, topic37WrapperCall_eq,
           topic37I64Two, topic37I64Eight, topic37I64Ten, topic37I64Sixteen]
         all_goals first
           | exact topic37LiteralWitness .binary _ 2 topic37I64Two rfl
           | exact topic37LiteralWitness .octal _ 8 topic37I64Eight rfl
           | exact topic37LiteralWitness .decimal _ 10 topic37I64Ten rfl
           | exact topic37LiteralWitness .hexadecimal _ 16 topic37I64Sixteen rfl
     · exact ⟨rfl, rfl⟩
     · dsimp only [StringIntegerTerminal]
       first
       | exact Or.inl ⟨rfl, _, rfl, rfl⟩
       | exact Or.inr ⟨rfl, rfl, _, _, rfl, rfl, rfl⟩
       | refine ⟨rfl, _, rfl, ?_, rfl, ?_, ?_⟩
         · first | exact Or.inl rfl | exact Or.inr rfl
         · intro h
           first | rfl | cases h
         · intro h
           first | rfl | cases h))

local macro "topic37_string_call " "(" action:term ")"
    value:ident next:ident : tactic => `(tactic|
  (try simp only [topic37Bind, topic37Pure, topic37WrapperObserve,
      List.nil_append, List.cons_append, Prod.fst, Prod.snd,
      stringPadObservation, Bool.false_eq_true, ite_false, ite_true]
   rcases ($action) with _ | (⟨_, _⟩ | ⟨$value, $next⟩)
   · exact True.intro
   · topic37_string_finish))

private def topic37StringTail {W V S : Type} (ops : StringIntegerOps W V S)
    (n base : V) (pad : JInt64) : JuliaLean.base.io.M W V := do
  let magnitude ← if ← ops.positiveCondition base (JuliaLean.base.int.lit .i64 0) then do
    let absolute ← ops.abs n
    ops.unsigned absolute
  else ops.convertSigned n
  let positive ← ops.positiveRaw base (JuliaLean.base.int.lit .i64 0)
  let negative ← ops.negativeRaw n (JuliaLean.base.int.lit .i64 0)
  let sign ← ops.bitAnd positive negative
  ops.general base magnitude pad sign

private theorem topic37StringTail_correct {W V S : Type} (ops : StringIntegerOps W V S)
    (n base pad lower upper : V) (nativePad : JInt64) (world w1 w2 w3 w4 w5 w6 w7 : W) :
    let trace : List (WrapperEvent W (StringIntegerAtom V S)) :=
      [⟨.maxPad, [.value pad, .native (JuliaLean.base.int.typemin .i64)], world, .ok (.value lower), w1⟩,
       ⟨.minPad, [.value lower, .native (JuliaLean.base.int.typemax .i64)], w1, .ok (.value upper), w2⟩,
       ⟨.remInt, [.value upper], w2, .ok (.native nativePad), w3⟩,
       ⟨.equalBase, [.value base, .native (JuliaLean.base.int.lit .i64 2)], w3, .ok (.boolean false), w4⟩,
       ⟨.equalBase, [.value base, .native (JuliaLean.base.int.lit .i64 8)], w4, .ok (.boolean false), w5⟩,
       ⟨.equalBase, [.value base, .native (JuliaLean.base.int.lit .i64 10)], w5, .ok (.boolean false), w6⟩,
       ⟨.equalBase, [.value base, .native (JuliaLean.base.int.lit .i64 16)], w6, .ok (.boolean false), w7⟩]
    WrapperExecution
      (fun _ => topic37StringTail (observeStringIntegerOps ops) n base nativePad (w7, trace)) world
      (fun trace => 1 ≤ trace.length ∧ trace.length ≤ 14 ∧
        (wrapperCalls .maxPad trace).length = 1 ∧ (wrapperCalls .equalBase trace).length ≤ 4 ∧
        (∀ call, call ≠ .equalBase → (wrapperCalls call trace).length ≤ 1) ∧
        (wrapperCalls .format trace).length + (wrapperCalls .general trace).length ≤ 1 ∧
        (∀ before event after, trace = before ++ event :: after → StringIntegerCausal n base pad before event))
      StringIntegerTerminal := by
  unfold WrapperExecution topic37StringTail observeStringIntegerOps
  dsimp only
  topic37_string_call (ops.positiveCondition base (JuliaLean.base.int.lit .i64 0) w7) positiveBase w8
  cases positiveBase with
  | true =>
      topic37_string_call (ops.abs n w8) absolute w9
      topic37_string_call (ops.unsigned absolute w9) magnitude w10
      topic37_string_call (ops.positiveRaw base (JuliaLean.base.int.lit .i64 0) w10) positive w11
      topic37_string_call (ops.negativeRaw n (JuliaLean.base.int.lit .i64 0) w11) negative w12
      topic37_string_call (ops.bitAnd positive negative w12) sign w13
      topic37_string_call (ops.general base magnitude nativePad sign w13) result final
      topic37_string_finish
  | false =>
      topic37_string_call (ops.convertSigned n w8) magnitude w9
      topic37_string_call (ops.positiveRaw base (JuliaLean.base.int.lit .i64 0) w9) positive w10
      topic37_string_call (ops.negativeRaw n (JuliaLean.base.int.lit .i64 0) w10) negative w11
      topic37_string_call (ops.bitAnd positive negative w11) sign w12
      topic37_string_call (ops.general base magnitude nativePad sign w12) result final
      topic37_string_finish

private theorem topic37StringDispatch : StringIntegerDispatchProvenance := by
  intro W V S ops n base pad world
  unfold WrapperExecution stringInteger observeStringIntegerOps
  topic37_string_call (ops.maxPad pad (JuliaLean.base.int.typemin .i64) world) lower w1
  topic37_string_call (ops.minPad lower (JuliaLean.base.int.typemax .i64) w1) upper w2
  topic37_string_call (ops.remInt upper w2) checked w3
  cases checked with
  | inr value => topic37_string_finish
  | inl nativePad =>
      topic37_string_call (ops.equalBase base (JuliaLean.base.int.lit .i64 2) w3) binary w4
      cases binary with
      | true =>
          topic37_string_call (ops.splitSign n w4) pair w5
          topic37_string_call (ops.indexedFirst pair (JuliaLean.base.int.lit .i64 1) w5) first w6
          rcases first with ⟨positive, state⟩
          topic37_string_call (ops.indexedLast pair (JuliaLean.base.int.lit .i64 2) state w6) negative w7
          topic37_string_call (ops.format .binary positive nativePad negative w7) result final
          topic37_string_finish
      | false =>
          topic37_string_call (ops.equalBase base (JuliaLean.base.int.lit .i64 8) w4) octal w5
          cases octal with
          | true =>
              topic37_string_call (ops.splitSign n w5) pair w6
              topic37_string_call (ops.indexedFirst pair (JuliaLean.base.int.lit .i64 1) w6) first w7
              rcases first with ⟨positive, state⟩
              topic37_string_call (ops.indexedLast pair (JuliaLean.base.int.lit .i64 2) state w7) negative w8
              topic37_string_call (ops.format .octal positive nativePad negative w8) result final
              topic37_string_finish
          | false =>
              topic37_string_call (ops.equalBase base (JuliaLean.base.int.lit .i64 10) w5) decimal w6
              cases decimal with
              | true =>
                  topic37_string_call (ops.splitSign n w6) pair w7
                  topic37_string_call (ops.indexedFirst pair (JuliaLean.base.int.lit .i64 1) w7) first w8
                  rcases first with ⟨positive, state⟩
                  topic37_string_call (ops.indexedLast pair (JuliaLean.base.int.lit .i64 2) state w8) negative w9
                  topic37_string_call (ops.format .decimal positive nativePad negative w9) result final
                  topic37_string_finish
              | false =>
                  topic37_string_call (ops.equalBase base (JuliaLean.base.int.lit .i64 16) w6) hexadecimal w7
                  cases hexadecimal with
                  | true =>
                      topic37_string_call (ops.splitSign n w7) pair w8
                      topic37_string_call (ops.indexedFirst pair (JuliaLean.base.int.lit .i64 1) w8) first w9
                      rcases first with ⟨positive, state⟩
                      topic37_string_call (ops.indexedLast pair (JuliaLean.base.int.lit .i64 2) state w9) negative w10
                      topic37_string_call (ops.format .hexadecimal positive nativePad negative w10) result final
                      topic37_string_finish
                  | false =>
                      exact topic37StringTail_correct ops n base pad lower upper nativePad
                        world w1 w2 w3 w4 w5 w6 w7

theorem StringIntegerDispatchProvenance_proven : StringIntegerDispatchProvenance :=
  topic37StringDispatch

end JuliaLean.Proofs.base.intfuncs.Models2Group16
