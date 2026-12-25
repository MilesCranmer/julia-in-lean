import JuliaLean.Proofs.base.rational.NativeReductionProofs

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError)
open JuliaLean.base.abstractarray.Models1Group1 (TypeAssertion assertType)

private theorem rational_native_first_magnitude : DivgcdFirstMagnitudeFailure := by
  intro World X Y UX UY G OtherX OtherY OtherTuple ops x y initial after error h
  simp [divgcd, bind, EStateM.bind, h]

private theorem rational_native_second_division : DivgcdSecondDivisionFailure := by
  intro World X Y UX UY G OtherX OtherY OtherTuple ops x y ux uy g qx
    initial afterX afterY afterG afterDivX afterDivY error hx hy hg hdx hdy
  simp [divgcd, bind, EStateM.bind, hx, hy, hg, hdx, hdy]

private theorem rational_native_later_conversion : TupleReturnLaterConversionFailure := by
  intro World X Y OtherX OtherY originalX originalY ops rawX invalidX rawY
    initial afterX afterY error hx hy
  simp [convertReturnTupleBase, bind, pure, EStateM.bind, EStateM.pure, hx, hy]

private theorem rational_native_delayed_type_error : TupleReturnDelayedTypeError := by
  intro World X Y OtherX OtherY originalX originalY ops rawX invalidX rawY
    convertedY initial afterX afterY hx hy
  simp [convertReturnTupleBase, assertType, bind, pure, throw, MonadExceptOf.throw, throwThe, EStateM.throw,
    EStateM.bind, EStateM.pure, hx, hy]

private theorem rational_native_custom_type_error : TupleReturnCustomTypeError := by
  intro World X Y OtherX OtherY OtherTuple originalX originalY ops qx qy invalid
    initial after hs hc
  simp [convertReturnTuple, assertType, bind, pure, throw, MonadExceptOf.throw, throwThe, EStateM.throw,
    EStateM.bind, EStateM.pure, hs, hc]

/- The following finite certificate is used only to discharge list facts.
Its soundness is proved by structural induction on the prefix. -/
private def rational_native_prefix_count
    (earlier later : DivgcdEvent) (expected seen : Nat) : List DivgcdEvent → Prop
  | [] => True
  | event :: rest =>
      (event = later → seen = expected) ∧
      rational_native_prefix_count earlier later expected
        (seen + (if event == earlier then 1 else 0)) rest

private theorem rational_native_prefix_count_sound
    (earlier later : DivgcdEvent) (expected seen : Nat)
    (before after : List DivgcdEvent) :
    rational_native_prefix_count earlier later expected seen (before ++ later :: after) →
      seen + before.count earlier = expected := by
  induction before generalizing seen with
  | nil =>
      intro h
      simpa using h.1 rfl
  | cons event before ih =>
      intro h
      have ht := ih (seen := seen + (if event == earlier then 1 else 0)) h.2
      cases event <;> cases earlier <;>
        simpa [List.count_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

private theorem rational_native_count_zero_not_mem
    (event : DivgcdEvent) (events : List DivgcdEvent)
    (h : events.count event = 0) : event ∉ events := by
  revert h
  induction events with
  | nil => intro h; simp
  | cons first rest ih =>
      intro h
      cases first <;> cases event <;> simp_all +decide [List.count_cons]

private def rational_native_trace_certificate (calls : List DivgcdEvent) : Prop :=
  calls.head? = some .uabsX ∧
  (∀ event : DivgcdEvent, calls.count event ≤ 1) ∧
  rational_native_prefix_count .uabsX .uabsY 1 0 calls ∧
  rational_native_prefix_count .uabsY .gcd 1 0 calls ∧
  rational_native_prefix_count .gcd .divX 1 0 calls ∧
  rational_native_prefix_count .divX .divY 1 0 calls ∧
  rational_native_prefix_count .divY .convertX 1 0 calls ∧
  rational_native_prefix_count .divY .convertY 1 0 calls ∧
  rational_native_prefix_count .divY .customConversion 1 0 calls ∧
  rational_native_prefix_count .convertY .convertX 0 0 calls ∧
  (.customConversion ∈ calls → .convertX ∉ calls ∧ .convertY ∉ calls)

private theorem rational_native_trace_certificate_sound
    (calls : List DivgcdEvent) (h : rational_native_trace_certificate calls) :
    DivgcdTraceInvariant calls := by
  rcases h with ⟨hhead, honce, hxy, hyg, hgx, hdxdy, hcx, hcy, hcustom, hyx, hexclude⟩
  refine ⟨hhead, honce, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hexclude⟩
  · intro before after heq
    subst calls
    simpa using rational_native_prefix_count_sound _ _ _ _ before after hxy
  · intro before after heq
    subst calls
    simpa using rational_native_prefix_count_sound _ _ _ _ before after hyg
  · intro before after heq
    subst calls
    simpa using rational_native_prefix_count_sound _ _ _ _ before after hgx
  · intro before after heq
    subst calls
    simpa using rational_native_prefix_count_sound _ _ _ _ before after hdxdy
  · intro before after heq
    subst calls
    simpa using rational_native_prefix_count_sound _ _ _ _ before after hcx
  · intro before after heq
    subst calls
    simpa using rational_native_prefix_count_sound _ _ _ _ before after hcy
  · intro before after heq
    subst calls
    simpa using rational_native_prefix_count_sound _ _ _ _ before after hcustom
  · intro before after heq
    subst calls
    apply rational_native_count_zero_not_mem
    simpa using rational_native_prefix_count_sound _ _ _ _ before after hyx

private def rational_native_trace_forms (calls : List DivgcdEvent) : Prop :=
  calls = [.uabsX] ∨
  calls = [.uabsX, .uabsY] ∨
  calls = [.uabsX, .uabsY, .gcd] ∨
  calls = [.uabsX, .uabsY, .gcd, .divX] ∨
  calls = [.uabsX, .uabsY, .gcd, .divX, .divY] ∨
  calls = [.uabsX, .uabsY, .gcd, .divX, .divY, .convertX] ∨
  calls = [.uabsX, .uabsY, .gcd, .divX, .divY, .convertY] ∨
  calls = [.uabsX, .uabsY, .gcd, .divX, .divY, .convertX, .convertY] ∨
  calls = [.uabsX, .uabsY, .gcd, .divX, .divY, .customConversion]

private theorem rational_native_trace_forms_sound
    (calls : List DivgcdEvent) (h : rational_native_trace_forms calls) :
    DivgcdTraceInvariant calls := by
  apply rational_native_trace_certificate_sound
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨rfl, ?_, ?_⟩
  all_goals first
    | (intro event; cases event <;> decide)
    | simp +decide [rational_native_prefix_count]


private def divgcdReturnTrace {World R : Type}
    (outcome : EStateM.Result ArrayError (World × List DivgcdEvent) R) : Prop :=
  match outcome with
    | .ok _ (_, calls) =>
        DivgcdTraceInvariant calls ∧
        calls.count .uabsX = 1 ∧ calls.count .uabsY = 1 ∧
        calls.count .gcd = 1 ∧ calls.count .divX = 1 ∧ calls.count .divY = 1
    | .error _ (_, calls) => DivgcdTraceInvariant calls

private theorem rational_native_return_trace
    {World X Y UX UY G OtherX OtherY OtherTuple : Type}
    (ops : DivgcdOps (EStateM ArrayError World)
      X Y UX UY G OtherX OtherY OtherTuple)
    (qx : TypeAssertion X OtherX) (qy : TypeAssertion Y OtherY) (initial : World) :
    divgcdReturnTrace (convertReturnTuple (observeDivgcdCalls ops).returnOps qx qy
        (initial, [.uabsX, .uabsY, .gcd, .divX, .divY])) := by
  have hbase := rational_native_trace_forms_sound
    [.uabsX, .uabsY, .gcd, .divX, .divY]
    (by simp [rational_native_trace_forms])
  have hx := rational_native_trace_forms_sound
    [.uabsX, .uabsY, .gcd, .divX, .divY, .convertX]
    (by simp [rational_native_trace_forms])
  have hy := rational_native_trace_forms_sound
    [.uabsX, .uabsY, .gcd, .divX, .divY, .convertY]
    (by simp [rational_native_trace_forms])
  have hxy := rational_native_trace_forms_sound
    [.uabsX, .uabsY, .gcd, .divX, .divY, .convertX, .convertY]
    (by simp [rational_native_trace_forms])
  have hcustom := rational_native_trace_forms_sound
    [.uabsX, .uabsY, .gcd, .divX, .divY, .customConversion]
    (by simp [rational_native_trace_forms])
  cases hs : ops.returnOps.selected qx qy with
  | custom =>
      cases hc : ops.returnOps.custom qx qy initial with
      | error error after =>
          simp [divgcdReturnTrace, convertReturnTuple, observeDivgcdCalls, recordDivgcdCall,
            bind, EStateM.bind, hs, hc] <;> first | exact hcustom | exact ⟨hcustom, by decide⟩
      | ok tagged after =>
          cases tagged <;>
            simp [divgcdReturnTrace, convertReturnTuple, observeDivgcdCalls, recordDivgcdCall,
              assertType, bind, pure, throw, MonadExceptOf.throw, throwThe, EStateM.throw,
              EStateM.bind, EStateM.pure, hs, hc] <;> first | exact hcustom | exact ⟨hcustom, by decide⟩
  | base =>
      cases qx with
      | accepted x =>
          cases qy with
          | accepted y =>
              simp [divgcdReturnTrace, convertReturnTuple, convertReturnTupleBase, observeDivgcdCalls,
                bind, pure, EStateM.bind, EStateM.pure, hs] <;> first | exact hbase | exact ⟨hbase, by decide⟩
          | rejected rawY =>
              cases hc : ops.returnOps.elements.convertY rawY initial with
              | error error after =>
                  simp [divgcdReturnTrace, convertReturnTuple, convertReturnTupleBase, observeDivgcdCalls,
                    recordDivgcdCall, bind, pure, EStateM.bind, EStateM.pure,
                    hs, hc] <;> first | exact hy | exact ⟨hy, by decide⟩
              | ok cy after =>
                  cases cy <;>
                    simp [divgcdReturnTrace, convertReturnTuple, convertReturnTupleBase, observeDivgcdCalls,
                      recordDivgcdCall, assertType, bind, pure, throw,
                      MonadExceptOf.throw, throwThe, EStateM.throw, EStateM.bind, EStateM.pure,
                      hs, hc] <;> first | exact hy | exact ⟨hy, by decide⟩
      | rejected rawX =>
          cases qy with
          | accepted y =>
              cases hc : ops.returnOps.elements.convertX rawX initial with
              | error error after =>
                  simp [divgcdReturnTrace, convertReturnTuple, convertReturnTupleBase, observeDivgcdCalls,
                    recordDivgcdCall, bind, pure, EStateM.bind, EStateM.pure,
                    hs, hc] <;> first | exact hx | exact ⟨hx, by decide⟩
              | ok cx after =>
                  cases cx <;>
                    simp [divgcdReturnTrace, convertReturnTuple, convertReturnTupleBase, observeDivgcdCalls,
                      recordDivgcdCall, assertType, bind, pure, throw,
                      MonadExceptOf.throw, throwThe, EStateM.throw, EStateM.bind, EStateM.pure,
                      hs, hc] <;> first | exact hx | exact ⟨hx, by decide⟩
          | rejected rawY =>
              cases hcx : ops.returnOps.elements.convertX rawX initial with
              | error error after =>
                  simp [divgcdReturnTrace, convertReturnTuple, convertReturnTupleBase, observeDivgcdCalls,
                    recordDivgcdCall, bind, pure, EStateM.bind, EStateM.pure,
                    hs, hcx] <;> first | exact hx | exact ⟨hx, by decide⟩
              | ok cx afterX =>
                  cases hcy : ops.returnOps.elements.convertY rawY afterX with
                  | error error afterY =>
                      simp [divgcdReturnTrace, convertReturnTuple, convertReturnTupleBase, observeDivgcdCalls,
                        recordDivgcdCall, bind, pure, EStateM.bind, EStateM.pure,
                        hs, hcx, hcy] <;> first | exact hxy | exact ⟨hxy, by decide⟩
                  | ok cy afterY =>
                      cases cx <;> cases cy <;>
                        simp [divgcdReturnTrace, convertReturnTuple, convertReturnTupleBase, observeDivgcdCalls,
                          recordDivgcdCall, assertType, bind, pure, throw,
                          MonadExceptOf.throw, throwThe, EStateM.throw, EStateM.bind, EStateM.pure,
                          hs, hcx, hcy] <;> first | exact hxy | exact ⟨hxy, by decide⟩

private theorem rational_native_no_premature_return :
    DivgcdNoPrematureReturnConversion := by
  intro World X Y UX UY G OtherX OtherY OtherTuple ops x y initial
  cases hx : ops.uabsX x initial with
  | error error after =>
      simpa [divgcd, observeDivgcdCalls, recordDivgcdCall, bind, EStateM.bind, hx] using
        rational_native_trace_forms_sound [.uabsX] (by simp [rational_native_trace_forms])
  | ok ux afterX =>
      cases hy : ops.uabsY y afterX with
      | error error after =>
          simpa [divgcd, observeDivgcdCalls, recordDivgcdCall, bind, EStateM.bind, hx, hy] using
            rational_native_trace_forms_sound [.uabsX, .uabsY]
              (by simp [rational_native_trace_forms])
      | ok uy afterY =>
          cases hg : ops.gcd ux uy afterY with
          | error error after =>
              simpa [divgcd, observeDivgcdCalls, recordDivgcdCall, bind, EStateM.bind,
                hx, hy, hg] using
                rational_native_trace_forms_sound [.uabsX, .uabsY, .gcd]
                  (by simp [rational_native_trace_forms])
          | ok g afterG =>
              cases hdx : ops.divX x g afterG with
              | error error after =>
                  simpa [divgcd, observeDivgcdCalls, recordDivgcdCall, bind, EStateM.bind,
                    hx, hy, hg, hdx] using
                    rational_native_trace_forms_sound [.uabsX, .uabsY, .gcd, .divX]
                      (by simp [rational_native_trace_forms])
              | ok qx afterDivX =>
                  cases hdy : ops.divY y g afterDivX with
                  | error error after =>
                      simpa [divgcd, observeDivgcdCalls, recordDivgcdCall, bind, EStateM.bind,
                        hx, hy, hg, hdx, hdy] using
                        rational_native_trace_forms_sound [.uabsX, .uabsY, .gcd, .divX, .divY]
                          (by simp [rational_native_trace_forms])
                  | ok qy afterDivY =>
                      have run :
                          divgcd (observeDivgcdCalls ops) x y (initial, []) =
                            convertReturnTuple (observeDivgcdCalls ops).returnOps qx qy
                              (afterDivY, [.uabsX, .uabsY, .gcd, .divX, .divY]) := by
                        simp only [divgcd, observeDivgcdCalls, recordDivgcdCall,
                          bind, EStateM.bind, hx, hy, hg, hdx, hdy,
                          List.nil_append, List.cons_append]
                      rw [run]
                      have trace := rational_native_return_trace ops qx qy afterDivY
                      generalize convertReturnTuple (observeDivgcdCalls ops).returnOps qx qy
                        (afterDivY, [.uabsX, .uabsY, .gcd, .divX, .divY]) = outcome at trace ⊢
                      cases outcome with
                      | ok result state => cases state; exact trace
                      | error error state => cases state; exact trace

theorem divgcdEffects_proven : DivgcdEffects :=
  ⟨rational_native_first_magnitude, rational_native_second_division,
    rational_native_later_conversion, rational_native_delayed_type_error,
    rational_native_custom_type_error, rational_native_no_premature_return⟩

theorem DivgcdNativeReductionReasonable_proven : DivgcdNativeReductionReasonable :=
  DivgcdNativeReductionReasonable_weaken divgcdNativeReduction_proven

def DivgcdEffectsReasonable : Prop := DivgcdEffects

theorem DivgcdEffectsReasonable_weaken : DivgcdEffects → DivgcdEffectsReasonable := id

theorem DivgcdEffectsReasonable_proven : DivgcdEffectsReasonable := divgcdEffects_proven

end JuliaLean.Proofs.base.rational.Models2Group10
