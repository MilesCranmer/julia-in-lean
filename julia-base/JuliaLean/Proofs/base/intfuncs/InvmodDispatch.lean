import JuliaLean.Proofs.base.intfuncs

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean JuliaLean.Reasonable JuliaLean.base.intfuncs
open JuliaLean.base.intfuncs.Models2Group16

private def InvmodCausalChain {A : Type} (condition : List A → A → Prop)
    (prior : List A) : List A → Prop
  | [] => True
  | event :: rest => condition prior event ∧
      InvmodCausalChain condition (prior ++ [event]) rest

private theorem invmodCausal_split {A : Type}
    (condition : List A → A → Prop) (prior before : List A)
    (event : A) (after : List A) :
    InvmodCausalChain condition prior (before ++ event :: after) →
      condition (prior ++ before) event := by
  induction before generalizing prior with
  | nil => intro h; simpa using h.1
  | cons first rest ih =>
      intro h
      simpa [List.append_assoc] using ih (prior ++ [first]) h.2

private theorem invmodCausal_sound {A : Type}
    (condition : List A → A → Prop) (trace : List A)
    (h : InvmodCausalChain condition [] trace) :
    ∀ before event after, trace = before ++ event :: after → condition before event := by
  intro before event after heq
  subst trace
  simpa using invmodCausal_split condition [] before event after h

private theorem invmodObserve_run {W V Ty P State Other R : Type}
    (call : InvmodCall) (args : List (InvmodAtom V Ty P State Other))
    (encode : R → InvmodAtom V Ty P State Other) (action : JuliaLean.base.io.M W R)
    (w : W) (trace : List (InvmodEvent W V Ty P State Other)) :
    invmodObserve call args encode action (w, trace) = match action w with
      | none => none
      | some (.ok (value, next)) =>
          some (.ok (value, (next, trace ++ [⟨call, args, w, .ok (encode value), next⟩])))
      | some (.error (error, next)) =>
          some (.error (error, (next, trace ++ [⟨call, args, w, .error error, next⟩]))) := rfl

private theorem batchInvmodAssert {W Other : Type} (value : Bool ⊕ Other) (world : W) :
    invmodAssertBool value world = match value with
      | .inl flag => some (.ok (flag, world))
      | .inr _ => some (.error (.foreignError "TypeError" "", world)) := by
  cases value <;> rfl

private theorem batchInvmodNotBool {W Other : Type}
    (callee : Other → JuliaLean.base.io.M W (Bool ⊕ Other)) (flag : Bool) :
    invmodLogicalNot callee (.inl flag) = pure (.inl (!flag)) := by
  cases flag <;> rfl

private theorem invmodCallEq (a b : InvmodCall) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

attribute [local simp] invmodCallEq List.filter_cons List.filterMap_cons

local macro "batch_invmod_finish" : tactic => `(tactic|
  (try simp only [io_bind, io_pure, io_throw, List.nil_append, List.cons_append,
      Prod.fst, Prod.snd]
   first
   | exact True.intro
   | refine ⟨?_, ?_, ?_, ?_⟩
     · apply invmodCausal_sound
       simp [InvmodCausalChain, InvmodEventCausal, BezoutEventCausal,
         invmodCoefficientValues, invmodNoMaximum, invmodWorkType,
         invmodFastAdjusted, invmodWideAdjusted, invmodArguments,
         invmodValues, invmodTypes, invmodBooleans, invmodCarriers,
         invmodIterations, invmodOutputs, invmodCalls, invmodPredicateAtom, Except.toOption]
     · simp [InvmodCallAccounting, invmodNoMaximum, invmodOutputs,
         invmodBooleans, invmodCalls, invmodPredicateAtom, Except.toOption]
     · exact ⟨rfl, rfl⟩
     · simp [InvmodTerminal, invmodEventError, invmodPredicateAtom]))

local macro "batch_invmod_call " "(" action:term ")" value:ident current:ident : tactic => `(tactic|
  (try simp only [io_bind, io_pure, io_throw, invmodObserve_run,
      List.nil_append, List.cons_append, Prod.fst, Prod.snd,
      Bool.false_eq_true, ite_false, ite_true]
   rcases ($action) with _ | (⟨_, _⟩ | ⟨$value, $current⟩)
   · exact True.intro
   · batch_invmod_finish
   try dsimp only []))

local macro "batch_invmod_coefficient " ops:ident n:ident m:ident value:ident current:ident : tactic => `(tactic|
  (unfold bezoutCoefSelected
   cases selected : ($ops).bezout.select $n $m
   case' generic =>
       simp only [observeBezoutDispatch, selected, bezoutCoefGeneric, observeBezoutCoefOps]
       batch_invmod_call (($ops).bezout.generic.gcdx $n $m $current) carrier $current
       batch_invmod_call (($ops).bezout.generic.indexedFirst carrier
         (JuliaLean.base.int.lit .i64 1) $current) first $current
       rcases first with ⟨gcd, stateOne⟩
       batch_invmod_call (($ops).bezout.generic.indexedSecond carrier
         (JuliaLean.base.int.lit .i64 2) stateOne $current) second $current
       rcases second with ⟨$value, stateTwo⟩
       batch_invmod_call (($ops).bezout.generic.indexedThird carrier
         (JuliaLean.base.int.lit .i64 3) stateTwo $current) ignored $current
       batch_invmod_call (($ops).bezout.generic.notEqual gcd
         (JuliaLean.base.int.lit .i64 1) $current) rejected $current
       cases rejected
       case true =>
           simp only [ite_true]
           batch_invmod_finish
       case' false =>
           simp only [Bool.false_eq_true, ite_false, io_bind, io_pure]
   case' custom callee =>
       simp only [observeBezoutDispatch, selected]
       batch_invmod_call (callee $n $m $current) $value $current))

local macro "batch_invmod_signed " ops:ident n:ident m:ident current:ident : tactic => `(tactic|
  (batch_invmod_coefficient $ops $n $m coefficient $current
   all_goals
     batch_invmod_call (($ops).mod coefficient $m $current) result $current
     batch_invmod_finish))

local macro "batch_invmod_fast " ops:ident n:ident m:ident resultType:ident signedType:ident
    current:ident : tactic => `(tactic|
  (batch_invmod_call (($ops).remType $n $signedType $current) convertedN $current
   batch_invmod_call (($ops).remType $m $signedType $current) convertedM $current
   batch_invmod_coefficient $ops convertedN convertedM coefficient $current
   all_goals
     batch_invmod_call (($ops).isnegative coefficient $current) negative $current
     cases negative with
     | false =>
         simp only [Bool.false_eq_true, ite_false, io_bind, io_pure]
         batch_invmod_call (($ops).remType coefficient $resultType $current) converted $current
         batch_invmod_call (($ops).mod converted $m $current) result $current
         batch_invmod_finish
     | true =>
         simp only [ite_true]
         batch_invmod_call (($ops).abs $m $current) magnitude $current
         batch_invmod_call (($ops).add coefficient magnitude $current) adjusted $current
         batch_invmod_call (($ops).remType adjusted $resultType $current) converted $current
         batch_invmod_call (($ops).mod converted $m $current) result $current
         batch_invmod_finish))

local macro "batch_invmod_wide " ops:ident n:ident m:ident resultType:ident signedType:ident
    current:ident : tactic => `(tactic|
  (batch_invmod_call (($ops).widen $signedType $current) wide $current
   batch_invmod_call (($ops).remType $n wide $current) convertedN $current
   batch_invmod_call (($ops).remType $m wide $current) convertedM $current
   batch_invmod_coefficient $ops convertedN convertedM coefficient $current
   all_goals
     batch_invmod_call (($ops).remType $m wide $current) modulus $current
     batch_invmod_call (($ops).mod coefficient modulus $current) residue $current
     batch_invmod_call (($ops).isnegative $m $current) negative $current
     cases negative with
     | false =>
         simp only [Bool.false_eq_true, ite_false, io_bind, io_pure]
         batch_invmod_call (($ops).remType residue $resultType $current) converted $current
         batch_invmod_call (($ops).mod converted $m $current) result $current
         batch_invmod_finish
     | true =>
         simp only [ite_true]
         batch_invmod_call (($ops).sub residue $m $current) adjusted $current
         batch_invmod_call (($ops).remType adjusted $resultType $current) converted $current
         batch_invmod_call (($ops).mod converted $m $current) result $current
         batch_invmod_finish))

local macro "batch_invmod_bounded " ops:ident n:ident m:ident resultType:ident signedType:ident
    current:ident : tactic => `(tactic|
  (batch_invmod_call (($ops).typemax $signedType $current) nMaximum $current
   batch_invmod_call (($ops).lessEqual $n nMaximum $current) nFits $current
   cases nFits with
   | false =>
       simp only [Bool.false_eq_true, ite_false, io_bind, io_pure]
       batch_invmod_wide $ops $n $m $resultType $signedType $current
   | true =>
       simp only [ite_true]
       batch_invmod_call (($ops).typemax $signedType $current) mMaximum $current
       batch_invmod_call (($ops).lessEqual $m mMaximum $current) mFits $current
       cases mFits with
       | false =>
           simp only [Bool.false_eq_true, ite_false, io_bind, io_pure]
           batch_invmod_wide $ops $n $m $resultType $signedType $current
       | true =>
           simp only [ite_true, io_bind, io_pure]
           batch_invmod_fast $ops $n $m $resultType $signedType $current))

private abbrev InvmodAccounted {W V Ty P State Other : Type} (n m : V) (initial : W)
    (result : Option (Except (JuliaLean.base.io.Error × (W × List (InvmodEvent W V Ty P State Other)))
      (V × (W × List (InvmodEvent W V Ty P State Other))))) : Prop :=
  match result with
  | none => True
  | some (.ok (value, (final, trace))) =>
    (∀ before event after, trace = before ++ event :: after → InvmodEventCausal n m before event) ∧
      InvmodCallAccounting trace ∧ InvmodWorldAccounting initial final trace ∧
      InvmodTerminal m trace (.ok value)
  | some (.error (error, (final, trace))) =>
    (∀ before event after, trace = before ++ event :: after → InvmodEventCausal n m before event) ∧
      InvmodCallAccounting trace ∧ InvmodWorldAccounting initial final trace ∧
      InvmodTerminal m trace (.error error)

private def unsignedPrefix {W V Ty P State Other : Type} (n m : V) (resultType signedType : Ty)
    (w0 w1 w2 w3 w4 w5 : W) (bounded : Bool) (customNot : Option (Other × W)) :
    List (InvmodEvent W V Ty P State Other) :=
  [⟨.iszero, [.value m], w0, .ok (.boolean false), w1⟩,
    ⟨.promoteTypeof, [.value n, .value m], w1, .ok (.typeValue resultType), w2⟩,
    ⟨.subtype, [.typeValue resultType, .signedToken], w2, .ok (.boolean false), w3⟩,
    ⟨.signedType, [.typeValue resultType], w3, .ok (.typeValue signedType), w4⟩] ++
  match customNot with
  | none => [⟨.hasTypeMax, [.typeValue signedType], w4, .ok (.boolean bounded), w5⟩]
  | some (other, w6) =>
    [⟨.hasTypeMax, [.typeValue signedType], w4, .ok (.nonBool other), w5⟩,
      ⟨.customNot, [.nonBool other], w5, .ok (.boolean (!bounded)), w6⟩]

private abbrev unsignedFast {W V Ty P State Other : Type}
    (ops : InvmodOps W V Ty P State Other) (n m : V) (resultType signedType : Ty) :
    JuliaLean.base.io.M (W × List (InvmodEvent W V Ty P State Other)) V := do
  let o := observeInvmodOps ops
  let convertedN ← o.remType n signedType
  let convertedM ← o.remType m signedType
  let x ← bezoutCoefSelected o.bezout convertedN convertedM
  let finish (x : V) := do
    let convertedX ← o.remType x resultType
    o.mod convertedX m
  if ← o.isnegative x then
    let magnitude ← o.abs m
    finish (← o.add x magnitude)
  else finish x

private abbrev unsignedBounded {W V Ty P State Other : Type}
    (ops : InvmodOps W V Ty P State Other) (n m : V) (resultType signedType : Ty) :
    JuliaLean.base.io.M (W × List (InvmodEvent W V Ty P State Other)) V := do
  let o := observeInvmodOps ops
  let wide := do
    let wideType ← o.widen signedType
    let convertedN ← o.remType n wideType
    let convertedM ← o.remType m wideType
    let x ← bezoutCoefSelected o.bezout convertedN convertedM
    let convertedMForMod ← o.remType m wideType
    let t ← o.mod x convertedMForMod
    let finish (x : V) := do
      let convertedT ← o.remType x resultType
      o.mod convertedT m
    if ← o.isnegative m then
      finish (← o.sub t m)
    else finish t
  let nMaximum ← o.typemax signedType
  if ← o.lessEqual n nMaximum then
    let mMaximum ← o.typemax signedType
    if ← o.lessEqual m mMaximum then unsignedFast ops n m resultType signedType
    else wide
  else wide

set_option maxHeartbeats 2000000 in
private theorem invmodFastAccounted {W V Ty P State Other : Type}
    (ops : InvmodOps W V Ty P State Other) (n m : V) (resultType signedType : Ty)
    (w0 w1 w2 w3 w4 w5 : W) (customNot : Option (Other × W)) :
    InvmodAccounted n m w0 (unsignedFast ops n m resultType signedType
      ((customNot.map Prod.snd).getD w5,
        unsignedPrefix n m resultType signedType w0 w1 w2 w3 w4 w5 false customNot)) := by
  cases customNot with
  | none =>
    simp only [InvmodAccounted, unsignedFast, observeInvmodOps, unsignedPrefix, Option.map_none,
      Option.getD_none, List.cons_append, List.nil_append]
    batch_invmod_fast ops n m resultType signedType w5
  | some payload =>
    obtain ⟨other, w6⟩ := payload
    simp only [InvmodAccounted, unsignedFast, observeInvmodOps, unsignedPrefix, Option.map_some,
      Option.getD_some, Prod.snd, List.cons_append, List.nil_append, Bool.not_false]
    batch_invmod_fast ops n m resultType signedType w6

set_option maxHeartbeats 4000000 in
private theorem invmodBoundedAccounted {W V Ty P State Other : Type}
    (ops : InvmodOps W V Ty P State Other) (n m : V) (resultType signedType : Ty)
    (w0 w1 w2 w3 w4 w5 : W) (customNot : Option (Other × W)) :
    InvmodAccounted n m w0 (unsignedBounded ops n m resultType signedType
      ((customNot.map Prod.snd).getD w5,
        unsignedPrefix n m resultType signedType w0 w1 w2 w3 w4 w5 true customNot)) := by
  cases customNot with
  | none =>
    simp only [InvmodAccounted, unsignedBounded, unsignedFast, observeInvmodOps, unsignedPrefix,
      Option.map_none, Option.getD_none, List.cons_append, List.nil_append]
    batch_invmod_bounded ops n m resultType signedType w5
  | some payload =>
    obtain ⟨other, w6⟩ := payload
    simp only [InvmodAccounted, unsignedBounded, unsignedFast, observeInvmodOps, unsignedPrefix,
      Option.map_some, Option.getD_some, Prod.snd, List.cons_append, List.nil_append, Bool.not_true]
    batch_invmod_bounded ops n m resultType signedType w6

private theorem invmodPureBind {W A B : Type} (a : A) (k : A → JuliaLean.base.io.M W B) :
    (pure a >>= k) = k a := by
  funext w
  simp only [io_bind, io_pure]

private theorem invmodAccounted_eq {W V Ty P State Other : Type} (n m : V) (initial : W)
    (result : Option (Except (JuliaLean.base.io.Error × (W × List (InvmodEvent W V Ty P State Other)))
      (V × (W × List (InvmodEvent W V Ty P State Other))))) :
    InvmodOpenDispatchProvenance.match_1 W V Ty P State Other (fun _ => Prop) result
      (fun _ => True)
      (fun value final trace =>
        (∀ before event after, trace = before ++ event :: after → InvmodEventCausal n m before event) ∧
        InvmodCallAccounting trace ∧ InvmodWorldAccounting initial final trace ∧
        InvmodTerminal m trace (.ok value))
      (fun error final trace =>
        (∀ before event after, trace = before ++ event :: after → InvmodEventCausal n m before event) ∧
        InvmodCallAccounting trace ∧ InvmodWorldAccounting initial final trace ∧
        InvmodTerminal m trace (.error error)) =
    InvmodAccounted n m initial result := by
  rcases result with _ | (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> rfl

local macro "normalize_invmod_branch" proof:term : tactic => `(tactic|
  simpa only [InvmodAccounted, unsignedFast, unsignedBounded, unsignedPrefix,
    observeInvmodOps, invmodPredicateAtom, Option.map_none, Option.map_some,
    Option.getD_none, Option.getD_some, Prod.snd, List.cons_append, List.nil_append,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, invmodPureBind, io_bind]
    using $proof)

set_option maxHeartbeats 2000000 in
private theorem batchInvmod_accounting : InvmodOpenDispatchProvenance := by
  intro W V Ty P State Other ops n m world
  rw [invmodAccounted_eq n m world]
  unfold InvmodAccounted
  unfold invmodInteger observeInvmodOps
  batch_invmod_call (ops.iszero m world) zero w1
  cases zero with
  | true =>
      simp only [ite_true]
      batch_invmod_finish
  | false =>
      simp only [Bool.false_eq_true, ite_false]
      batch_invmod_call (ops.promoteTypeof n m w1) resultType w2
      batch_invmod_call (ops.subtype resultType .signed w2) signed w3
      cases signed with
      | true =>
          simp only [ite_true]
          as_aux_lemma =>
            batch_invmod_signed ops n m w3
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          batch_invmod_call (ops.signedType resultType w3) signedType w4
          batch_invmod_call (ops.hasTypeMax signedType w4) maximum w5
          cases maximum with
          | inl flag =>
              rw [batchInvmodNotBool]
              cases flag with
              | false =>
                  simp only [Bool.not_false, io_bind, io_pure, batchInvmodAssert, ite_true]
                  normalize_invmod_branch (invmodFastAccounted ops n m resultType signedType world w1 w2 w3 w4 w5 none)
              | true =>
                  simp only [Bool.not_true, io_bind, io_pure, batchInvmodAssert,
                    Bool.false_eq_true, ite_false]
                  normalize_invmod_branch (invmodBoundedAccounted ops n m resultType signedType world w1 w2 w3 w4 w5 none)
          | inr other =>
              simp only [invmodLogicalNot]
              batch_invmod_call (ops.notOther other w5) negativeMaximum w6
              cases negativeMaximum with
              | inr other =>
                  simp only [io_bind, batchInvmodAssert]
                  batch_invmod_finish
              | inl noMaximum =>
                  cases noMaximum with
                  | true =>
                      simp only [io_bind, batchInvmodAssert, ite_true, io_pure]
                      normalize_invmod_branch (invmodFastAccounted ops n m resultType signedType world w1 w2 w3 w4 w5
                        (some (other, w6)))
                  | false =>
                      simp only [io_bind, batchInvmodAssert, Bool.false_eq_true, ite_false]
                      normalize_invmod_branch (invmodBoundedAccounted ops n m resultType signedType world w1 w2 w3 w4 w5
                        (some (other, w6)))

theorem invmodOpenDispatchProvenance_proven : InvmodOpenDispatchProvenance := by
  apply batchInvmod_accounting

end JuliaLean.Proofs.base.intfuncs.Models2Group16
