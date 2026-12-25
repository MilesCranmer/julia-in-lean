import JuliaLean.Proofs.base.intfuncs

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean JuliaLean.Reasonable JuliaLean.base.intfuncs
open JuliaLean.base.intfuncs.Models2Group16

private inductive BatchNaryChain {V : Type} (fn : NumberTheoryFunction) :
    List V → Except JuliaLean.base.io.Error V →
      List (NaryEvent V) → Except JuliaLean.base.io.Error V → Prop where
  | done (value : V) : BatchNaryChain fn [] (.ok value) [] (.ok value)
  | failed (remaining : List V) (error : JuliaLean.base.io.Error) :
      BatchNaryChain fn remaining (.error error) [] (.error error)
  | step (left value : V) (remaining : List V)
      (outcome final : Except JuliaLean.base.io.Error V)
      (events : List (NaryEvent V))
      (next : BatchNaryChain fn remaining outcome events final) :
      BatchNaryChain fn (left :: remaining) (.ok value)
        (.binary fn left value outcome :: events) final

private theorem batchNaryChain_one {V : Type} (fn : NumberTheoryFunction)
    (left value : V) (outcome : Except JuliaLean.base.io.Error V) :
    BatchNaryChain fn [left] (.ok value) [.binary fn left value outcome] outcome := by
  cases outcome with
  | ok result => exact .step left value [] (.ok result) (.ok result) [] (.done result)
  | error error => exact .step left value [] (.error error) (.error error) [] (.failed [] error)

private theorem batchNaryChain_extend {V : Type} (fn : NumberTheoryFunction)
    {remaining : List V} {initial final : Except JuliaLean.base.io.Error V}
    {events : List (NaryEvent V)}
    (h : BatchNaryChain fn remaining initial events final)
    (left : V) (outcome : Except JuliaLean.base.io.Error V) :
    match final with
    | .ok value => BatchNaryChain fn (remaining ++ [left]) initial
        (events ++ [.binary fn left value outcome]) outcome
    | .error error => BatchNaryChain fn (remaining ++ [left]) initial events (.error error) := by
  induction h with
  | done value => exact batchNaryChain_one fn left value outcome
  | failed todo error => exact .failed (todo ++ [left]) error
  | step a current todo intermediate final tail next ih =>
      cases final with
      | ok value =>
          exact .step a current (todo ++ [left]) intermediate outcome
            (tail ++ [.binary fn left value outcome]) ih
      | error error =>
          exact .step a current (todo ++ [left]) intermediate (.error error) tail ih

private theorem batchNaryChain_extend_ok {V : Type} (fn : NumberTheoryFunction)
    {remaining : List V} {initial : Except JuliaLean.base.io.Error V}
    {events : List (NaryEvent V)} {value : V}
    (h : BatchNaryChain fn remaining initial events (.ok value))
    (left : V) (outcome : Except JuliaLean.base.io.Error V) :
    BatchNaryChain fn (remaining ++ [left]) initial
      (events ++ [.binary fn left value outcome]) outcome :=
  batchNaryChain_extend fn h left outcome

private theorem batchNaryChain_extend_error {V : Type} (fn : NumberTheoryFunction)
    {remaining : List V} {initial : Except JuliaLean.base.io.Error V}
    {events : List (NaryEvent V)} {error : JuliaLean.base.io.Error}
    (h : BatchNaryChain fn remaining initial events (.error error)) (left : V) :
    BatchNaryChain fn (remaining ++ [left]) initial events (.error error) :=
  batchNaryChain_extend fn h left (.error error)

private theorem batchNaryChain_account {V : Type} (fn : NumberTheoryFunction)
    {remaining : List V} {initial final : Except JuliaLean.base.io.Error V}
    {events : List (NaryEvent V)}
    (h : BatchNaryChain fn remaining initial events final) :
    ∀ (leaf : NaryEvent V), naryEventOutcome leaf = initial →
      events.length ≤ remaining.length ∧
      (∀ event ∈ events, ∃ left right outcome, event = .binary fn left right outcome) ∧
      (naryBinaryInputs events).map Prod.fst = remaining.take events.length ∧
      (naryBinaryInputs events).map Prod.snd =
        (narySuccessfulOutputs (leaf :: events)).take events.length ∧
      (match final with
       | .ok value => events.length = remaining.length ∧
           (leaf :: events).filterMap naryEventError = [] ∧
           ∃ last, (leaf :: events).getLast? = some last ∧ naryEventOutcome last = .ok value
       | .error error => (leaf :: events).filterMap naryEventError = [error] ∧
           ∃ last, (leaf :: events).getLast? = some last ∧ naryEventError last = some error) := by
  induction h with
  | done value =>
      intro leaf hleaf
      refine ⟨by simp, by simp, rfl, rfl, rfl, ?_, leaf, rfl, hleaf⟩
      simp [naryEventError, hleaf]
  | failed todo error =>
      intro leaf hleaf
      refine ⟨by simp, by simp, rfl, rfl, ?_, leaf, rfl, ?_⟩ <;>
        simp [naryEventError, hleaf]
  | step left value todo outcome final tail next ih =>
      intro leaf hleaf
      have hs := ih (.binary fn left value outcome) rfl
      rcases hs with ⟨hlen, hkind, hleft, hright, hterminal⟩
      refine ⟨by simp only [List.length_cons]; omega, ?_, ?_, ?_, ?_⟩
      · intro event hevent
        simp only [List.mem_cons] at hevent
        rcases hevent with rfl | hevent
        · exact ⟨left, value, outcome, rfl⟩
        · exact hkind event hevent
      · simpa [naryBinaryInputs] using congrArg (List.cons left) hleft
      · have hout : narySuccessfulOutputs (leaf :: .binary fn left value outcome :: tail) =
            value :: narySuccessfulOutputs (.binary fn left value outcome :: tail) := by
          unfold narySuccessfulOutputs
          rw [List.filterMap_cons]
          simp only [hleaf, Except.toOption]
        rw [hout, List.length_cons, List.take_succ_cons]
        simpa [naryBinaryInputs] using congrArg (List.cons value) hright
      · cases final with
        | ok result =>
            rcases hterminal with ⟨hlenEq, herr, last, hlast, hout⟩
            refine ⟨by simp only [List.length_cons]; omega, ?_, last, ?_, hout⟩
            · simpa [List.filterMap_cons, naryEventError, hleaf] using herr
            · simpa using hlast
        | error error =>
            rcases hterminal with ⟨herr, last, hlast, hout⟩
            refine ⟨?_, last, ?_, hout⟩
            · simpa [List.filterMap_cons, naryEventError, hleaf] using herr
            · simpa using hlast

private def BatchNaryLeaf {W V : Type} (ops : NaryOps (JuliaLean.base.io.M W) V)
    (fn : NumberTheoryFunction) (values pending : List V) (leaf : NaryEvent V) : Prop :=
  (∀ skip, skip < pending.length → narySuffixHasCustom ops fn values skip = false) ∧
  match leaf with
  | .unary selected input _ => selected = fn ∧ values = [input] ∧ pending = []
  | .binary selected left right _ => selected = fn ∧ values = pending ++ [left, right]
  | .custom selected first second rest _ =>
      selected = fn ∧ rest ≠ [] ∧ values = pending ++ first :: second :: rest ∧
      narySuffixHasCustom ops fn values pending.length = true

private theorem batchNaryLeaf_cons {W V : Type}
    (ops : NaryOps (JuliaLean.base.io.M W) V) (fn : NumberTheoryFunction)
    (a : V) {values pending : List V} {leaf : NaryEvent V}
    (hsize : 2 ≤ values.length)
    (hnone : narySuffixHasCustom ops fn (a :: values) 0 = false)
    (h : BatchNaryLeaf ops fn values pending leaf) :
    BatchNaryLeaf ops fn (a :: values) (a :: pending) leaf := by
  rcases h with ⟨hskip, hleaf⟩
  constructor
  · intro skip hlt
    cases skip with
    | zero => exact hnone
    | succ skip =>
        change narySuffixHasCustom ops fn values skip = false
        apply hskip
        simp only [List.length_cons] at hlt
        omega
  · cases leaf with
    | unary selected input outcome =>
        rcases hleaf with ⟨_, hv, _⟩
        simp [hv] at hsize
    | binary selected left right outcome =>
        rcases hleaf with ⟨hfn, hv⟩
        exact ⟨hfn, congrArg (List.cons a) hv⟩
    | custom selected first second rest outcome =>
        rcases hleaf with ⟨hfn, hrest, hv, hcustom⟩
        exact ⟨hfn, hrest, congrArg (List.cons a) hv, hcustom⟩

private def BatchNarySummary {W V : Type} (ops : NaryOps (JuliaLean.base.io.M W) V)
    (fn : NumberTheoryFunction) (values : List V)
    (observed : Option (Except (JuliaLean.base.io.Error × (W × List (NaryEvent V)))
      (V × (W × List (NaryEvent V))))) : Prop :=
  match observed with
  | none => True
  | some (.ok (value, (_, trace))) =>
      ∃ pending leaf outer, trace = leaf :: outer ∧
        BatchNaryLeaf ops fn values pending leaf ∧
        BatchNaryChain fn pending.reverse (naryEventOutcome leaf) outer (.ok value)
  | some (.error (error, (_, trace))) =>
      ∃ pending leaf outer, trace = leaf :: outer ∧
        BatchNaryLeaf ops fn values pending leaf ∧
        BatchNaryChain fn pending.reverse (naryEventOutcome leaf) outer (.error error)

private theorem batchNaryTail {W V : Type} (ops : NaryOps (JuliaLean.base.io.M W) V)
    (fn : NumberTheoryFunction) : ∀ (rest : List V) (a : V) (world : W),
    BatchNarySummary ops fn (a :: rest)
      (naryTail (observeNaryOps ops) fn a rest (world, []))
  | [], a, world => by
      simp only [naryTail, observeNaryOps, recordCall_apply, Prod.fst, Prod.snd]
      cases hc : ops.unary fn a world with
      | none => trivial
      | some result =>
          cases result with
          | error pair =>
              rcases pair with ⟨error, nextWorld⟩
              refine ⟨[], .unary fn a (.error error), [], rfl, ?_, .failed [] error⟩
              exact ⟨by simp, rfl, rfl, rfl⟩
          | ok pair =>
              rcases pair with ⟨value, nextWorld⟩
              refine ⟨[], .unary fn a (.ok value), [], rfl, ?_, .done value⟩
              exact ⟨by simp, rfl, rfl, rfl⟩
  | [b], a, world => by
      simp only [naryTail, observeNaryOps, recordCall_apply, Prod.fst, Prod.snd]
      cases hc : ops.binary fn a b world with
      | none => trivial
      | some result =>
          cases result with
          | error pair =>
              rcases pair with ⟨error, nextWorld⟩
              refine ⟨[], .binary fn a b (.error error), [], rfl, ?_, .failed [] error⟩
              exact ⟨by simp, rfl, rfl⟩
          | ok pair =>
              rcases pair with ⟨value, nextWorld⟩
              refine ⟨[], .binary fn a b (.ok value), [], rfl, ?_, .done value⟩
              exact ⟨by simp, rfl, rfl⟩
  | b :: c :: cs, a, world => by
      simp only [naryTail, observeNaryOps]
      cases hs : ops.customNary fn a b (c :: cs) with
      | some selected =>
          simp only [Option.map_some, recordCall_apply]
          cases hc : selected world with
          | none => trivial
          | some result =>
              cases result with
              | error pair =>
                  rcases pair with ⟨error, nextWorld⟩
                  refine ⟨[], .custom fn a b (c :: cs) (.error error), [], rfl, ?_, .failed [] error⟩
                  exact ⟨by simp, rfl, by simp, rfl, by simp [narySuffixHasCustom, hs]⟩
              | ok pair =>
                  rcases pair with ⟨value, nextWorld⟩
                  refine ⟨[], .custom fn a b (c :: cs) (.ok value), [], rfl, ?_, .done value⟩
                  exact ⟨by simp, rfl, by simp, rfl, by simp [narySuffixHasCustom, hs]⟩
      | none =>
          simp only [Option.map_none, io_bind]
          have hi := batchNaryTail ops fn (c :: cs) b world
          generalize ht : naryTail (observeNaryOps ops) fn b (c :: cs) (world, []) = outcome at hi
          have hraw := ht
          unfold observeNaryOps at hraw
          rw [hraw]
          cases outcome with
          | none => trivial
          | some result =>
              have hnone : narySuffixHasCustom ops fn (a :: b :: c :: cs) 0 = false := by
                simp [narySuffixHasCustom, hs]
              cases result with
              | error pair =>
                  rcases pair with ⟨error, nextWorld, trace⟩
                  rcases hi with ⟨pending, leaf, outer, htrace, hleaf, hchain⟩
                  refine ⟨a :: pending, leaf, outer, htrace,
                    batchNaryLeaf_cons ops fn a (by simp) hnone hleaf, ?_⟩
                  simpa using batchNaryChain_extend_error fn hchain a
              | ok pair =>
                  rcases pair with ⟨value, nextWorld, trace⟩
                  rcases hi with ⟨pending, leaf, outer, htrace, hleaf, hchain⟩
                  simp only [recordCall_apply, Prod.fst, Prod.snd]
                  cases hc : ops.binary fn a value nextWorld with
                  | none => trivial
                  | some result =>
                      cases result with
                      | error pair =>
                          rcases pair with ⟨error, finalWorld⟩
                          refine ⟨a :: pending, leaf, outer ++ [.binary fn a value (.error error)], ?_,
                            batchNaryLeaf_cons ops fn a (by simp) hnone hleaf, ?_⟩
                          · simp [htrace]
                          · simpa using batchNaryChain_extend_ok fn hchain a (.error error)
                      | ok pair =>
                          rcases pair with ⟨result, finalWorld⟩
                          refine ⟨a :: pending, leaf, outer ++ [.binary fn a value (.ok result)], ?_,
                            batchNaryLeaf_cons ops fn a (by simp) hnone hleaf, ?_⟩
                          · simp [htrace]
                          · simpa using batchNaryChain_extend_ok fn hchain a (.ok result)

private theorem batchNaryLeaf_public {W V : Type}
    (ops : NaryOps (JuliaLean.base.io.M W) V) (fn : NumberTheoryFunction)
    (a b : V) (cs : Varargs V) {pending : List V} {leaf : NaryEvent V}
    (h : BatchNaryLeaf ops fn (b :: cs.values) pending leaf) :
    NaryLeafProvenance ops fn a b cs (a :: pending) leaf := by
  rcases h with ⟨hskip, hleaf⟩
  refine ⟨by simp, ?_, ?_⟩
  · intro skip hpos hlt
    cases skip with
    | zero => omega
    | succ skip =>
        change narySuffixHasCustom ops fn (b :: cs.values) skip = false
        apply hskip
        simp only [List.length_cons] at hlt
        omega
  · cases leaf with
    | unary selected input outcome =>
        rcases hleaf with ⟨hfn, hv, hp⟩
        have hb : b = input := (List.cons.inj hv).1
        have hcs : cs.values = [] := (List.cons.inj hv).2
        exact ⟨hfn, hcs, by simp [hp], hb.symm⟩
    | binary selected left right outcome =>
        rcases hleaf with ⟨hfn, hv⟩
        refine ⟨hfn, ?_, congrArg (List.cons a) hv⟩
        intro hz
        have := congrArg List.length hv
        simp [hz] at this
    | custom selected first second rest outcome =>
        rcases hleaf with ⟨hfn, hrest, hv, hselected⟩
        exact ⟨hfn, hrest, congrArg (List.cons a) hv, hselected⟩

private theorem batchNaryAccount_public {V : Type} (fn : NumberTheoryFunction)
    (pending : List V) (leaf : NaryEvent V) (outer : List (NaryEvent V))
    (final : Except JuliaLean.base.io.Error V)
    (h : BatchNaryChain fn pending.reverse (naryEventOutcome leaf) outer final) :
    NaryOuterAccounting fn pending leaf outer ∧
      NaryTerminalAccounting pending leaf outer final := by
  obtain ⟨hlen, hkind, hleft, hright, hterminal⟩ := batchNaryChain_account fn h leaf rfl
  refine ⟨⟨?_, hkind, hleft, hright⟩, ?_⟩
  · simpa using hlen
  · cases final <;> simpa [NaryTerminalAccounting] using hterminal

private theorem batchNary_open {W V : Type}
    (ops : NaryOps (JuliaLean.base.io.M W) V) (fn : NumberTheoryFunction)
    (a b : V) (cs : Varargs V) (world : W) :
    let observed := ((naryTail (observeNaryOps ops) fn b cs.values) >>=
      fun value => (observeNaryOps ops).binary fn a value) (world, [])
    match observed with
    | none => True
    | some (.ok (value, (_, trace))) =>
        ∃ pending leaf outer, trace = leaf :: outer ∧
          NaryLeafProvenance ops fn a b cs pending leaf ∧
          NaryOuterAccounting fn pending leaf outer ∧
          NaryTerminalAccounting pending leaf outer (.ok value)
    | some (.error (error, (_, trace))) =>
        ∃ pending leaf outer, trace = leaf :: outer ∧
          NaryLeafProvenance ops fn a b cs pending leaf ∧
          NaryOuterAccounting fn pending leaf outer ∧
          NaryTerminalAccounting pending leaf outer (.error error) := by
  dsimp only
  rw [io_bind]
  have hi := batchNaryTail ops fn cs.values b world
  cases ht : naryTail (observeNaryOps ops) fn b cs.values (world, []) with
  | none => trivial
  | some result =>
      rw [ht] at hi
      cases result with
      | error pair =>
          rcases pair with ⟨error, nextWorld, trace⟩
          rcases hi with ⟨pending, leaf, outer, htrace, hleaf, hchain⟩
          refine ⟨a :: pending, leaf, outer, htrace, batchNaryLeaf_public ops fn a b cs hleaf, ?_⟩
          apply batchNaryAccount_public
          simpa using batchNaryChain_extend_error fn hchain a
      | ok pair =>
          rcases pair with ⟨value, nextWorld, trace⟩
          rcases hi with ⟨pending, leaf, outer, htrace, hleaf, hchain⟩
          simp only [observeNaryOps, recordCall_apply]
          cases hc : ops.binary fn a value nextWorld with
          | none => trivial
          | some result =>
              cases result with
              | error pair =>
                  rcases pair with ⟨error, finalWorld⟩
                  refine ⟨a :: pending, leaf, outer ++ [.binary fn a value (.error error)],
                    by simp [htrace], batchNaryLeaf_public ops fn a b cs hleaf, ?_⟩
                  apply batchNaryAccount_public
                  simpa using batchNaryChain_extend_ok fn hchain a (.error error)
              | ok pair =>
                  rcases pair with ⟨result, finalWorld⟩
                  refine ⟨a :: pending, leaf, outer ++ [.binary fn a value (.ok result)],
                    by simp [htrace], batchNaryLeaf_public ops fn a b cs hleaf, ?_⟩
                  apply batchNaryAccount_public
                  simpa using batchNaryChain_extend_ok fn hchain a (.ok result)


def NaryOpenDispatchAccountingReasonable : Prop :=
  ∀ (W V : Type) (ops : NaryOps (JuliaLean.base.io.M W) V)
      (fn : NumberTheoryFunction) (a b : V) (cs : Varargs V) (world : W),
    ReasonableInt (cs.values.length : Int) →
    let observed := match fn with
      | .gcd => gcdNary (observeNaryOps ops) a b cs (world, [])
      | .lcm => lcmNary (observeNaryOps ops) a b cs (world, [])
    match observed with
    | none => True
    | some (.ok (value, (_, trace))) =>
        ∃ pending leaf outer, trace = leaf :: outer ∧
          NaryLeafProvenance ops fn a b cs pending leaf ∧
          NaryOuterAccounting fn pending leaf outer ∧
          NaryTerminalAccounting pending leaf outer (.ok value)
    | some (.error (error, (_, trace))) =>
        ∃ pending leaf outer, trace = leaf :: outer ∧
          NaryLeafProvenance ops fn a b cs pending leaf ∧
          NaryOuterAccounting fn pending leaf outer ∧
          NaryTerminalAccounting pending leaf outer (.error error)

theorem NaryOpenDispatchAccountingReasonable_weaken :
    NaryOpenDispatchAccounting → NaryOpenDispatchAccountingReasonable := by
  intro h W V ops fn a b cs world hlength
  apply h W V ops fn a b cs world

theorem NaryOpenDispatchAccountingReasonable_proven :
    NaryOpenDispatchAccountingReasonable := by
  intro W V ops fn a b cs world hlength
  cases fn <;> exact batchNary_open ops _ a b cs world

theorem naryOpenDispatchAccounting_proven : NaryOpenDispatchAccounting := by
  intro W V ops fn a b cs world
  cases fn <;> exact batchNary_open ops _ a b cs world

end JuliaLean.Proofs.base.intfuncs.Models2Group16

namespace JuliaLean.Proofs.base.intfuncs.NaryDispatch

open JuliaLean.Registry

def entries : List Entry := [
  { id := "intfuncs-nary-open-dispatch-accounting",
    juliaFile := "base/intfuncs.jl",
    juliaFns := ["gcd(a::Real, b::Real, c::Real...)", "lcm(a::Real, b::Real, c::Real...)"],
    statement := "For arbitrary effectful unary, binary and selected custom n-ary methods, completed gcd/lcm executions honor the first selected custom suffix, preserve the fixed function identity and original prefix operands, pass each actual result handle to the next outer call, and stop at the unique first exception without evaluating remaining outer calls.",
    source := "base/intfuncs.jl:161-162 (dispatch, operand/reference provenance, call-accounting and exception-flow invariants)",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.intfuncs.Models2Group16.NaryOpenDispatchAccounting,
    thm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.naryOpenDispatchAccounting_proven,
    rprop := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.NaryOpenDispatchAccountingReasonable,
    rweaken := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.NaryOpenDispatchAccountingReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.NaryOpenDispatchAccountingReasonable_proven }
]

end JuliaLean.Proofs.base.intfuncs.NaryDispatch

