import JuliaLean.base.reducedim
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.reducedim.ExtendedContracts

open JuliaLean.Registry JuliaLean.Reasonable
open JuliaLean.base.reducedim

private def inputHasReasonableAxes {α : Type} (ops : Operations)
    (bounds : ops.Axis → Int × Int) (a : ops.Input α) : Prop :=
  ∃ axes, ops.axesInput a = .ok axes ∧ ReasonableAxes (axes.map bounds)

def MultiKeywordForwarding : Prop :=
  ∀ (ops : Operations) (α β γ Extra : Type)
    (reduceCall : ops.Operator → ops.Input β → ReductionPacket ops.Region γ Extra → Result (ReducedResult ops.Array γ))
    (f : ops.Function) (op : ops.Operator) (a : ops.Input α) (rest : List (ops.Input α))
    packet,
      (∀ e, ops.mapMany (β := β) f a rest = .error e →
        mapreduceMultiKeywords (β := β) ops reduceCall f op a rest packet = .error e) ∧
      (∀ mapped, ops.mapMany (β := β) f a rest = .ok mapped →
        mapreduceMultiKeywords (β := β) ops reduceCall f op a rest packet = reduceCall op mapped packet)

def MultiKeywordForwardingReasonable : Prop :=
  ∀ (ops : Operations) (α β γ Extra : Type)
    (reduceCall : ops.Operator → ops.Input β → ReductionPacket ops.Region γ Extra → Result (ReducedResult ops.Array γ))
    (f : ops.Function) (op : ops.Operator) (a : ops.Input α) (rest : List (ops.Input α))
    (bounds : ops.Axis → Int × Int),
    (∀ input ∈ a :: rest, inputHasReasonableAxes ops bounds input) → ∀ packet,
      (∀ e, ops.mapMany (β := β) f a rest = .error e →
        mapreduceMultiKeywords (β := β) ops reduceCall f op a rest packet = .error e) ∧
      (∀ mapped, ops.mapMany (β := β) f a rest = .ok mapped →
        mapreduceMultiKeywords (β := β) ops reduceCall f op a rest packet = reduceCall op mapped packet)

theorem multiKeyword_weaken : MultiKeywordForwarding → MultiKeywordForwardingReasonable :=
  fun h ops α β γ extra reduction f op a rest _ _ => h ops α β γ extra reduction f op a rest

theorem multiKeyword_proven : MultiKeywordForwarding := by
  intro ops α β γ extra reduction f op a rest packet
  constructor <;> intro value h <;>
    simp [mapreduceMultiKeywords, h, bind, Except.bind]

theorem multiKeyword_reasonable_proven : MultiKeywordForwardingReasonable :=
  multiKeyword_weaken multiKeyword_proven

def ColonKeywordForwarding : Prop :=
  ∀ (ops : Operations) (α β Extra : Type)
    (mapreduceCall : ops.Function → ops.Operator → ops.Input α → ReductionPacket ops.Region β Extra → Result (ReducedResult ops.Array β))
    (kind : GeneratedReduction) (f : ops.Function) (a : ops.Input α) packet,
      generatedColonKeywords ops mapreduceCall kind a packet =
        generatedMappedColonKeywords ops mapreduceCall kind ops.identity a packet ∧
      generatedMappedColonKeywords ops mapreduceCall kind f a packet =
        match kind with
        | .sum => mapreduceCall f ops.addSum a packet
        | .prod => mapreduceCall f ops.mulProd a packet
        | .maximum => mapreduceCall f ops.maximum a packet
        | .minimum => mapreduceCall f ops.minimum a packet
        | .extrema => mapreduceCall (ops.makeExtremaMap f) ops.extremaRF a packet

def ColonKeywordForwardingReasonable : Prop :=
  ∀ (ops : Operations) (α β Extra : Type)
    (mapreduceCall : ops.Function → ops.Operator → ops.Input α → ReductionPacket ops.Region β Extra → Result (ReducedResult ops.Array β))
    (kind : GeneratedReduction) (f : ops.Function) (a : ops.Input α) (bounds : ops.Axis → Int × Int),
    inputHasReasonableAxes ops bounds a → ∀ packet,
      generatedColonKeywords ops mapreduceCall kind a packet =
        generatedMappedColonKeywords ops mapreduceCall kind ops.identity a packet ∧
      generatedMappedColonKeywords ops mapreduceCall kind f a packet =
        match kind with
        | .sum => mapreduceCall f ops.addSum a packet
        | .prod => mapreduceCall f ops.mulProd a packet
        | .maximum => mapreduceCall f ops.maximum a packet
        | .minimum => mapreduceCall f ops.minimum a packet
        | .extrema => mapreduceCall (ops.makeExtremaMap f) ops.extremaRF a packet

theorem colonKeyword_weaken : ColonKeywordForwarding → ColonKeywordForwardingReasonable :=
  fun h ops α β extra reduction kind f a _ _ => h ops α β extra reduction kind f a

theorem colonKeyword_proven : ColonKeywordForwarding := by
  intro ops α β extra reduction kind f a packet
  cases kind <;> exact ⟨rfl, rfl⟩

theorem colonKeyword_reasonable_proven : ColonKeywordForwardingReasonable :=
  colonKeyword_weaken colonKeyword_proven

private theorem decode_dims_init {D I X : Type} (colon dims : D) (init : I) :
    decodeReductionKeywords (Extra := X) colon [.dims dims, .init init] =
      some (dims, .explicit init) ∧
    decodeReductionKeywords (Extra := X) colon [.init init, .dims dims] =
      some (dims, .explicit init) := ⟨rfl, rfl⟩

private theorem reject_extra {D I X : Type} (colon : D) (init : I)
    (name : {s : String // s ≠ "dims" ∧ s ≠ "init"}) (value : X) :
    decodeReductionKeywords colon [.init init, .extra name value] = none := rfl

def entries : List Entry := [
  { id := "reducedim-multi-keyword-forwarding", juliaFile := "base/reducedim.jl"
    juliaFns := ["mapreduce(f, op, A::AbstractArrayOrBroadcasted, B::AbstractArrayOrBroadcasted...; kw...)"]
    statement := "A mapping failure prevents reduction; a successful map passes its result and the entire ordered keyword packet to reduce."
    source := "base/reducedim.jl:330-331", status := .proven
    prop := ``MultiKeywordForwarding, thm := some ``multiKeyword_proven
    rprop := some ``MultiKeywordForwardingReasonable, rweaken := some ``multiKeyword_weaken
    rstatus := .proven, rthm := some ``multiKeyword_reasonable_proven },
  { id := "reducedim-colon-keyword-forwarding", juliaFile := "base/reducedim.jl"
    juliaFns := ["($_fname)(a, ::Colon; kw...)", "($_fname)(f, a, ::Colon; kw...)"]
    statement := "The five Colon reductions forward all keywords unchanged, select their own operator, and wrap the mapper only for extrema."
    source := "base/reducedim.jl:990-1001", status := .proven
    prop := ``ColonKeywordForwarding, thm := some ``colonKeyword_proven
    rprop := some ``ColonKeywordForwardingReasonable, rweaken := some ``colonKeyword_weaken
    rstatus := .proven, rthm := some ``colonKeyword_reasonable_proven }
]

end JuliaLean.Proofs.base.reducedim.ExtendedContracts
