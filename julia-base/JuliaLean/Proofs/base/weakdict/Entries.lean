import JuliaLean.Core
import JuliaLean.Registry.Types
import JuliaLean.base.iddict
import JuliaLean.base.idset
import JuliaLean.base.weakdict
import JuliaLean.Proofs.base.iddict.Contracts
import JuliaLean.Proofs.base.idset.Contracts
import JuliaLean.Proofs.base.weakdict.Contracts
import JuliaLean.Proofs.base.iddict.ProofTable
import JuliaLean.Proofs.base.iddict.ProofIdDict
import JuliaLean.Proofs.base.idset.ProofIdSet
import JuliaLean.Proofs.base.iddict.Refutations
import JuliaLean.Proofs.base.weakdict.Refutations
import JuliaLean.Proofs.base.idset.Refutations
import JuliaLean.Proofs.base.abstractset.IdSetClaims
import JuliaLean.Reasonable

namespace JuliaLean.IdDicts

open JuliaLean.Registry

open JuliaLean.Reasonable

private def reasonableValue : JVal → Prop
  | .int n | .flt n | .vec _ n | .fvec _ n => ReasonableInt n
  | .sym s | .str s => ReasonableInt (s.utf8ByteSize : Int)
  | .nothing => True

def WeakKeyLengthLiveReasonable : Prop :=
  ∀ (K : JTy) (ops : List WOp), ReasonableInt (ops.length : Int) →
    (∀ op ∈ ops, ∀ v ∈ op.mentions, reasonableValue v) →
    Realistic ops → NoValueFreed ops →
    let w := runW K ops
    (w.length).2 = .ok (w.length).1.iterate.length

theorem weakKeyLengthLiveReasonable_weaken : WeakKeyLengthLive → WeakKeyLengthLiveReasonable :=
  fun h K ops _ _ => h K ops

theorem weakKeyLengthLiveReasonable_refuted : ¬ WeakKeyLengthLiveReasonable := by
  intro h
  have real : Realistic wkOps := by
    refine ⟨?_, ?_, trivial⟩
    · intro x hx; simp at hx; subst hx; rfl
    · intro x _ op hop; simp at hop
  have nofree : NoValueFreed wkOps := by
    intro op hop dead hd op' hop' k v hkv
    simp [wkOps] at hop hop'
    rcases hop with rfl | rfl | rfl <;> cases hd
    rcases hop' with rfl | rfl | rfl <;> cases hkv <;> simp
  have small : ∀ op ∈ wkOps, ∀ v ∈ op.mentions, reasonableValue v := by
    intro op hop v hv
    simp only [wkOps, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl <;>
      simp only [WOp.mentions, List.mem_cons, List.not_mem_nil, or_false] at hv
    all_goals rcases hv with rfl | rfl <;> unfold reasonableValue <;> decide
  have bad := h .any wkOps (by decide) small real nofree
  dsimp only at bad
  revert bad
  decide

def WeakValueReadsTypedReasonable : Prop :=
  ∀ (K V : JTy) (k v dflt : JVal),
    reasonableValue k → reasonableValue v → reasonableValue dflt →
    let r := (WVID.new K V).setindex v k
    r.2 = .ok () →
    r.1.getindex k ≠ .error .typeError ∧ r.1.get k dflt ≠ .error .typeError ∧
    (r.1.getBang k dflt).2 ≠ .error .typeError

theorem weakValueReadsTypedReasonable_weaken : WeakValueReadsTyped → WeakValueReadsTypedReasonable :=
  fun h K V k v d _ _ _ => h K V k v d

theorem weakValueReadsTypedReasonable_refuted : ¬ WeakValueReadsTypedReasonable := by
  intro h
  have bad := h .any .vec (.sym "k") (.fvec 0 1) (.vec 1 0)
    (by unfold reasonableValue; decide) (by unfold reasonableValue; decide)
    (by unfold reasonableValue; decide) (by decide)
  exact bad.1 (by decide)

/-- Registry entries of this area. -/
def entries : List Entry := [
  -- proven
  -- refuted
  { id := "iddicts-weakkeydict-length", juliaFile := "base/weakdict.jl"
    juliaFns := ["setindex!(::WeakKeyDict, v, k)", "length(::WeakKeyDict)", "iterate(::WeakKeyDict)"]
    statement := "After any realistic sequence of setindex!, delete! and garbage collections, length(wkh) equals the number of pairs iteration yields."
    source := "invariant; WeakKeyDict docstring base/weakdict.jl:14-16; length base/weakdict.jl:190-195", status := .refuted
    prop := ``WeakKeyLengthLive, thm := some ``weakKeyLengthLive_refuted
    rprop := some ``WeakKeyLengthLiveReasonable, rweaken := some ``weakKeyLengthLiveReasonable_weaken
    rstatus := .refuted, rthm := some ``weakKeyLengthLiveReasonable_refuted
    issue := "related #24721 (closed); none found (queries: WeakKeyDict finalizer, WeakKeyDict length, WeakKeyDict isequal key, WeakKeyDict replace key, WeakKeyDict dirty, WeakKeyDict stale entry)"
    notes := "Re-setting an isequal key retargets the WeakRef without registering a finalizer (base/weakdict.jl:97-103); once the new key is collected, length counts a dead entry. 1.13.2 has the same code in base/weakkeydict.jl. P2." },
  { id := "iddicts-weakvalue-eltype", juliaFile := "base/weakdict.jl"
    juliaFns := ["setindex!(::WeakValueIdDict, v, k)", "getindex(::WeakValueIdDict, k)", "get(::WeakValueIdDict, k, default)", "get!(::WeakValueIdDict, k, default)"]
    statement := "After h[k] = v succeeds on a WeakValueIdDict{K,V}(), h[k], get(h, k, default) and get!(h, k, default) do not throw TypeError."
    source := "WeakValueIdDict docstring base/weakdict.jl:227 (like IdDict); IdDict setindex! converts values base/iddict.jl:81-83", status := .refuted
    prop := ``WeakValueReadsTyped, thm := some ``weakValueReadsTyped_refuted
    rprop := some ``WeakValueReadsTypedReasonable, rweaken := some ``weakValueReadsTypedReasonable_weaken
    rstatus := .refuted, rthm := some ``weakValueReadsTypedReasonable_refuted
    issue := "related #62831 (merged, adds the type); none found (queries: WeakValueIdDict, WeakValueIdDict TypeError, weak value dict convert)"
    notes := "Master only (the type is not in 1.13.2). WeakValueIdDict{Any,Vector{Int}}()[:k] = [1.0] is accepted; every read throws TypeError. P2." }
]

end JuliaLean.IdDicts
