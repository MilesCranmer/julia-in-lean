import JuliaLean.Proofs.base.abstractdict
import JuliaLean.base.iddict
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.iddict.ExtendedContracts

open JuliaLean.Registry
open JuliaLean.Reasonable (ReasonableInt)
open JuliaLean.DictsCov.IdDictRows (State method189)
open JuliaLean.base.abstractdict (DictOps filterInOnePassAD)

private def lookupAt {T K V : Type} (ops : DictOps T (State K V) K V) (keyEq : K → K → Bool)
    (f : K × V → Bool) (d : State K V) : Prop :=
  (∀ d' k out, ops.delete d' k = .ok out →
    ∀ q, ops.get out q = if keyEq q k then none else ops.get d' q) →
  ∀ (onePass : (K × V → Bool) → State K V → State K V),
  filterInOnePassAD ops f d = .ok (onePass f d) →
  ∀ q, ops.get (method189 onePass f d) q = (ops.pairs d).foldl
    (fun old pair => if f pair then old else if keyEq q pair.1 then none else old) (ops.get d q)

def FilterLookup : Prop := ∀ {T K V : Type} (ops : DictOps T (State K V) K V) keyEq f d,
  lookupAt ops keyEq f d
def FilterLookupReasonable : Prop := ∀ {T K V : Type} (ops : DictOps T (State K V) K V) keyEq f d,
  ReasonableInt (ops.pairs d).length → lookupAt ops keyEq f d

theorem filterLookup_proven : FilterLookup := by
  intro T K V ops keyEq f d hdel impl hr q
  exact JuliaLean.Derived.Topic4.Group15.ad_filter_one_pass_lookup_fold ops keyEq hdel f d
    (impl f d) hr q

theorem filterLookup_weaken : FilterLookup → FilterLookupReasonable := by
  intro h T K V ops eq f d _
  exact h ops eq f d

theorem filterLookup_reasonable : FilterLookupReasonable := filterLookup_weaken filterLookup_proven

def entries : List Entry := [
  { id := "iddict-one-pass-filter-identity-lookups", juliaFile := "base/iddict.jl",
    juliaFns := ["filter!(f, d::IdDict)"], source := "base/iddict.jl:187-189; base/abstractdict.jl:452-459",
    statement := "A one-pass filter leaves a lookup unchanged unless the predicate rejects a stored key with the queried identity.",
    status := .proven, prop := ``FilterLookup, thm := some ``filterLookup_proven,
    rprop := some ``FilterLookupReasonable, rstatus := .proven,
    rweaken := some ``filterLookup_weaken, rthm := some ``filterLookup_reasonable }
]

end JuliaLean.Proofs.base.iddict.ExtendedContracts
