import JuliaLean.Proofs.base.multidimensional.registry
import JuliaLean.Proofs.base.multidimensional.reasonable_entries
import JuliaLean.Proofs.base.multidimensional.verified_witnesses

namespace JuliaLean.Proofs.base.multidimensional

open JuliaLean.Registry

private def withEmptyRegionTier (entry : Entry) : Entry :=
  match entry.id with
  | "multidim-cartesianindices-empty-eq" => { entry with
      rprop := some ``CartesianEqArraysReasonable,
      rweaken := some ``CartesianEqArraysReasonable_weaken,
      rstatus := .refuted, rthm := some ``CartesianEqArraysReasonable_refuted }
  | "multidim-copyto-empty-size" => { entry with
      rprop := some ``CopytoSizeCheckedReasonable,
      rweaken := some ``CopytoSizeCheckedReasonable_weaken,
      rstatus := .refuted, rthm := some ``CopytoSizeCheckedReasonable_refuted }
  | _ => entry

def entriesWithReasonableTiers : List Entry := entries.map withEmptyRegionTier

def entriesModels2Group3WithReasonableTiers : List Entry :=
  entriesModels2Group3.map withReasonableTier

end JuliaLean.Proofs.base.multidimensional
