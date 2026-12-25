import JuliaLean.Proofs.base.bitarray.ExtendedAllIndices
import JuliaLean.Proofs.base.bitarray.ExtendedCatDims
import JuliaLean.Proofs.base.bitarray.ExtendedConcat
import JuliaLean.Proofs.base.bitarray.ExtendedConstructors
import JuliaLean.Proofs.base.bitarray.ExtendedDeleteIndices
import JuliaLean.Proofs.base.bitarray.ExtendedDeleteMask
import JuliaLean.Proofs.base.bitarray.ExtendedDenseConversion
import JuliaLean.Proofs.base.bitarray.ExtendedEmpty
import JuliaLean.Proofs.base.bitarray.ExtendedExtrema
import JuliaLean.Proofs.base.bitarray.ExtendedFilter
import JuliaLean.Proofs.base.bitarray.ExtendedFront
import JuliaLean.Proofs.base.bitarray.ExtendedIndices
import JuliaLean.Proofs.base.bitarray.ExtendedIteratorConstructors
import JuliaLean.Proofs.base.bitarray.ExtendedMask
import JuliaLean.Proofs.base.bitarray.ExtendedMutation
import JuliaLean.Proofs.base.bitarray.ExtendedOffsets
import JuliaLean.Proofs.base.bitarray.ExtendedOverflow
import JuliaLean.Proofs.base.bitarray.ExtendedPreflight
import JuliaLean.Proofs.base.bitarray.ExtendedResize
import JuliaLean.Proofs.base.bitarray.ExtendedReverse
import JuliaLean.Proofs.base.bitarray.ExtendedRotation
import JuliaLean.Proofs.base.bitarray.ExtendedSplice
import JuliaLean.Proofs.base.bitarray.ExtendedSplitRest
import JuliaLean.Proofs.base.bitarray.ExtendedSum

namespace JuliaLean.Proofs.base.bitarray.ExtendedContracts

def entries : List JuliaLean.Registry.Entry :=
  ExtendedAllIndices.entries ++ ExtendedCatDims.entries ++ ExtendedConcat.entries ++ ExtendedConstructors.entries ++
    ExtendedDeleteIndices.entries ++ ExtendedDeleteMask.entries ++ ExtendedDenseConversion.entries ++
    (ExtendedEmpty.entries.map fun e =>
      if e.id == "bitarray-extended-1226-1270-empty" then
        { e with id := "bitarray-extended-1226-1270-empty-dense-agreement" }
      else e) ++ ExtendedExtrema.entries ++ ExtendedFilter.entries ++ ExtendedIndices.entries ++
    ExtendedFront.entries ++ ExtendedIteratorConstructors.entries ++ ExtendedMask.entries ++ ExtendedMutation.entries ++
    ExtendedOffsets.entries ++ ExtendedOverflow.entries ++
    ExtendedPreflight.entries ++ ExtendedResize.entries ++ ExtendedReverse.entries ++
    ExtendedRotation.entries ++ ExtendedSplice.entries ++ ExtendedSplitRest.entries ++ ExtendedSum.entries

end JuliaLean.Proofs.base.bitarray.ExtendedContracts
