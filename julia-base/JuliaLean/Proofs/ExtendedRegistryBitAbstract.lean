import JuliaLean.Proofs.base.bitarray.ExtendedContracts
import JuliaLean.Proofs.base.abstractarray.ExtendedContracts

namespace JuliaLean.Proofs.ExtendedRegistryBitAbstract

def bitAbstractExtendedEntries : List JuliaLean.Registry.Entry :=
  base.bitarray.ExtendedContracts.entries ++ base.abstractarray.ExtendedContracts.entries

end JuliaLean.Proofs.ExtendedRegistryBitAbstract
