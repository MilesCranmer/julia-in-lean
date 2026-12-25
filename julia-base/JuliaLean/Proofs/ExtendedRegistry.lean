import JuliaLean.Registry.Types
import JuliaLean.Proofs.base.abstractarraymath.ExtendedContracts
import JuliaLean.Proofs.base.accumulate.ExtendedContracts
import JuliaLean.Proofs.base.array.ExtendedContracts
import JuliaLean.Proofs.base.arraymath.ExtendedContracts
import JuliaLean.Proofs.base.boot.ExtendedContracts
import JuliaLean.Proofs.base.broadcast.ExtendedContracts
import JuliaLean.Proofs.base.complex.ExtendedContracts
import JuliaLean.Proofs.base.deprecated.ExtendedContracts
import JuliaLean.Proofs.base.dict.ExtendedContracts
import JuliaLean.Proofs.base.div.ExtendedContracts
import JuliaLean.Proofs.base.errorshow.ExtendedContracts
import JuliaLean.Proofs.base.essentials.ExtendedContracts
import JuliaLean.Proofs.base.experimental.ExtendedContracts
import JuliaLean.Proofs.base.genericmemory.ExtendedContracts
import JuliaLean.Proofs.base.gmp.ExtendedContracts
import JuliaLean.Proofs.base.hashing.ExtendedContracts
import JuliaLean.Proofs.base.iddict.ExtendedContracts
import JuliaLean.Proofs.base.indices.ExtendedContracts
import JuliaLean.Proofs.base.int.ExtendedContracts
import JuliaLean.Proofs.base.intfuncs.ExtendedContracts
import JuliaLean.Proofs.base.linked_list.ExtendedContracts
import JuliaLean.Proofs.base.logging.ConsoleLogger.ExtendedContracts
import JuliaLean.Proofs.base.mathconstants.ExtendedContracts
import JuliaLean.Proofs.base.mpfr.ExtendedContracts
import JuliaLean.Proofs.base.multimedia.ExtendedContracts
import JuliaLean.Proofs.base.permuteddimsarray.ExtendedContracts
import JuliaLean.Proofs.base.precompilation.ExtendedContracts
import JuliaLean.Proofs.base.process.ExtendedContracts
import JuliaLean.Proofs.base.reduce.ExtendedContracts
import JuliaLean.Proofs.base.reducedim.ExtendedContracts
import JuliaLean.Proofs.base.reinterpretarray.ExtendedContracts
import JuliaLean.Proofs.base.reshapedarray.ExtendedContracts
import JuliaLean.Proofs.base.shell.ExtendedContracts
import JuliaLean.Proofs.base.sort.ExtendedContracts
import JuliaLean.Proofs.base.special.trig.ExtendedContracts
import JuliaLean.Proofs.base.strings.basic.ExtendedContracts
import JuliaLean.Proofs.base.strings.search.ExtendedContracts
import JuliaLean.Proofs.base.strings.string.ExtendedContracts
import JuliaLean.Proofs.base.strings.util.ExtendedContracts
import JuliaLean.Proofs.base.threadingconstructs.ExtendedContracts
import JuliaLean.Proofs.base.toml.parser.ExtendedContracts
import JuliaLean.Proofs.base.twiceprecision.ExtendedContracts
import JuliaLean.Proofs.base.twiceprecision.ExtendedTailContracts
import JuliaLean.Proofs.base.views.ExtendedContracts

/-!
Collects the `ExtendedContracts` registry entries under
`JuliaLean/Proofs/base/**`, except those of `bitarray/` and `abstractarray/`
and the four theorem-only `ExtendedContracts`
files without `entries : List Entry` (`Enums`, `abstractdict`, `arrayshow`, `loading`).
-/

namespace JuliaLean.Proofs.ExtendedRegistry

open JuliaLean.Registry

/-- Registry entries of the `Extended*Contracts` modules. -/
def extendedEntries : List Entry :=
  JuliaLean.Proofs.base.abstractarraymath.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.accumulate.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.array.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.arraymath.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.boot.ExtendedContracts.entries ++
  JuliaLean.base.broadcast.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.complex.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.deprecated.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.dict.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.div.ExtendedContracts.entries ++
  JuliaLean.ErrorShow.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.essentials.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.experimental.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.genericmemory.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.gmp.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.hashing.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.iddict.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.indices.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.int.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.intfuncs.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.linked_list.ExtendedContracts.entries ++
  JuliaLean.Logging.ConsoleExtendedContracts.entries ++
  JuliaLean.Proofs.base.mathconstants.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.mpfr.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.multimedia.ExtendedContracts.entries ++
  JuliaLean.base.permuteddimsarray.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.precompilation.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.process.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.reduce.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.reducedim.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.reinterpretarray.ExtendedContracts.entries ++
  JuliaLean.base.reshapedarray.ExtendedContracts.entries ++
  JuliaLean.ShellCmd.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.sort.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.special.trig.ExtendedContracts.entries ++
  JuliaLean.Strings.BasicExtendedContracts.entries ++
  JuliaLean.Strings.SearchExtendedContracts.entries ++
  JuliaLean.Strings.StringExtendedContracts.entries ++
  JuliaLean.Proofs.base.strings.util.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.threadingconstructs.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.toml.parser.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.twiceprecision.ExtendedContracts.entries ++
  JuliaLean.Proofs.base.twiceprecision.ExtendedTailContracts.entries ++
  JuliaLean.base.views.ExtendedContracts.entries

end JuliaLean.Proofs.ExtendedRegistry
