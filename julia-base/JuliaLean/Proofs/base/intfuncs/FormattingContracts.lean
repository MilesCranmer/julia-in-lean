import JuliaLean.Proofs.base.intfuncs.BaseFormattingBounds
import JuliaLean.Proofs.base.intfuncs.BasePositiveNative
import JuliaLean.Proofs.base.intfuncs.ConcreteAppendFormatting
import JuliaLean.Proofs.base.intfuncs.PositiveString

namespace JuliaLean.Proofs.base.intfuncs

open JuliaLean.Registry

def entriesWithFormatting : List Entry := entries.map fun entry =>
  match entry.id with
  | "intfuncs-string-positive-format" =>
    { entry with status := .proven, thm := some ``holdRestated.stringRoundtrip_proven }
  | "intfuncs-base-string-positive" =>
    { entry with status := .proven, thm := some ``holdRestated.baseStringPositive_proven }
  | "memsafety-intfuncs-formatting" =>
    { entry with status := .proven, thm := some ``holdRestated.formattingMemorySafeFull_proven }
  | "intfuncs-append-decimal" =>
    { entry with status := .proven, thm := some ``holdRestated.appendDecimalDigits_proven }
  | "intfuncs-append-nine-digits" =>
    { entry with status := .proven, thm := some ``holdRestated.appendNineDigitsSpec_proven }
  | "intfuncs-append-fast" =>
    { entry with status := .proven, thm := some ``holdRestated.appendFastSpec_proven }
  | _ => entry

end JuliaLean.Proofs.base.intfuncs
