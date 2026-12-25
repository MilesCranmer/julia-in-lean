import JuliaLean.Proofs.base.toml.parser.Proven
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.toml.parser.ExtendedContracts

open JuliaLean.Toml JuliaLean.Registry
open JuliaLean.Reasonable (ReasonableInt)

private def DigitsAt (n : Nat) : Prop := n < 256 →
  ∀ f : Fin 5, rootValue (bytes% "a = " ++ (intLiteral f n).1) (bytes% "a") = some (intLiteral f n).2

def GeneratedIntegerValues : Prop :=
  (∀ n, DigitsAt n) ∧
  rootValue (bytes% "a = 100000000000000001") (bytes% "a") = some (.int .i128 100000000000000001) ∧
  rootValue (bytes% "a = 0x10000000000000000") (bytes% "a") = some (.int .u128 18446744073709551616) ∧
  rootValue (bytes% "a = 1000000000000000000000000000000001") (bytes% "a") =
    some (.int .big 1000000000000000000000000000000001)

def GeneratedIntegerValuesReasonable : Prop := ∀ n : Nat, ReasonableInt n → DigitsAt n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem generatedIntegerValues_proven : GeneratedIntegerValues := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn f
    exact smallIntegerLiterals f n hn
  all_goals decide +kernel

theorem generatedIntegerValues_weaken : GeneratedIntegerValues → GeneratedIntegerValuesReasonable :=
  fun h n _ => h.1 n

theorem generatedIntegerValues_reasonable : GeneratedIntegerValuesReasonable :=
  generatedIntegerValues_weaken generatedIntegerValues_proven

def entries : List Entry := [
  { id := "toml-generated-integer-base-and-width-values", juliaFile := "base/toml/parser.jl",
    juliaFns := ["parse_integer", "parse_hex", "parse_oct", "parse_bin"], source := "base/toml/parser.jl:1140-1162",
    statement := "The generated parsers preserve small integer values in every base and preserve values across representative Int128, UInt128, and BigInt dispatch boundaries.",
    status := .proven, prop := ``GeneratedIntegerValues, thm := some ``generatedIntegerValues_proven,
    rprop := some ``GeneratedIntegerValuesReasonable, rstatus := .proven,
    rweaken := some ``generatedIntegerValues_weaken, rthm := some ``generatedIntegerValues_reasonable }
]

end JuliaLean.Proofs.base.toml.parser.ExtendedContracts
