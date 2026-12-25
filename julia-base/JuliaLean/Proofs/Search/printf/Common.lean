import JuliaLean.stdlib.Printf.src.Printf
import JuliaLean.Registry.Types

/-!
Independent observers. These are specifications and test
adapters, not additional translations of Julia implementation code.
The formatting implementation is imported unchanged.
-/

namespace JuliaLean.Proofs.Search.printf

open JuliaLean JuliaLean.Printf

/-- Exercise the public formatting model with one already parsed specification.
Dynamic arguments are supplied separately by searches of `sprintf`. -/
def renderSpec (s : Spec) (a : Arg) : Result Bytes :=
  Printf.format ⟨[[], []], [s], s.nargs⟩ [a]

/-- Decode an ASCII digit, independently of the formatter's digit generator. -/
def digitValue (c : Nat) : Option Nat :=
  if 48 ≤ c ∧ c ≤ 57 then some (c - 48)
  else if 97 ≤ c ∧ c ≤ 102 then some (c - 87)
  else if 65 ≤ c ∧ c ≤ 70 then some (c - 55)
  else none

/-- Positional interpretation with digit-range checking. -/
def readDigits (b : Nat) : Nat → Bytes → Option Nat
  | n, [] => some n
  | n, c :: cs => do
    let d ← digitValue c
    if d < b then readDigits b (b * n + d) cs else none

/-- A numeral has at least one digit. -/
def readUnsigned (b : Nat) (cs : Bytes) : Option Nat :=
  if cs.isEmpty then none else readDigits b 0 cs

/-- Signed integer interpretation; no whitespace, prefix or separator accepted. -/
def readInteger (b : Nat) (cs : Bytes) : Option Int :=
  match cs with
  | 45 :: rest => (readUnsigned b rest).map (fun n => -(n : Int))
  | 43 :: rest => (readUnsigned b rest).map Int.ofNat
  | _ => (readUnsigned b cs).map Int.ofNat

/-- A byte-string observation used in diagnostic output. -/
def showBytes (bs : Bytes) : String :=
  String.ofList (bs.map Char.ofNat)

/-- The supported integer conversions, including the uppercase hexadecimal alias. -/
def integerConversions : List Nat := [cd, ci, cu, cx, cX, co]

/-- A mathematical radix selected independently from the implementation helper. -/
def integerRadix (c : Nat) : Nat :=
  if c = cx ∨ c = cX then 16 else if c = co then 8 else 10

/-- Successful results are compared as bytes; errors remain observable. -/
def outputEq (a b : Result Bytes) : Bool := decide (a = b)

end JuliaLean.Proofs.Search.printf
