import JuliaLean.Core
import JuliaLean.Registry.Types
import JuliaLean.Reasonable
import JuliaLean.base.strings.util
import JuliaLean.Proofs.base.strings.string.length

namespace JuliaLean.Strings

open JuliaLean.Registry
open JuliaLean.Reasonable

def ReverseCharsReasonable : Prop :=
  ∀ s : JStr, ReasonableInt (s.bytes.length : Int) → chars (reverse s) = (chars s).reverse

theorem ReverseCharsReasonable_weaken : ReverseChars → ReverseCharsReasonable :=
  fun h s _ => h s

theorem ReverseCharsReasonable_refuted : ¬ ReverseCharsReasonable := by
  intro h
  have := h str82E2 (by decide)
  revert this
  decide

/-- Registry entries of this area. -/
def entries : List Entry := [
  { id := "strings-reverse-malformed"
    juliaFile := "base/strings/stringview.jl"
    juliaFns := ["reverse(::String)"]
    statement := "collect(reverse(s)) == reverse(collect(s)) for every byte string s."
    source := "base/strings/stringview.jl:34: \"this function reverses the codepoints in a string\""
    status := .refuted
    prop := ``ReverseChars
    thm := some ``reverseChars_refuted
    rprop := some ``ReverseCharsReasonable
    rweaken := some ``ReverseCharsReasonable_weaken
    rstatus := .refuted
    rthm := some ``ReverseCharsReasonable_refuted
    issue := "none found (queries: reverse invalid UTF-8, reverse malformed char, reverse string invalid)"
    notes := "s = \"\\x82\\xe2\": collect(s) == ['\\x82', '\\xe2'] but reverse(s) has bytes e2 82, which decode as the single character '\\xe2\\x82'. Reversing the bytes of malformed characters can merge them." }
]

end JuliaLean.Strings
