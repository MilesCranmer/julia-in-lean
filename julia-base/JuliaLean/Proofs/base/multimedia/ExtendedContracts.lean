import JuliaLean.base.multimedia
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.multimedia.ExtendedContracts

open JuliaLean.base.multimedia JuliaLean.Registry
open JuliaLean.Reasonable (ReasonableInt)

private def TextAt (name : String) : Prop :=
  (name.startsWith "text/" = false → (isTextMime ⟨name⟩ = true ↔ name ∈ textualMIMEs)) ∧
    (name ∈ textualMIMEs → isTextMime ⟨name⟩ = true)
def GeneratedTextMimes : Prop := ∀ name, TextAt name
def GeneratedTextMimesReasonable : Prop := ∀ name : String,
  ReasonableInt name.utf8ByteSize → TextAt name

theorem generatedTextMimes_proven : GeneratedTextMimes := by
  intro name
  constructor
  · intro hn
    simp [isTextMime, hn]
  · intro hm
    simp [isTextMime, hm]

theorem generatedTextMimes_weaken : GeneratedTextMimes → GeneratedTextMimesReasonable :=
  fun h name _ => h name

theorem generatedTextMimes_reasonable : GeneratedTextMimesReasonable :=
  generatedTextMimes_weaken generatedTextMimes_proven

def entries : List Entry := [
  { id := "multimedia-generated-text-mime-classification", juliaFile := "base/multimedia.jl",
    juliaFns := ["istextmime(::MIME{Symbol(mime)})"], source := "base/multimedia.jl:231-237",
    statement := "Outside the text/ family, MIME text classification accepts exactly the explicitly registered types.",
    status := .proven, prop := ``GeneratedTextMimes, thm := some ``generatedTextMimes_proven,
    rprop := some ``GeneratedTextMimesReasonable, rstatus := .proven,
    rweaken := some ``generatedTextMimes_weaken, rthm := some ``generatedTextMimes_reasonable }
]

end JuliaLean.Proofs.base.multimedia.ExtendedContracts
