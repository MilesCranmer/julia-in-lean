import JuliaLean.base.div
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.div.ExtendedContracts

open JuliaLean JuliaLean.base.div JuliaLean.Registry
open JuliaLean.Reasonable (ReasonableFl)
open JuliaLean.base.float (RoundingMode)

private def QuotientAt {A E : Type} (div : A → A → Except E A)
    (rem : A → A → RoundingMode → Except E A) (sub : A → A → Except E A)
    (round : A → Except E A) (x y : A) (r : RoundingMode) : Prop :=
  let res := div_AbstractFloatM div rem sub round x y r
  (∀ e, div x y = .error e → res = .error e) ∧
  (∀ q e, div x y = .ok q → rem x y r = .error e → res = .error e) ∧
  (∀ q m e, div x y = .ok q → rem x y r = .ok m → div m y = .error e → res = .error e) ∧
  (∀ q m c, div x y = .ok q → rem x y r = .ok m → div m y = .ok c →
    (∀ e, sub q c = .error e → res = .error e) ∧
    (∀ d, sub q c = .ok d → res = round d))

def GenericQuotientEffects : Prop := ∀ {A E : Type} (div : A → A → Except E A) rem sub round x y r,
  QuotientAt div rem sub round x y r

def GenericQuotientEffectsReasonable : Prop := ∀ {f : Promotion.Fmt} {E : Type}
    (div : Promotion.Fl f → Promotion.Fl f → Except E (Promotion.Fl f)) rem sub round x y r,
  ReasonableFl x → ReasonableFl y → QuotientAt div rem sub round x y r

theorem genericQuotientEffects_proven : GenericQuotientEffects := by
  intro A E div rem sub round x y r
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e h; simp [div_AbstractFloatM, h, bind, Except.bind]
  · intro q e h1 h2; simp [div_AbstractFloatM, h1, h2, bind, Except.bind]
  · intro q m e h1 h2 h3; simp [div_AbstractFloatM, h1, h2, h3, bind, Except.bind]
  · intro q m c h1 h2 h3
    constructor
    · intro e h4; simp [div_AbstractFloatM, h1, h2, h3, h4, bind, Except.bind]
    · intro d h4; simp [div_AbstractFloatM, h1, h2, h3, h4, bind, Except.bind]

theorem genericQuotientEffects_weaken : GenericQuotientEffects → GenericQuotientEffectsReasonable := by
  intro h f E div rem sub round x y r _ _
  exact h div rem sub round x y r

theorem genericQuotientEffects_reasonable : GenericQuotientEffectsReasonable :=
  genericQuotientEffects_weaken genericQuotientEffects_proven

private def RemainderAt {A E : Type} (mod : A → A → Except E A)
    (isnan iszero : A → Except E Bool) (lt gt : A → A → Except E Bool)
    (floatmax abs : A → Except E A) (two : A) (mul div : A → A → Except E A)
    (neg : A → Except E A) (signbit : A → Except E Bool) (up : Bool) (x y : A) : Prop :=
  let res := rem_AbstractFloat_TiesM mod isnan iszero lt gt floatmax abs two mul div neg signbit up x y
  (∀ e, mod x y = .error e → res = .error e) ∧
  (∀ r e, mod x y = .ok r → isnan r = .error e → res = .error e) ∧
  (∀ r, mod x y = .ok r → isnan r = .ok true → res = .ok r) ∧
  (∀ r, mod x y = .ok r → isnan r = .ok false → iszero r = .ok true →
    (up = true → ∀ z, neg y = .ok z → res = mod x z) ∧
    (up = false → ∀ sx sy, signbit x = .ok sx → signbit y = .ok sy → sx ≠ sy → res = .ok r))

def GenericRemainderEffects : Prop := ∀ {A E : Type} (mod : A → A → Except E A)
    nan zero lt gt max abs two mul div neg sign up x y,
  RemainderAt mod nan zero lt gt max abs two mul div neg sign up x y

def GenericRemainderEffectsReasonable : Prop := ∀ {f : Promotion.Fmt} {E : Type}
    (mod : Promotion.Fl f → Promotion.Fl f → Except E (Promotion.Fl f))
    nan zero lt gt max abs two mul div neg sign up x y,
  ReasonableFl x → ReasonableFl y → RemainderAt mod nan zero lt gt max abs two mul div neg sign up x y

theorem genericRemainderEffects_proven : GenericRemainderEffects := by
  intro A E mod nan zero lt gt max abs two mul div neg sign up x y
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he; simp [rem_AbstractFloat_TiesM, he, bind, Except.bind]
  · intro r e hm he; simp [rem_AbstractFloat_TiesM, hm, he, bind, Except.bind]
  · intro r hm hn; simp [rem_AbstractFloat_TiesM, hm, hn, bind, Except.bind, pure, Except.pure]
  · intro r hm hn hz
    constructor
    · intro hu z hneg
      simp [rem_AbstractFloat_TiesM, hm, hn, hz, hu, hneg, bind, Except.bind]
    · intro hu sx sy h1 h2 hne
      simp [rem_AbstractFloat_TiesM, hm, hn, hz, hu, h1, h2, hne, bind, Except.bind, pure, Except.pure]

theorem genericRemainderEffects_weaken : GenericRemainderEffects → GenericRemainderEffectsReasonable := by
  intro h f E mod nan zero lt gt max abs two mul div neg sign up x y _ _
  exact h mod nan zero lt gt max abs two mul div neg sign up x y

theorem genericRemainderEffects_reasonable : GenericRemainderEffectsReasonable :=
  genericRemainderEffects_weaken genericRemainderEffects_proven

def entries : List Entry := [
  { id := "div-abstractfloat-quotient-first-error", juliaFile := "base/div.jl",
    juliaFns := ["div(::AbstractFloat, ::AbstractFloat, ::RoundingMode)"], source := "base/div.jl:480",
    statement := "The first overloaded division, remainder, correction division, or subtraction error propagates before subsequent operations, and the final rounding result is preserved.",
    status := .proven, prop := ``GenericQuotientEffects, thm := some ``genericQuotientEffects_proven,
    rprop := some ``GenericQuotientEffectsReasonable, rstatus := .proven,
    rweaken := some ``genericQuotientEffects_weaken, rthm := some ``genericQuotientEffects_reasonable },
  { id := "div-abstractfloat-nearest-remainder-short-circuit", juliaFile := "base/div.jl",
    juliaFns := ["rem(::AbstractFloat, ::AbstractFloat, ::Union{RoundNearestTiesAway,RoundNearestTiesUp})"],
    source := "base/div.jl:139-149",
    statement := "Remainder and NaN classification errors propagate, NaN returns unchanged, and zero remainders select the sign or ties-up branch without magnitude comparison.",
    status := .proven, prop := ``GenericRemainderEffects, thm := some ``genericRemainderEffects_proven,
    rprop := some ``GenericRemainderEffectsReasonable, rstatus := .proven,
    rweaken := some ``genericRemainderEffects_weaken, rthm := some ``genericRemainderEffects_reasonable }
]

end JuliaLean.Proofs.base.div.ExtendedContracts
