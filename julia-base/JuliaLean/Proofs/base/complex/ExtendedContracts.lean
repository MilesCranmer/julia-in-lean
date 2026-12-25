import JuliaLean.Proofs.base.complex.types_predicates_io
import JuliaLean.Proofs.base.complex.powers
import JuliaLean.Proofs.base.int
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.complex.ExtendedContracts

open JuliaLean JuliaLean.base.complex JuliaLean.Float JuliaLean.Registry
open JuliaLean.Reasonable (ReasonableF64 ReasonableInt)
open JuliaLean.Proofs.base.int (wrapInt_add_left wrapInt_add_right)

private def ShowAt (z : ComplexF64) (compact signed floating : Bool) : Prop :=
  let s := show_Complex show_F64 compact signed floating F64.isfinite z
  let op := if F64.signbit z.im && !F64.isnan z.im then "-" else "+"
  let spaces := if compact then op else " " ++ op ++ " "
  let factor := if signed || (floating && (!F64.isnan z.im && !F64.isinf z.im)) then "im" else "*im"
  s = show_F64 z.re ++ spaces ++ show_F64 (F64.abs z.im) ++ factor

def ShowComplex : Prop := ∀ z compact signed floating, ShowAt z compact signed floating

def ShowComplexReasonable : Prop := ∀ (z : ComplexF64) compact signed floating,
  ReasonableF64 z.re → ReasonableF64 z.im → ShowAt z compact signed floating

theorem showComplex_proven : ShowComplex := by
  intro z c s f
  obtain ⟨_, _, _, _, _, h, _⟩ := flipsignBswapIO_proven
  have hs := (h z c s f).1
  unfold ShowAt
  cases c <;> cases s <;> cases f <;>
    by_cases neg : (F64.signbit z.im && !F64.isnan z.im) = true <;>
      by_cases fin : ((!F64.isnan z.im) && !F64.isinf z.im) = true <;>
        simpa [neg, fin, String.append_assoc] using hs

theorem showComplex_weaken : ShowComplex → ShowComplexReasonable := fun h z c s f _ _ => h z c s f

theorem showComplex_reasonable : ShowComplexReasonable := showComplex_weaken showComplex_proven

private def PowerZeroAt (tr : F64Transcendentals) (z : ComplexF64) (sr si : Bool) : Prop :=
  ∃ r,
    _cpow (f64Ops tr) floatArg_F64 inv_ComplexF64 (.complex z) (.complex ⟨F64.zero sr, F64.zero si⟩) = .ok r ∧
    r.re = F64.one ∧ F64.iszero r.im = true ∧ F64.signbit r.im = (sr != F64.signbit z.im)

def PowerZero : Prop := ∀ tr z sr si, PowerZeroAt tr z sr si

def PowerZeroReasonable : Prop := ∀ tr (z : ComplexF64) sr si,
  ReasonableF64 z.re → ReasonableF64 z.im → PowerZeroAt tr z sr si

theorem powerZero_proven : PowerZero := fun tr z sr si => (powBoolAndZero_proven tr).2.2.1 z sr si

theorem powerZero_weaken : PowerZero → PowerZeroReasonable := fun h tr z sr si _ _ => h tr z sr si

theorem powerZero_reasonable : PowerZeroReasonable := powerZero_weaken powerZero_proven

private def MulsubAt {t : IntTy} (a b c : JInt t) : Prop :=
  (_mulsub_generic (fun x y z => (x, y, z)) Models1Group19.mulsubInt a b c).val =
    wrapInt t (a.val * b.val - c.val)

def MulsubValue : Prop := ∀ {t : IntTy} (a b c : JInt t), MulsubAt a b c

def MulsubValueReasonable : Prop := ∀ {t : IntTy} (a b c : JInt t),
  ReasonableInt a.val → ReasonableInt b.val → ReasonableInt c.val → MulsubAt a b c

theorem mulsubValue_proven : MulsubValue := by
  intro t a b c
  change wrapInt t (wrapInt t (a.val * b.val) + wrapInt t (-c.val)) = _
  rw [wrapInt_add_left, wrapInt_add_right, Int.sub_eq_add_neg]

theorem mulsubValue_weaken : MulsubValue → MulsubValueReasonable := by
  intro h t a b c _ _ _
  exact h a b c

theorem mulsubValue_reasonable : MulsubValueReasonable := mulsubValue_weaken mulsubValue_proven

open JuliaLean.C (CM Ops Types Val)

private theorem runStateBind {A B : Type} (m : CM A) (f : A → CM B) (s : Nat) :
    (StateT.bind m f).run s = match m.run s with
      | .error e => .error e
      | .ok (a, next) => (f a).run next := by
  simp only [StateT.run, StateT.bind, Bind.bind, Except.bind]
  cases m s with
  | error e => rfl
  | ok pair => cases pair; rfl
private def TypeEffectsAt (budget : Nat) (types : Types) (ops : Ops)
    (p : Val → Val → CM Val) (w b : Val → CM Val) (t s : Val) (state : Nat) : Prop :=
  (∀ msg, (p t s).run state = .error msg →
    (promoteComplexRealType budget types ops p t s).run state = .error msg) ∧
  (∀ msg, (w t).run state = .error msg →
    (widenComplexRuntimeType budget types ops w t).run state = .error msg) ∧
  (∀ msg, (b t).run state = .error msg →
    (bigComplexRuntimeType budget types ops b t).run state = .error msg) ∧
  (∀ component next msg, (applyComplexType budget types ops component).run next = .error msg →
    ((p t s).run state = .ok (component, next) →
      (promoteComplexRealType budget types ops p t s).run state = .error msg) ∧
    ((w t).run state = .ok (component, next) →
      (widenComplexRuntimeType budget types ops w t).run state = .error msg) ∧
    ((b t).run state = .ok (component, next) →
      (bigComplexRuntimeType budget types ops b t).run state = .error msg))

def ComplexTypeApplication : Prop := ∀ n ts ops p w b t s state, TypeEffectsAt n ts ops p w b t s state

def ComplexTypeApplicationReasonable : Prop := ∀ (n : Nat) ts ops p w b t s (state : Nat),
  ReasonableInt n → ReasonableInt state → TypeEffectsAt n ts ops p w b t s state

theorem complexTypeApplication_proven : ComplexTypeApplication := by
  intro n ts ops p w b t s state
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e h; simp only [promoteComplexRealType, Bind.bind, runStateBind, h]
  · intro e h; simp only [widenComplexRuntimeType, Bind.bind, runStateBind, h]
  · intro e h; simp only [bigComplexRuntimeType, Bind.bind, runStateBind, h]
  · intro component next e ha
    refine ⟨?_, ?_, ?_⟩
    · intro h; simp only [promoteComplexRealType, Bind.bind, runStateBind, h, ha]
    · intro h; simp only [widenComplexRuntimeType, Bind.bind, runStateBind, h, ha]
    · intro h; simp only [bigComplexRuntimeType, Bind.bind, runStateBind, h, ha]

theorem complexTypeApplication_weaken : ComplexTypeApplication → ComplexTypeApplicationReasonable :=
  fun h n ts o p w b t s st _ _ => h n ts o p w b t s st

theorem complexTypeApplication_reasonable : ComplexTypeApplicationReasonable :=
  complexTypeApplication_weaken complexTypeApplication_proven

private def MixedPowerAt {A R : Type} (n : Nat) (ts : Types) (ops : Ops)
    (promote : Val → Val → CM Val) (real : Val → A → CM R)
    (complex : Val → Complex A → CM R) (pow : R → R → CM R)
    (t s : Val) (z : Complex A) (x : A) (state : Nat) : Prop :=
  ∀ common next msg,
    (promote t s).run state = .ok (common, next) →
    (applyComplexType n ts ops common).run next = .error msg →
    (powerComplexRealRuntime n ts ops promote complex real pow t s z x).run state = .error msg ∧
      (∀ first, (real common x).run next = .error first →
        (powerRealComplexRuntime n ts ops promote real complex pow t s x z).run state = .error first)

def MixedPowerOrder : Prop := ∀ {A R : Type} n ts ops p (r : Val → A → CM R) c f t s z x state,
  MixedPowerAt n ts ops p r c f t s z x state

def MixedPowerOrderReasonable : Prop := ∀ {A R : Type} (n : Nat) ts ops p
    (r : Val → A → CM R) c f t s z x (state : Nat),
  ReasonableInt n → ReasonableInt state → MixedPowerAt n ts ops p r c f t s z x state

theorem mixedPowerOrder_proven : MixedPowerOrder := by
  intro A R n ts ops p real c f t s z x state common next e hp ha
  constructor
  · simp only [powerComplexRealRuntime, Bind.bind, runStateBind, hp, ha]
  · intro e hr; simp only [powerRealComplexRuntime, Bind.bind, runStateBind, hp, hr]

theorem mixedPowerOrder_weaken : MixedPowerOrder → MixedPowerOrderReasonable := by
  intro h A R n ts o p r c f t s z x st _ _
  exact h n ts o p r c f t s z x st

theorem mixedPowerOrder_reasonable : MixedPowerOrderReasonable :=
  mixedPowerOrder_weaken mixedPowerOrder_proven

def entries : List Entry := [
  { id := "complex-show-signed-separators-and-imaginary-unit", juliaFile := "base/complex.jl",
    juliaFns := ["show(::IO, ::Complex)"], source := "base/complex.jl:199-218",
    statement := "Complex rendering emits the real part, the separator with the imaginary sign, the unsigned imaginary text, and the correct imaginary-unit suffix.",
    status := .proven, prop := ``ShowComplex, thm := some ``showComplex_proven,
    rprop := some ``ShowComplexReasonable, rstatus := .proven,
    rweaken := some ``showComplex_weaken, rthm := some ``showComplex_reasonable },
  { id := "complex-cpow-zero-exponent-signed-result", juliaFile := "base/complex.jl",
    juliaFns := ["_cpow"], source := "base/complex.jl:792-805",
    statement := "For binary64 complex arguments, a zero exponent returns real one and a zero imaginary part with the source's sign rule.",
    status := .proven, prop := ``PowerZero, thm := some ``powerZero_proven,
    rprop := some ``PowerZeroReasonable, rstatus := .proven,
    rweaken := some ``powerZero_weaken, rthm := some ``powerZero_reasonable },
  { id := "complex-mulsub-native-residue", juliaFile := "base/complex.jl",
    juliaFns := ["_mulsub"], source := "base/complex.jl:303-304",
    statement := "With matching native integer operands, the multiplication-subtraction residue is the wrapped exact result.",
    status := .proven, prop := ``MulsubValue, thm := some ``mulsubValue_proven,
    rprop := some ``MulsubValueReasonable, rstatus := .proven,
    rweaken := some ``mulsubValue_weaken, rthm := some ``mulsubValue_reasonable },
  { id := "complex-type-application-propagates-failure", juliaFile := "base/complex.jl",
    juliaFns := ["promote_rule(::Type{Complex{T}}, ::Type{S})", "widen(::Type{Complex{T}})",
      "big(::Type{Complex{T}})"], source := "base/complex.jl:49-54,1132",
    statement := "Complex type construction preserves a component computation error or a subsequent failure to apply the runtime Complex UnionAll.",
    status := .proven, prop := ``ComplexTypeApplication, thm := some ``complexTypeApplication_proven,
    rprop := some ``ComplexTypeApplicationReasonable, rstatus := .proven,
    rweaken := some ``complexTypeApplication_weaken, rthm := some ``complexTypeApplication_reasonable },
  { id := "complex-mixed-power-construction-error-order", juliaFile := "base/complex.jl",
    juliaFns := ["^(::Complex{T}, ::S)", "^(::T, ::Complex{S})"], source := "base/complex.jl:896-903",
    statement := "When promotion succeeds, construction errors are reported in operand order. Applying the Complex type can fail before the exponent conversion, and base conversion can fail before the Complex exponent is constructed.",
    status := .proven, prop := ``MixedPowerOrder, thm := some ``mixedPowerOrder_proven,
    rprop := some ``MixedPowerOrderReasonable, rstatus := .proven,
    rweaken := some ``mixedPowerOrder_weaken, rthm := some ``mixedPowerOrder_reasonable }
]

end JuliaLean.Proofs.base.complex.ExtendedContracts
