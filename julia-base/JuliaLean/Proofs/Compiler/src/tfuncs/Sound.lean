import JuliaLean.Proofs.Compiler.src.tfuncs.Common

/-!
Soundness of `builtin_tfunction` and `tuple_tfunc` for three calls that were wrong at the old
pin `f755f49` and are fixed at `fde6b21`: `<:` with a left side that may be `Union{}`,
`getfield` with a `Vararg` flag, and `tuple` with a `Vararg{Type{T}}` argument.

The full soundness statements stay open. They need the soundness of the subtyping model, whose
`while` loops are `partial` and so opaque to the kernel. Each fix has its own proven statement
here.
-/

namespace JuliaLean.Proofs.Compiler.Tfuncs

open JuliaLean.Compiler JuliaLean.C JuliaLean.Proofs.Compiler.Lattice

set_option maxRecDepth 100000

/-! ## `<:` with a left side that may be `Union{}` -/

/-- Soundness of `builtin_tfunction(<:, ...)` on `typeinf_lattice`. Open in Lean (see the module
comment). -/
def SubtypeTfuncSound : Prop := TfuncSound typeinfLattice "<:"

/-- `subtype_tfunc(a, b)` (`Compiler/src/tfuncs.jl:1008-1022`) answers `Const(false)` only when
the type of `a` does not intersect `Core.TypeofBottom`, so only when `a` cannot be `Union{}`,
which is a subtype of every `b`. -/
def SubtypeFalseExcludesBottom : Prop :=
  ∀ n E a b, Returns (subtypeTfunc n E a b) fun r => r = constBool false →
    ∃ t s₁ s₂ s₃ s₄, (widenconst n E a).run s₁ = .ok (t, s₂) ∧
      (hasintersect n E t typeofbottomType).run s₃ = .ok (false, s₄)

theorem pure_run_inv {α : Type} {x r : α} {s s' : Nat}
    (h : (pure x : CM α).run s = .ok (r, s')) : x = r := by
  cases h; rfl

theorem subtypeFalseExcludesBottom_proven : SubtypeFalseExcludesBottom := by
  intro n E a b s r s' h hr
  subst hr
  unfold subtypeTfunc at h
  obtain ⟨⟨a', ea, _, _⟩, s₁, -, h⟩ := run_bind_inv h
  obtain ⟨⟨b', eb, _, _⟩, s₂, -, h⟩ := run_bind_inv h
  have hb : ∀ {s : Nat}, (pure (LElt.ty boolTy) : CM LElt).run s ≠ .ok (constBool false, s') := by
    intro s h; cases h
  dsimp only at h
  split at h
  · split at h
    · obtain ⟨_, _, hj, -⟩ := run_bind_inv h; cases hj
    · obtain ⟨c, s₃, -, h⟩ := run_bind_inv h
      cases c
      · simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨d, s₄, -, h⟩ := run_bind_inv h
        split at h
        · obtain ⟨t, s₅, ht, h⟩ := run_bind_inv h
          obtain ⟨i, s₆, hi, h⟩ := run_bind_inv h
          cases i
          · exact ⟨t, _, _, _, _, ht, hi⟩
          · exact absurd h hb
        · exact absurd h hb
      · simp only [ite_true] at h
        split at h
        · have := pure_run_inv h; cases this
        · exact absurd h hb
  · exact absurd h hb

/-! ## `getfield` with a trailing `Vararg` -/

/-- Soundness of `builtin_tfunction(getfield, ...)` on `typeinf_lattice`. Open in Lean (see the
module comment). -/
def GetfieldTfuncSound : Prop := TfuncSound typeinfLattice "getfield"

def tupInt : Val := .datatype tupleName [longType]

/-- `[Tuple{Int64}, Const(1), Const(false), Vararg{Bool}]`. -/
def getfieldVaArgs : List LElt :=
  [.ty tupInt, .const (.long 1), .const (boolVal false), .ty (.vararg (some boolTy) none)]

/-- `getfield(x, name, a, b...)` with a trailing `Vararg` (`Compiler/src/tfuncs.jl:1178-1184`):
`builtin_tfunction` pads it to the 4-argument call, and `getfield_tfunc` gives that call the
answer of the 3-argument call, because the `Vararg` may be empty and `a` is then the boundscheck
flag. So a `Bool` flag `a` does not make the call `Union{}`. -/
def GetfieldVarargFlag : Prop :=
  ∀ n T L s00 name a va N s,
    (getfieldTfunc n T L [s00, name, a, .ty (.vararg va N)]).run s =
      (getfieldTfunc n T L [s00, name, a]).run s ∧
    (∀ s₁ s₂ t, a.isVarargElt = false → (widenconst n T.E a).run s = .ok (t, s₁) →
      (JuliaLean.Compiler.orM (hasintersect n T.E t symbolType)
        (hasintersect n T.E t boolTy)).run s₁ = .ok (true, s₂) →
      (getfieldTfunc n T L [s00, name, a, .ty (.vararg va N)]).run s =
        (getfieldTfuncL n T L s00 name false).run s₂)

theorem getfieldVarargFlag_proven : GetfieldVarargFlag := by
  intro n T L s00 name a va N s
  have h1 : (getfieldTfunc n T L [s00, name, a, .ty (.vararg va N)]).run s =
      (getfieldTfunc n T L [s00, name, a]).run s := by
    simp only [getfieldTfunc, LElt.isVarargElt, Val.isVararg, ite_true, bind_pure]
  refine ⟨h1, fun s₁ s₂ t hv hw ho => ?_⟩
  rw [h1]
  simp only [getfieldTfunc, hv, Bool.not_false, ite_true]
  rw [StateT.run_bind, hw]
  dsimp only [bind, Except.bind]
  refine (stbind_run_ok ho).trans ?_; rfl

/-! ## `tuple` with a `Vararg{Type{T}}` argument -/

/-- The parameters `tuple_tfunc` builds are types that tuple values can have: no parameter is a
`Type{T}` (or `TypeEgal{T}`), bare or as the element type of a trailing `Vararg`. No value's
type is `Type{T}`, so a tuple type with such a parameter has no instances; the source comment says
these parameters must be turned into valid ones (`Compiler/src/tfuncs.jl:2348-2352`). -/
def TupleParamsHaveInstances : Prop :=
  ∀ n E L argtypes, Returns (tupleTfuncParams n E L argtypes) fun r =>
    ∀ ps anyinfo argtypes', r = some (ps, anyinfo, argtypes') →
      ps.all (fun p => !isType (unwrapva p)) = true

/-- The element type of a bare or `Vararg` argument that is `Type{P}` or `TypeEgal{P}` for a type
`P` becomes a parameter that is not itself such a type: `typeof(P)` for `TypeEgal{P}` and for
`Type{Union{}}`, and `Type` for any other `Type{P}` (`Compiler/src/tfuncs.jl:2353-2365`). An
element type that is none of these, not a kind, and does not intersect `Type`, is kept. -/
def TupleParamOfType : Prop :=
  ∀ n E s,
    (∀ P, P.isType = true → ∃ p, (tupleTfuncParam n E (.typeegal P)).run s = .ok (some p, s) ∧
      p = typeOf P ∧ isType p = false) ∧
    (∀ P, ∃ p, (tupleTfuncParam n E (.typeeq P)).run s = .ok (some p, s) ∧
      p = (if P == .bottom then typeofbottomType else typeTypeVal) ∧ isType p = false) ∧
    (∀ x s₁, isType x = false → iskindtype x = false →
      (hasintersect n E x typeTypeVal).run s = .ok (false, s₁) →
      (tupleTfuncParam n E x).run s = .ok (if x == .bottom then none else some x, s₁))

theorem isType_of_isKind (t : Val) (h : isKind t = true) : isType t = false := by
  cases t <;> first | rfl | exact absurd h (by decide) | exact absurd h Bool.false_ne_true

theorem isType_typeOf_type (P : Val) (h : P.isType = true) : isType (typeOf P) = false := by
  cases P <;> first | rfl | exact isType_of_isKind _ (by simpa [Val.isType] using h)

theorem tupleParamOfType_proven : TupleParamOfType := by
  intro n E s
  refine ⟨fun P hP => ⟨_, rfl, rfl, isType_typeOf_type P hP⟩, fun P => ?_, fun x s₁ h1 h2 h3 => ?_⟩
  · refine ⟨_, rfl, ?_, ?_⟩
    · cases hb : P == .bottom
      · simp
      · cases P <;> first | rfl | (simp [BEq.beq, Val.beq] at hb)
    · split
      · rename_i hb
        cases P <;> first | rfl | (simp [BEq.beq, Val.beq] at hb)
      · rfl
  · have ha : isTypeEgal x = false ∧ isTypeEq x = false := by
      unfold isType at h1; simp at h1; exact ⟨by simp [h1], by simp [h1]⟩
    simp only [tupleTfuncParam, ha.1, ha.2, h2, Bool.false_eq_true, ite_false]
    rw [run_bind_ok h3]
    cases x == .bottom <;> rfl

end JuliaLean.Proofs.Compiler.Tfuncs
