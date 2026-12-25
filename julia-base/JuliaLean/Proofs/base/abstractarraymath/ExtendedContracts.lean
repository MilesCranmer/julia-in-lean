import JuliaLean.base.abstractarraymath
import JuliaLean.Registry.Types
import JuliaLean.Reasonable.Array

namespace JuliaLean.Proofs.base.abstractarraymath.ExtendedContracts

open JuliaLean.base.abstractarraymath JuliaLean.Registry
open JuliaLean.base.array (MutableMemory Error)
open JuliaLean.Reasonable (ReasonableArray ReasonableInt axesTotalLength)

private def shapePass (dims : List Int) (inner outer : Option (CountArg Int Unit)) :
    JuliaLean.base.array.MutationM Unit (List Int) :=
  let decode := fun c : Option (CountArg Int Unit) => c.bind fun
    | .tuple ds => some ds
    | .integer d => some [d]
    | .iterable () => none
  match JuliaLean.Multidim.repeatSize dims (decode inner) (decode outer) with
  | .ok sz => pure sz
  | .error _ => throw (Error.argument "invalid repeat counts or dimensions")

private def RepeatAt (dims counts : List Int) (mem : MutableMemory Unit) : Prop :=
  let run := (repeatPositional shapePass dims counts).run.run mem
  (∀ out, run.1 = .ok out → out.length = max dims.length counts.length) ∧
  (∀ count ∈ counts, count < 0 → ∃ e, run.1 = .error e) ∧
  run.2 = mem

def PositionalRepeat : Prop := ∀ dims counts mem, RepeatAt dims counts mem
def PositionalRepeatReasonable : Prop := ∀ (dims counts : List Int) mem,
  let axes := dims.map fun d => (1, d)
  ReasonableArray axes (axesTotalLength axes) → (∀ k ∈ counts, ReasonableInt k) → RepeatAt dims counts mem

private theorem pad_length (xs : List Int) (n : Nat) (h : xs.length ≤ n) :
    (JuliaLean.Multidim.padOnes xs n).length = n := by
  simp [JuliaLean.Multidim.padOnes]
  omega

private theorem length_mapM {A B E : Type} (f : A → Except E B) (xs : List A) (ys : List B)
    (h : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases Except.ok.inj h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hf : f x with
    | error e => simp [hf, bind, Except.bind] at h
    | ok v =>
      cases ht : xs.mapM f with
      | error e => simp [hf, ht, bind, Except.bind] at h
      | ok tail =>
        simp [hf, ht, bind, Except.bind, pure, Except.pure] at h
        rw [← h]
        simp [ih tail ht]

theorem positionalRepeat_proven : PositionalRepeat := by
  intro dims counts mem
  let n := max dims.length counts.length
  let result := ((JuliaLean.Multidim.padOnes dims n).zip
    (JuliaLean.Multidim.padOnes counts n)).mapM (fun p => JuliaLean.Multidim.checkedMul p.1 p.2)
  have hcheck : JuliaLean.Multidim.repeatCheck dims.length none (some counts) =
      if counts.any (· < 0) then .error .argumentError else .ok () := by
    unfold JuliaLean.Multidim.repeatCheck
    by_cases h : counts.any (· < 0) = true
    · simp [h, bind, Except.bind] <;> rfl
    · simp [h, bind, Except.bind, pure, Except.pure]
  have hz : max 0 counts.length = counts.length := Nat.max_eq_right (Nat.zero_le _)
  have hsize : JuliaLean.Multidim.repeatSize dims none (some counts) =
      if counts.any (· < 0) then .error .argumentError else result := by
    unfold JuliaLean.Multidim.repeatSize
    rw [hcheck]
    by_cases h : counts.any (· < 0) = true
    · simp [h, bind, Except.bind]
    · simp [h, hz, bind, Except.bind, pure, Except.pure, result, n]
  unfold RepeatAt repeatPositional shapePass
  have hrun : (match JuliaLean.Multidim.repeatSize dims none (some counts) with
      | .ok sz => (pure sz : JuliaLean.base.array.MutationM Unit (List Int))
      | .error _ => throw (Error.argument "invalid repeat counts or dimensions")).run.run mem =
      (match JuliaLean.Multidim.repeatSize dims none (some counts) with
       | .ok sz => Except.ok sz
       | .error _ => Except.error (Error.argument "invalid repeat counts or dimensions"), mem) := by
    cases JuliaLean.Multidim.repeatSize dims none (some counts) <;> rfl
  change (∀ out : List Int, _ = Except.ok out → out.length = n) ∧ _ ∧ _
  simp only [Option.bind]
  rw [hrun, hsize]
  by_cases h : counts.any (· < 0) = true
  · simp [h]
  · have hnone (k : Int) (hk : k ∈ counts) : ¬ k < 0 := by
      intro hl
      exact h (List.any_eq_true.mpr ⟨k, hk, by simp [hl]⟩)
    simp only [h, ite_false]
    cases hm : result with
    | error e => simp
    | ok out =>
      have hl := length_mapM (fun p : Int × Int => JuliaLean.Multidim.checkedMul p.1 p.2) _ out hm
      change out.length = ((JuliaLean.Multidim.padOnes dims n).zip
        (JuliaLean.Multidim.padOnes counts n)).length at hl
      rw [List.length_zip, pad_length dims n (Nat.le_max_left ..),
        pad_length counts n (Nat.le_max_right ..), Nat.min_self] at hl
      refine ⟨?_, fun k hk hn => (hnone k hk hn).elim, True.intro⟩
      intro candidate hc
      cases Except.ok.inj hc
      exact hl

theorem positionalRepeat_weaken : PositionalRepeat → PositionalRepeatReasonable := by
  intro h dims counts mem axes _ _
  exact h dims counts mem

theorem positionalRepeat_reasonable : PositionalRepeatReasonable := positionalRepeat_weaken positionalRepeat_proven

def entries : List Entry := [
  { id := "abstractarraymath-positional-repeat-outer-rank", juliaFile := "base/abstractarraymath.jl",
    juliaFns := ["repeat(::AbstractArray, counts...)"], source := "base/abstractarraymath.jl:445-447,482-557",
    statement := "Positional repetitions set outer counts. When shape computation succeeds, the rank is the greater of the source rank and count arity; a negative count is rejected.",
    status := .proven, prop := ``PositionalRepeat, thm := some ``positionalRepeat_proven,
    rprop := some ``PositionalRepeatReasonable, rstatus := .proven,
    rweaken := some ``positionalRepeat_weaken, rthm := some ``positionalRepeat_reasonable }
]

end JuliaLean.Proofs.base.abstractarraymath.ExtendedContracts
