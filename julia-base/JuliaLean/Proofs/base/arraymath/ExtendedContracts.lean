import JuliaLean.base.arraymath
import JuliaLean.base.broadcast
import JuliaLean.Registry.Types
import JuliaLean.Reasonable.Array

namespace JuliaLean.Proofs.base.arraymath.ExtendedContracts

open JuliaLean.base.arraymath JuliaLean.Registry
open JuliaLean.Reasonable (ReasonableArray ReasonableInt)

private def VecShape (len : Nat) : List (Int × Int) := [(1, len)]

private def BroadcastAt {A B C : Type} (f : A → B → C) (xs : List A) (ys : List B)
    (x : A) (y : B) : Prop :=
  let check : List A → List B → Result Unit := fun a b =>
    if a.length = b.length then .ok () else .error (.dimensionMismatch "incompatible lengths")
  let zip : (A → B → C) → List A → List B → Result (List C) := fun f a b => .ok (List.zipWith f a b)
  let left : (A → B → C) → A → List B → Result (List C) := fun f a bs => .ok (bs.map (f a))
  let right : (A → B → C) → List A → B → Result (List C) := fun f as b => .ok (as.map fun a => f a b)
  broadcastDefault
      (fun g a b => JuliaLean.base.broadcast.Material.m908
        (fun g (v : A × B) => .ok (g v.1 v.2)) (fun v => .ok v)
        (fun _ => .ok ([] : List Unit)) (fun _ v => .ok [v]) g (a, b))
      f x y = .ok (.inl [f x y]) ∧
  (xs.length ≠ ys.length →
    addAbstractArrays check (broadcastDefault zip) f xs ys = .error (.dimensionMismatch "incompatible lengths") ∧
    subtractAbstractArrays check (broadcastDefault zip) f xs ys = .error (.dimensionMismatch "incompatible lengths")) ∧
  (xs.length = ys.length → ∀ out,
    (addAbstractArrays check (broadcastDefault zip) f xs ys = .ok out ∨
      subtractAbstractArrays check (broadcastDefault zip) f xs ys = .ok out) →
    out.length = xs.length) ∧
  (∀ out, (ldivScalarArray left f x ys = .ok out ∨ mulScalarArray left f x ys = .ok out) →
    out.length = ys.length ∧ ∀ i : Nat, out[i]? = (ys[i]?).map (f x)) ∧
  (∀ out, (divArrayScalar right f xs y = .ok out ∨ mulArrayScalar right f xs y = .ok out) →
    out.length = xs.length ∧ ∀ i : Nat, out[i]? = (xs[i]?).map fun a => f a y)

def ArrayBroadcast : Prop := ∀ {A B C : Type} (f : A → B → C) xs ys x y, BroadcastAt f xs ys x y
def ArrayBroadcastReasonable : Prop := ∀ {A B C : Type} (f : A → B → C) (xs : List A) (ys : List B) x y,
  ReasonableArray (VecShape xs.length) xs.length → ReasonableArray (VecShape ys.length) ys.length →
  BroadcastAt f xs ys x y

theorem arrayBroadcast_proven : ArrayBroadcast := by
  intro A B C f xs ys x y
  unfold BroadcastAt
  refine ⟨rfl, ?_⟩
  constructor
  · intro h
    simp [addAbstractArrays, subtractAbstractArrays, h, bind, Except.bind]
  constructor
  · intro h out hr
    rcases hr with ha | hs
    · simp [addAbstractArrays, broadcastDefault, h, bind, Except.bind] at ha
      simp [← ha, h]
    · simp [subtractAbstractArrays, broadcastDefault, h, bind, Except.bind] at hs
      simp [← hs, h]
  constructor
  · intro out h
    rcases h with h | h <;> cases Except.ok.inj h <;> simp
  · intro out h
    rcases h with h | h <;> cases Except.ok.inj h <;> simp

theorem arrayBroadcast_weaken : ArrayBroadcast → ArrayBroadcastReasonable := by
  intro h A B C f xs ys x y _ _
  exact h f xs ys x y

theorem arrayBroadcast_reasonable : ArrayBroadcastReasonable := arrayBroadcast_weaken arrayBroadcast_proven

private def ReverseVectorAt {A : Type} (xs : List A) (dim : I64) : Prop :=
  let reverse := fun (xs : List A) (d : I64) => (if d.val = 1 then .ok xs.reverse else
    .error (.julia (.argumentError "invalid dimension")) : Result (List A))
  (dim.val = 1 → ∃ out, reverseBangVectorTuple reverse xs (dim, ()) = .ok out ∧
    out.reverse = xs ∧ out.length = xs.length) ∧
  (dim.val ≠ 1 → reverseBangVectorTuple reverse xs (dim, ()) =
    .error (.julia (.argumentError "invalid dimension")))

def ReverseVectorDimension : Prop := ∀ {A : Type} (xs : List A) dim, ReverseVectorAt xs dim
def ReverseVectorDimensionReasonable : Prop := ∀ {A : Type} (xs : List A) (dim : I64),
  ReasonableArray (VecShape xs.length) xs.length → ReasonableInt dim.val → ReverseVectorAt xs dim

theorem reverseVectorDimension_proven : ReverseVectorDimension := by
  intro A xs dim
  constructor
  · intro hd
    exact ⟨xs.reverse, by simp [reverseBangVectorTuple, hd], by simp, by simp⟩
  · intro hd
    simp [reverseBangVectorTuple, hd]

theorem reverseVectorDimension_weaken : ReverseVectorDimension → ReverseVectorDimensionReasonable := by
  intro h A xs dim _ _
  exact h xs dim

theorem reverseVectorDimension_reasonable : ReverseVectorDimensionReasonable :=
  reverseVectorDimension_weaken reverseVectorDimension_proven

def entries : List Entry := [
  { id := "arraymath-elementwise-vector-length-and-order", juliaFile := "base/arraymath.jl",
    juliaFns := ["_broadcast_preserving_zero_d", "+", "-", "*", "/", "\\"],
    source := "base/arraymath.jl:5-7,35-40,52-59",
    statement := "For vectors, elementwise binary arithmetic rejects unequal lengths, while scalar arithmetic preserves length, element order, and operand side.",
    status := .proven, prop := ``ArrayBroadcast, thm := some ``arrayBroadcast_proven,
    rprop := some ``ArrayBroadcastReasonable, rstatus := .proven,
    rweaken := some ``arrayBroadcast_weaken, rthm := some ``arrayBroadcast_reasonable },
  { id := "arraymath-vector-singleton-reverse-permutation", juliaFile := "base/arraymath.jl",
    juliaFns := ["_reverse!(::AbstractVector, ::Tuple{Int})"], source := "base/arraymath.jl:133",
    statement := "The singleton dimension overload reverses a vector exactly once for dimension one and rejects other dimensions.",
    status := .proven, prop := ``ReverseVectorDimension, thm := some ``reverseVectorDimension_proven,
    rprop := some ``ReverseVectorDimensionReasonable, rstatus := .proven,
    rweaken := some ``reverseVectorDimension_weaken, rthm := some ``reverseVectorDimension_reasonable }
]

end JuliaLean.Proofs.base.arraymath.ExtendedContracts
