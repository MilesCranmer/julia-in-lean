import JuliaLean.base.bitarray
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedRotation

open JuliaLean JuliaLean.Reasonable JuliaLean.base.bitarray
open JuliaLean.base.bitarray.Models1Group15 (Ref ObjectM ObjectState readObject liftBit)

private def shiftWords (dest : Nat) (src : Nat) (len shift : I64) : BitMutationM Unit := do
  let copy := Models1Group15.copyChunks
  if shift > int 0 then
    copy dest (shift + int 1) src (int 1) (len - shift)
    copy dest (int 1) src (len - shift + int 1) shift
  else
    let left := -shift
    copy dest (int 1) src (left + int 1) (len - left)
    copy dest (len - left + int 1) src (int 1) left

-- base/bitarray.jl:1426-1442. Header identity determines whether the source must be copied.
private def rotate (clone : Nat → BitMutationM Nat) (dest src : Ref 1) (shift : I64) :
    ObjectM (Ref 1) := do
  let d ← readObject dest
  let b ← readObject src
  if d.len ≠ b.len then throw (.argument "destination and source should be of same size")
  let r ← match JInt.remInt shift d.len with
    | .ok r => pure r
    | .error _ => throw .divide
  if r = int 0 then
    if src = dest then return src
    let _ ← liftBit (bitArrayCopyto d b)
    return dest
  let words ← if src = dest then liftBit (clone b.chunks) else pure b.chunks
  liftBit (shiftWords d.chunks words d.len r)
  return dest

private def publicRotate (clone : Nat → BitMutationM Nat) (dest src : Ref 1)
    (convert : ObjectM I64) : ObjectM (Ref 1) := do
  rotate clone dest src (← convert)

private def inPlace (clone : Nat → BitMutationM Nat) (b : Ref 1)
    (convert : ObjectM I64) : ObjectM (Ref 1) := publicRotate clone b b convert

private theorem runBind {A B : Type} (act : ObjectM A) (next : A → ObjectM B) (s : ObjectState) :
    ((act >>= next).run s) = match act.run s with
      | (.ok a, after) => (next a).run after
      | (.error e, after) => (.error e, after) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases act s with
  | mk result after => cases result <;> rfl

private theorem runPure {A : Type} (a : A) (s : ObjectState) :
    (pure a : ObjectM A).run s = (.ok a, s) := rfl

private def input (b : Ref 1) (s : ObjectState) : Prop :=
  ∀ header after, (readObject b).run s = (.ok header, after) →
    ReasonableArray [(1, header.len.val)] header.len.val.toNat

private def mismatch : JuliaLean.base.array.Error :=
  .argument "destination and source should be of same size"

private def Native (reasonable : Bool) : Prop :=
  ∀ (clone : Nat → BitMutationM Nat) (dest src : Ref 1) (shift : I64) (s : ObjectState),
    (reasonable = true → input dest s ∧ input src s) →
    let actual := (rotate clone dest src shift).run s
    match (readObject dest).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok d, beforeSrc) =>
      match (readObject src).run beforeSrc with
      | (.error e, after) => actual = (.error e, after)
      | (.ok b, after) =>
        (d.len ≠ b.len → actual = (.error mismatch, after)) ∧
        (d.len = b.len → d.len.val = 0 → actual = (.error .divide, after)) ∧
        (d.len = b.len → JInt.remInt shift d.len = .ok (int 0) → src = dest →
          actual = (.ok src, after)) ∧
        (d.len = b.len → JInt.remInt shift d.len = .ok (int 0) → src ≠ dest →
          actual = match (liftBit (bitArrayCopyto d b)).run after with
            | (.error e, final) => (.error e, final)
            | (.ok _, final) => (.ok dest, final)) ∧
        (∀ r, d.len = b.len → JInt.remInt shift d.len = .ok r → r ≠ int 0 →
          actual = (do
            let words ← if src = dest then liftBit (clone b.chunks) else pure b.chunks
            liftBit (shiftWords d.chunks words d.len r)
            pure dest : ObjectM (Ref 1)).run after)

def nativeProp : Prop := Native false
def nativeRprop : Prop := Native true

theorem nativeProven : nativeProp := by
  intro alloc dest src shift s _
  simp only [rotate, runBind]
  split <;> simp_all only
  split <;> simp_all only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hn
    rw [if_pos hn]
    rfl
  · intro he hz
    simp only [he, ne_eq, not_true_eq_false, if_false, JInt.remInt, if_pos hz, runBind]
    rfl
  · intro he hr hs
    simp_all only [ne_eq, not_true_eq_false, if_false, if_true, runBind, runPure, if_pos rfl]
  · intro he hr hs
    simp_all only [ne_eq, not_true_eq_false, if_false, if_true, runBind, runPure, if_pos rfl]
    split <;> simp_all only
  · intro r he hr hne
    simp_all only [ne_eq, not_true_eq_false, if_false, if_true, runBind, runPure]

theorem nativeRweaken : nativeProp → nativeRprop :=
  fun h a d b k s _ => h a d b k s (fun impossible => Bool.noConfusion impossible)

theorem nativeRproven : nativeRprop := nativeRweaken nativeProven

private def Public (inplace reasonable : Bool) : Prop :=
  ∀ (clone : Nat → BitMutationM Nat) (dest src : Ref 1) (convert : ObjectM I64) (s : ObjectState),
    (reasonable = true → input dest s ∧ (inplace = false → input src s)) →
    let actual := if inplace then (inPlace clone dest convert).run s
      else (publicRotate clone dest src convert).run s
    match convert.run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok shift, after) => actual = (rotate clone dest (if inplace then dest else src) shift).run after

def publicProp : Prop := Public false false
def publicRprop : Prop := Public false true
def inPlaceProp : Prop := Public true false
def inPlaceRprop : Prop := Public true true

private theorem publicProof (inplace : Bool) : Public inplace false := by
  intro alloc dest src convert s _
  cases inplace <;>
    simp only [Bool.false_eq_true, if_false, if_true, inPlace, publicRotate, runBind] <;>
    split <;> simp_all only

theorem publicProven : publicProp := publicProof false
theorem inPlaceProven : inPlaceProp := publicProof true

private theorem publicWeaken (inplace : Bool) : Public inplace false → Public inplace true :=
  fun h a d b k s _ => h a d b k s (fun impossible => Bool.noConfusion impossible)

theorem publicRweaken : publicProp → publicRprop := publicWeaken false
theorem inPlaceRweaken : inPlaceProp → inPlaceRprop := publicWeaken true
theorem publicRproven : publicRprop := publicRweaken publicProven
theorem inPlaceRproven : inPlaceRprop := inPlaceRweaken inPlaceProven

private def entry (line fn statement : String) (p h rp rw rh : Lean.Name) : Registry.Entry :=
  { id := "bitarray-extended-" ++ line, juliaFile := "base/bitarray.jl", juliaFns := [fn],
    statement, source := "base/bitarray.jl:" ++ line, status := .proven, prop := p,
    thm := some h, rprop := some rp, rweaken := some rw, rstatus := .proven, rthm := some rh }

def entries : List Registry.Entry := [
  entry "1425" "circshift!(dest::BitVector, src::BitVector, i::Integer)"
    "Integer conversion precedes both header reads and retains its error and state effects."
    ``publicProp ``publicProven ``publicRprop ``publicRweaken ``publicRproven,
  entry "1426-1442" "_circshift_int!(dest::BitVector, src::BitVector, i::Int)"
    "Rejects length mismatches and zero divisors. A zero remainder uses packed copy only for distinct headers. A nonzero remainder clones the source only for identical headers before the two packed copy calls."
    ``nativeProp ``nativeProven ``nativeRprop ``nativeRweaken ``nativeRproven,
  entry "1444" "circshift!(B::BitVector, i::Integer)"
    "In-place shift uses the same header in both roles and propagates conversion failure before inspecting storage."
    ``inPlaceProp ``inPlaceProven ``inPlaceRprop ``inPlaceRweaken ``inPlaceRproven ]

end JuliaLean.Proofs.base.bitarray.ExtendedRotation
