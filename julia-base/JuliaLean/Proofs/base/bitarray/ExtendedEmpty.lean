import JuliaLean.Proofs.base.bitarray.Refutations
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedEmpty

open JuliaLean JuliaLean.BitArrays JuliaLean.BitArrays.BV JuliaLean.Reasonable

private def i64 (x : Int) : JInt64 := JInt.lit .i64 x

private def EmptyShift (inPlace reasonable : Bool) : Prop :=
  ∀ shift : JInt64, (reasonable = true → ReasonableArray [(1, 0)] 0) →
    let empty := ofList []
    kindOf (circshift empty (if inPlace then none else some empty) shift) = .ok empty

def shiftIntProp : Prop := EmptyShift false false
def shiftIntRprop : Prop := EmptyShift false true
def shiftInPlaceProp : Prop := EmptyShift true false
def shiftInPlaceRprop : Prop := EmptyShift true true

private theorem shiftWeaken (inPlace : Bool) :
    EmptyShift inPlace false → EmptyShift inPlace true :=
  fun h shift _ => h shift (fun impossible => Bool.noConfusion impossible)

theorem shiftIntRweaken : shiftIntProp → shiftIntRprop := shiftWeaken false
theorem shiftInPlaceRweaken : shiftInPlaceProp → shiftInPlaceRprop := shiftWeaken true

theorem shiftIntReasonableRefuted : ¬ shiftIntRprop := by
  intro h
  have result := h (i64 1) (fun _ => by decide)
  change kindOf (circshift (ofList []) (some (ofList [])) (i64 1)) = .ok (ofList []) at result
  change (Except.error .divide : Except ExcType BV) = .ok (ofList []) at result
  cases result

theorem shiftInPlaceReasonableRefuted : ¬ shiftInPlaceRprop := by
  intro h
  have result := h (i64 1) (fun _ => by decide)
  change kindOf (circshift (ofList []) none (i64 1)) = .ok (ofList []) at result
  change (Except.error .divide : Except ExcType BV) = .ok (ofList []) at result
  cases result

theorem shiftIntRefuted : ¬ shiftIntProp :=
  fun h => shiftIntReasonableRefuted (shiftIntRweaken h)

theorem shiftInPlaceRefuted : ¬ shiftInPlaceProp :=
  fun h => shiftInPlaceReasonableRefuted (shiftInPlaceRweaken h)

def reverseProp : Prop := JuliaLean.BitArrays.ReverseDimsAgrees

def reverseRprop : Prop :=
  ∀ (xs : List Bool) (dims : List Nat) (d : JInt64) (dirty : JuliaLean.BitArrays.U64),
    xs.length < 2 ^ 62 → xs.length = JuliaLean.BitArrays.dimsProd dims →
    1 ≤ d.val → d.val ≤ dims.length →
    ReasonableArray (dims.map fun (n : Nat) => (1, (n : Int))) xs.length →
    kindOf (reverseDims (ofList xs) dims d dirty) = .ok (ofList (Ref.reverseDims xs dims d.val.toNat))

theorem reverseRweaken : reverseProp → reverseRprop :=
  fun h xs dims d dirty fits length lower upper _ => h xs dims d dirty fits length lower upper

theorem reverseReasonableRefuted : ¬ reverseRprop := by
  intro h
  have result := h [] [0, 7] (i64 2) 0 (by decide) rfl (by decide) (by decide) (by decide)
  change (Except.error .argument : Except ExcType BV) = .ok _ at result
  cases result

theorem reverseRefuted : ¬ reverseProp := fun h => reverseReasonableRefuted (reverseRweaken h)

def entries : List Registry.Entry := [
  { id := "bitarray-extended-1426-1442-empty", juliaFile := "base/bitarray.jl"
    juliaFns := ["_circshift_int!(::BitVector, ::BitVector, ::Int)"]
    statement := "Rotating a zero-length source into a zero-length destination succeeds."
    source := "base/bitarray.jl:1426-1442"
    status := .refuted, prop := ``shiftIntProp, thm := some ``shiftIntRefuted
    rstatus := .refuted, rprop := some ``shiftIntRprop, rweaken := some ``shiftIntRweaken
    rthm := some ``shiftIntReasonableRefuted, refutationEvidence := .runtime
    issue := "#41402, #54294 (closed, related); no exact duplicate found"
    notes := "circshift!(falses(0), falses(0), 1) throws DivideError. See bugs/bitarrays-circshift-empty.yaml and repro/bitarrays-circshift-empty.jl (in-place form)." },
  { id := "bitarray-extended-1444-empty", juliaFile := "base/bitarray.jl"
    juliaFns := ["circshift!(::BitVector, ::Integer)"]
    statement := "In-place rotation of an empty BitVector succeeds for native shifts."
    source := "base/bitarray.jl:1444"
    status := .refuted, prop := ``shiftInPlaceProp, thm := some ``shiftInPlaceRefuted
    rstatus := .refuted, rprop := some ``shiftInPlaceRprop, rweaken := some ``shiftInPlaceRweaken
    rthm := some ``shiftInPlaceReasonableRefuted, refutationEvidence := .runtime
    issue := "#41402, #54294 (closed, related); no exact duplicate found"
    notes := "circshift!(falses(0), 1) throws DivideError. See bugs/bitarrays-circshift-empty.yaml and repro/bitarrays-circshift-empty.jl." },
  { id := "bitarray-extended-1226-1270-empty", juliaFile := "base/bitarray.jl"
    juliaFns := ["_reverse(::BitArray, ::Int)"]
    statement := "Dimension reversal agrees with dense Boolean reversal, including empty shapes."
    source := "base/bitarray.jl:1226-1270"
    status := .refuted, prop := ``reverseProp, thm := some ``reverseRefuted
    rstatus := .refuted, rprop := some ``reverseRprop, rweaken := some ``reverseRweaken
    rthm := some ``reverseReasonableRefuted, refutationEvidence := .runtime
    issue := "#58085 (closed, related); issues: reverse dims empty"
    notes := "reverse(falses(0, 7); dims=2) throws ArgumentError; dense reversal returns the original shape. See bugs/bitarrays-reverse-dims-empty.yaml and repro/bitarrays-reverse-dims-empty.jl." }]

end JuliaLean.Proofs.base.bitarray.ExtendedEmpty
