import JuliaLean.base.permuteddimsarray
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.base.permuteddimsarray.ExtendedContracts

open JuliaLean.Reasonable

private def ValidNative {N : Nat} (p q : TupleN Index N) : Prop :=
  nativeIsperm p.values = true ∧ nativeInverses p q = .ok true

private theorem constructNative {T A : Type} {N : Nat} (render : TupleN Index N → String)
    (data : A) (p q : TupleN Index N) (h : ValidNative p q) :
    nativeConstructor (T := T) render data p q = .ok ⟨data, p, q⟩ := by
  simp [nativeConstructor, h.1, h.2, Bind.bind, Except.bind, Pure.pure, Except.pure]

private def permuteAxes {N : Nat} (p : TupleN Index N) (axes : List (Int × Int)) :
    List (Int × Int) := p.values.filterMap fun i => axes[(i.val - 1).toNat]?

private def CopyResult {T A : Type} {N : Nat} (axes : A → List (Int × Int))
    (ids : A → List Nat) (a : PermutedDimsArray T A N)
    (result : Result (PermutedDimsArray T A N)) : Prop :=
  ∃ b, result = .ok b ∧
    permuteAxes b.perm (axes b.parent) = permuteAxes a.perm (axes a.parent) ∧
    b.iperm = a.iperm ∧ ∀ i ∈ ids b.parent, i ∉ ids a.parent

def copyProp : Prop :=
  ∀ (T A : Type) (N : Nat) (a : PermutedDimsArray T A N) (data : A)
    (axes : A → List (Int × Int)) (ids : A → List Nat) (copy : A → Result A)
    (render : TupleN Index N → String),
    ValidNative a.perm a.iperm → copy a.parent = .ok data → axes data = axes a.parent →
    (∀ i ∈ ids data, i ∉ ids a.parent) → CopyResult axes ids a (nativeUnaliascopy copy render a)

def copyRprop : Prop :=
  ∀ (T A : Type) (N : Nat) (a : PermutedDimsArray T A N) (data : A)
    (axes : A → List (Int × Int)) (ids : A → List Nat) (copy : A → Result A)
    (render : TupleN Index N → String),
    ValidNative a.perm a.iperm → copy a.parent = .ok data → axes data = axes a.parent →
    (∀ i ∈ ids data, i ∉ ids a.parent) →
    ReasonableAxes (axes a.parent) → CopyResult axes ids a (nativeUnaliascopy copy render a)

theorem copyProven : copyProp := by
  intro T A N a data axes ids copy render hv hc ha hi
  refine ⟨⟨data, a.perm, a.iperm⟩, ?_, ?_, rfl, hi⟩
  · simp [nativeUnaliascopy, hc, Bind.bind, Except.bind, constructNative render data _ _ hv]
  · rw [show axes (⟨data, a.perm, a.iperm⟩ : PermutedDimsArray T A N).parent = axes a.parent from ha]

theorem copyRweaken : copyProp → copyRprop :=
  fun h t a n x data axes ids copy render hv hc ha hi _ => h t a n x data axes ids copy render hv hc ha hi

theorem copyRproven : copyRprop := copyRweaken copyProven

private abbrev Effect (H : Type) := StateT H (Except Error)

private def ReductionResult {T S A B H F Op : Type} {N : Nat}
    (reduce : F → Op → PermutedDimsArray T B N → A → Effect H Unit)
    (f : F) (op : Op) (b : B) (a : PermutedDimsArray S A N) (initial : H)
    (result : Effect H B) : Prop :=
  match (reduce f op ⟨b, a.iperm, a.perm⟩ a.parent).run initial with
  | .error err => result.run initial = .error err
  | .ok (_, updated) => result.run initial = .ok (b, updated)

private theorem reductionResult {T S A B H F Op : Type} {N : Nat}
    (render : TupleN Index N → String)
    (reduce : F → Op → PermutedDimsArray T B N → A → Effect H Unit)
    (f : F) (op : Op) (b : B) (a : PermutedDimsArray S A N) (initial : H)
    (hv : ValidNative a.iperm a.perm) :
    ReductionResult reduce f op b a initial (nativeMapreducedim render reduce f op b a) := by
  unfold ReductionResult nativeMapreducedim
  rw [constructNative render b _ _ hv]
  cases h : (reduce f op ⟨b, a.iperm, a.perm⟩ a.parent).run initial with
  | error e =>
    change ((reduce f op ⟨b, a.iperm, a.perm⟩ a.parent).run initial >>= fun p =>
      .ok (b, p.2)) = .error e
    rw [h]
    rfl
  | ok p =>
    obtain ⟨u, updated⟩ := p
    cases u
    change ((reduce f op ⟨b, a.iperm, a.perm⟩ a.parent).run initial >>= fun p =>
      .ok (b, p.2)) = .ok (b, updated)
    rw [h]
    rfl

private def CommutativeProp (reasonable : Bool) : Prop :=
  ∀ (T S A B H F Op : Type) (N : Nat) (_ : CommutativeOp Op)
    (render : TupleN Index N → String)
    (reduce : F → Op → PermutedDimsArray T B N → A → Effect H Unit)
    (f : F) (op : Op) (b : B) (a : PermutedDimsArray S A N) (initial : H)
    (srcAxes : A → List (Int × Int)) (dstAxes : B → List (Int × Int)),
    ValidNative a.iperm a.perm →
    (reasonable = true → ReasonableAxes (srcAxes a.parent) ∧ ReasonableAxes (dstAxes b)) →
    ReductionResult reduce f op b a initial (nativeMapreducedimCommutative render reduce f op b a)

def commutativeProp : Prop := CommutativeProp false

def commutativeRprop : Prop := CommutativeProp true

theorem commutativeProven : commutativeProp := by
  intro T S A B H F Op N inst render reduce f op b a initial srcAxes dstAxes hv _
  exact reductionResult render reduce f op b a initial hv

theorem commutativeRweaken : commutativeProp → commutativeRprop := by
  intro h T S A B H F Op N inst render reduce f op b a initial srcAxes dstAxes hv _
  exact h T S A B H F Op N inst render reduce f op b a initial srcAxes dstAxes hv (fun h => by cases h)

theorem commutativeRproven : commutativeRprop := commutativeRweaken commutativeProven

private def ProductProp (reasonable : Bool) : Prop :=
  ∀ (T S A B H Op : Type) (N : Nat) (_ : ProductOp Op) (_ : RealOrComplex S)
    (render : TupleN Index N → String)
    (reduce : (S → S) → Op → PermutedDimsArray T B N → A → Effect H Unit)
    (op : Op) (b : B) (a : PermutedDimsArray S A N) (initial : H)
    (srcAxes : A → List (Int × Int)) (dstAxes : B → List (Int × Int)),
    ValidNative a.iperm a.perm →
    (reasonable = true → ReasonableAxes (srcAxes a.parent) ∧ ReasonableAxes (dstAxes b)) →
    ReductionResult reduce id op b a initial (nativeMapreducedimProduct render reduce op b a)

def productProp : Prop := ProductProp false

def productRprop : Prop := ProductProp true

theorem productProven : productProp := by
  intro T S A B H Op N inst real render reduce op b a initial srcAxes dstAxes hv _
  exact reductionResult render reduce id op b a initial hv

theorem productRweaken : productProp → productRprop := by
  intro h T S A B H Op N inst real render reduce op b a initial srcAxes dstAxes hv _
  exact h T S A B H Op N inst real render reduce op b a initial srcAxes dstAxes hv (fun h => by cases h)

theorem productRproven : productRprop := productRweaken productProven

def entries : List JuliaLean.Registry.Entry := [
  { id := "permuteddimsarray-unaliascopy-axes", juliaFile := "base/permuteddimsarray.jl"
    juliaFns := ["unaliascopy(::PermutedDimsArray)"]
    statement := "Copying a permuted view preserves its axes and inverse permutation and carries the parent copy's storage disjointness through the wrapper."
    source := "base/permuteddimsarray.jl:12-17,50,53-54", status := .proven
    prop := ``copyProp, thm := some ``copyProven
    rprop := some ``copyRprop, rweaken := some ``copyRweaken
    rstatus := .proven, rthm := some ``copyRproven },
  { id := "permuteddimsarray-commutative-reduction-destination", juliaFile := "base/permuteddimsarray.jl"
    juliaFns := ["mapreducedim!(f, ::CommutativeOps, ::AbstractArray, ::PermutedDimsArray)"]
    statement := "Commutative dimensional reduction uses the inverse-permuted destination over the original storage, propagates the parent's reduction effects, and returns the original destination even for mixed element types."
    source := "base/permuteddimsarray.jl:358-362", status := .proven
    prop := ``commutativeProp, thm := some ``commutativeProven
    rprop := some ``commutativeRprop, rweaken := some ``commutativeRweaken
    rstatus := .proven, rthm := some ``commutativeRproven },
  { id := "permuteddimsarray-product-reduction-destination", juliaFile := "base/permuteddimsarray.jl"
    juliaFns := ["mapreducedim!(identity, ::Union{typeof(mul_prod),typeof(*)}, ::AbstractArray, ::PermutedDimsArray)"]
    statement := "Identity-product dimensional reduction uses the source element identity and the inverse-permuted destination, propagates the parent's reduction effects, and returns the original destination."
    source := "base/permuteddimsarray.jl:363-367", status := .proven
    prop := ``productProp, thm := some ``productProven
    rprop := some ``productRprop, rweaken := some ``productRweaken
    rstatus := .proven, rthm := some ``productRproven }]

end JuliaLean.base.permuteddimsarray.ExtendedContracts
