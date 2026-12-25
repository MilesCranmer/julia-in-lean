import JuliaLean.base.bitarray
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedMutation

open JuliaLean JuliaLean.Reasonable JuliaLean.base.bitarray

private abbrev Heap := JuliaLean.base.array.MutableMemory U64
private abbrev Error := JuliaLean.base.array.Error

private def VectorInput (b : BitVector) : Prop :=
  ReasonableArray [(1, b.len.val)] b.len.val.toNat

private theorem runBind {α β : Type} (f : BitMutationM α) (g : α → BitMutationM β)
    (s : Heap) : ((f >>= g).run s) =
      (match f.run s with
       | (.ok x, s') => (g x).run s'
       | (.error e, s') => (.error e, s')) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases f s with
  | mk result final => cases result <;> rfl

private theorem neBool {x y : I64} (h : x ≠ y) : (x == y) = false := by
  simpa using (fun e => h (Subtype.ext e) : x.val ≠ y.val)

private def Resize (reasonable : Bool) : Prop :=
  ∀ (B : BitVector) (n : I64) (front : Bool) (s : Heap)
    (length : BitRange → I64),
    (reasonable = true → VectorInput B) →
    let actual := (bitVectorResizeInt length B n front).run s
    (n = B.len → actual = (.ok B, s)) ∧
    (n ≠ B.len → n < int 0 → actual = (.error .bounds, s)) ∧
    (n ≠ B.len → ¬ n < int 0 → n < B.len →
      let r := if front then BitRange.mk (int 1) (B.len - n)
        else BitRange.mk (n + int 1) B.len
      actual = (bitVectorDeleteRange length B r).run s)

def resizeProp : Prop := Resize false
def resizeRprop : Prop := Resize true

theorem resizeProven : resizeProp := by
  intro B n front s length _
  refine ⟨?_, ?_, ?_⟩
  · intro h
    subst n
    simp only [bitVectorResizeInt, BEq.refl, if_true]
    rfl
  · intro h hneg
    simp only [bitVectorResizeInt, neBool h, if_false, if_pos hneg]
    rfl
  · intro h hpos hshrink
    simp only [bitVectorResizeInt, neBool h, Bool.false_eq_true, if_false,
      if_neg hpos, if_pos hshrink]

theorem resizeRweaken : resizeProp → resizeRprop :=
  fun h B n front s len _ => h B n front s len (fun impossible => Bool.noConfusion impossible)

theorem resizeRproven : resizeRprop := resizeRweaken resizeProven

private def Insert (reasonable : Bool) : Prop :=
  ∀ (X : Type) (conv : X → BitMutationM Bool) (B : BitVector) (index : I64)
    (item : X) (heap : Heap),
    (reasonable = true → VectorInput B) →
    let actual := (bitVectorInsertInt conv B index item).run heap
    (¬ (int 1 ≤ index ∧ index ≤ B.len + int 1) → actual = (.error .bounds, heap)) ∧
    (int 1 ≤ index ∧ index ≤ B.len + int 1 →
      ∀ e s', (conv item).run heap = (.error e, s') → actual = (.error e, s'))

def insertProp : Prop := Insert false
def insertRprop : Prop := Insert true

theorem insertProven : insertProp := by
  intro X conv B index item heap _
  refine ⟨?_, ?_⟩
  · intro outOfBounds
    have reject : (!decide (int 1 ≤ index ∧ index ≤ B.len + int 1)) = true := by
      simp [outOfBounds]
    simp only [bitVectorInsertInt, reject, if_true]
    rfl
  · intro inBounds e state conversion
    have accept : (!decide (int 1 ≤ index ∧ index ≤ B.len + int 1)) = false := by
      simp [inBounds]
    simp only [bitVectorInsertInt, accept, Bool.false_eq_true, if_false, runBind, conversion]

theorem insertRweaken : insertProp → insertRprop :=
  fun h X conv B index item heap _ => h X conv B index item heap (fun impossible => Bool.noConfusion impossible)

theorem insertRproven : insertRprop := insertRweaken insertProven

private def MaskPreflight (reasonable : Bool) : Prop :=
  ∀ (N : Nat) (A : Type) (dest mask : BitArray N) (source : A) (s : Heap)
    (check : BitArray N → BitArray N → BitMutationM Unit)
    (set : BitArray N → A → BitArray N → BitMutationM (BitArray N)),
    (reasonable = true →
      ReasonableArray ((bitArraySizeRanked dest).map fun n => (1, n.val)) dest.len.val.toNat ∧
      ReasonableArray ((bitArraySizeRanked mask).map fun n => (1, n.val)) mask.len.val.toNat) →
    let actual := (bitArraySetIndexMask (X := A) check set dest source mask).run s
    (∀ e after, (check dest mask).run s = (.error e, after) → actual = (.error e, after)) ∧
    (∀ after, (check dest mask).run s = (.ok (), after) →
      actual = (set dest source mask).run after)

def maskPreflightProp : Prop := MaskPreflight false
def maskPreflightRprop : Prop := MaskPreflight true

theorem maskPreflightProven : maskPreflightProp := by
  intro N A dest mask source s check set _
  unfold bitArraySetIndexMask
  simp only [runBind]
  exact ⟨fun e after h => by rw [h], fun after h => by rw [h]⟩

theorem maskPreflightRweaken : maskPreflightProp → maskPreflightRprop :=
  fun h N A dest mask source s check set _ => h N A dest mask source s check set
    (fun impossible => Bool.noConfusion impossible)

theorem maskPreflightRproven : maskPreflightRprop := maskPreflightRweaken maskPreflightProven

private inductive IntegerArg where
  | boolean (value : Bool)
  | integer (convert : BitMutationM I64)

private def prepare (warn : Option (String → String → BitMutationM Unit))
    (method : String) : IntegerArg → BitMutationM I64
  | .integer convert => convert
  | .boolean b => do
    if let some warn := warn then warn "passing Bool as an index is deprecated" method
    pure (int (if b then 1 else 0))

private def insertPublic {A : Type} (convertBool : A → BitMutationM Bool)
    (b : BitVector) (index : IntegerArg) (item : A) : BitMutationM BitVector := do
  let i ← prepare none "insert!" index
  bitVectorInsertInt convertBool b i item

private def InsertPublic (reasonable : Bool) : Prop :=
  ∀ (A : Type) (conv : A → BitMutationM Bool) (b : BitVector) (index : IntegerArg) (item : A) (s : Heap),
    (reasonable = true → VectorInput b) →
    let actual := (insertPublic conv b index item).run s
    match (prepare none "insert!" index).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok i, after) => actual = (bitVectorInsertInt conv b i item).run after

def insertPublicProp : Prop := InsertPublic false
def insertPublicRprop : Prop := InsertPublic true

theorem insertPublicProven : insertPublicProp := by
  intro A conv b index item s _
  simp only [insertPublic, runBind]
  split <;> simp_all only

theorem insertPublicRweaken : insertPublicProp → insertPublicRprop :=
  fun h A conv b index item s _ => h A conv b index item s (fun impossible => Bool.noConfusion impossible)

theorem insertPublicRproven : insertPublicRprop := insertPublicRweaken insertPublicProven

private def removeAt (splice : Bool) (warn : String → String → BitMutationM Unit)
    (b : BitVector) (index : IntegerArg) : BitMutationM (BitVector × Option Bool) := do
  let i ← prepare (some warn) (if splice then "splice!" else "deleteat!") index
  if int 1 ≤ i ∧ i ≤ b.len then
    let item ← if splice then some <$> Models1Group16.getBit b i else pure none
    let updated ← Models1Group16.deleteAtInt b i
    pure (updated, item)
  else throw .bounds

private def Remove (splice reasonable : Bool) : Prop :=
  ∀ (warn : String → String → BitMutationM Unit) (b : BitVector) (index : IntegerArg) (s : Heap),
    (reasonable = true → VectorInput b) →
    let actual := (removeAt splice warn b index).run s
    match (prepare (some warn) (if splice then "splice!" else "deleteat!") index).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok i, after) =>
      (¬ (int 1 ≤ i ∧ i ≤ b.len) → actual = (.error .bounds, after)) ∧
      (int 1 ≤ i ∧ i ≤ b.len → actual =
        ((if splice then some <$> Models1Group16.getBit b i else pure none) >>= fun item =>
          Models1Group16.deleteAtInt b i >>= fun updated =>
            (pure (updated, item) : BitMutationM (BitVector × Option Bool))).run after)

def deletePublicProp : Prop := Remove false false
def deletePublicRprop : Prop := Remove false true
def splicePublicProp : Prop := Remove true false
def splicePublicRprop : Prop := Remove true true

private theorem removeProven (splice reasonable : Bool) : Remove splice reasonable := by
  intro warn b index s _
  simp only [removeAt, runBind]
  split <;> simp_all only
  constructor
  · intro _
    rw [if_false]
    rfl
  · intro _
    cases splice <;> simp only [true_and, Bool.false_eq_true, if_false, if_pos rfl,
      if_pos True.intro, runBind]

private theorem removeWeaken (splice : Bool) : Remove splice false → Remove splice true :=
  fun h warn b index s _ => h warn b index s (fun impossible => Bool.noConfusion impossible)

theorem deletePublicProven : deletePublicProp := removeProven false false
theorem deletePublicRweaken : deletePublicProp → deletePublicRprop := removeWeaken false
theorem deletePublicRproven : deletePublicRprop := deletePublicRweaken deletePublicProven
theorem splicePublicProven : splicePublicProp := removeProven true false
theorem splicePublicRweaken : splicePublicProp → splicePublicRprop := removeWeaken true
theorem splicePublicRproven : splicePublicRprop := splicePublicRweaken splicePublicProven

def entries : List Registry.Entry := [
  { id := "bitarray-extended-884", juliaFile := "base/bitarray.jl"
    juliaFns := ["insert!(B::BitVector, i::Integer, item)"], source := "base/bitarray.jl:884-911"
    statement := "A failed integer conversion prevents native insertion, including its element conversion. A successful conversion enters native insertion with the original item."
    status := .proven, prop := ``insertPublicProp, thm := some ``insertPublicProven
    rprop := some ``insertPublicRprop, rweaken := some ``insertPublicRweaken
    rstatus := .proven, rthm := some ``insertPublicRproven },
  { id := "bitarray-extended-946-953", juliaFile := "base/bitarray.jl"
    juliaFns := ["deleteat!(B::BitVector, i::Integer)"], source := "base/bitarray.jl:946-953"
    statement := "Boolean deprecation and index conversion precede the native bounds check. Rejected indices do not shift chunks; accepted ones invoke scalar packed deletion."
    status := .proven, prop := ``deletePublicProp, thm := some ``deletePublicProven
    rprop := some ``deletePublicRprop, rweaken := some ``deletePublicRweaken
    rstatus := .proven, rthm := some ``deletePublicRproven },
  { id := "bitarray-extended-1066-1078", juliaFile := "base/bitarray.jl"
    juliaFns := ["splice!(B::BitVector, i::Integer)"], source := "base/bitarray.jl:1066-1078"
    statement := "Reads and returns the bit at a valid converted index before the packed deletion changes it. A warning, conversion, bounds or read failure prevents deletion."
    status := .proven, prop := ``splicePublicProp, thm := some ``splicePublicProven
    rprop := some ``splicePublicRprop, rweaken := some ``splicePublicRweaken
    rstatus := .proven, rthm := some ``splicePublicRproven },
  { id := "bitarray-extended-703-706-preflight", juliaFile := "base/bitarray.jl"
    juliaFns := ["setindex!(B::BitArray, X::AbstractArray, I::BitArray)"]
    statement := "A failed mask bounds check prevents mutation. A successful check preserves its effects and invokes the packed assignment on the original three operands."
    source := "base/bitarray.jl:703-706", status := .proven, prop := ``maskPreflightProp
    thm := some ``maskPreflightProven, rprop := some ``maskPreflightRprop
    rweaken := some ``maskPreflightRweaken, rstatus := .proven, rthm := some ``maskPreflightRproven },
  { id := "bitarray-extended-804-825-preflight", juliaFile := "base/bitarray.jl"
    juliaFns := ["_resize_int!(::BitVector, ::Int, ::Bool)"]
    statement := "Equal lengths leave the heap unchanged; negative lengths reject before mutation. Shrinking deletes the precise front or back range selected by the flag."
    source := "base/bitarray.jl:804-825", status := .proven, prop := ``resizeProp
    thm := some ``resizeProven, rprop := some ``resizeRprop, rweaken := some ``resizeRweaken
    rstatus := .proven, rthm := some ``resizeRproven },
  { id := "bitarray-extended-885-911-preflight", juliaFile := "base/bitarray.jl"
    juliaFns := ["_insert_int!(::BitVector, ::Int, item)"]
    statement := "Insertion checks its one-based bounds before element conversion, and conversion errors stop before chunk shifts or allocation."
    source := "base/bitarray.jl:885-911", status := .proven, prop := ``insertProp
    thm := some ``insertProven, rprop := some ``insertRprop, rweaken := some ``insertRweaken
    rstatus := .proven, rthm := some ``insertRproven }]

end JuliaLean.Proofs.base.bitarray.ExtendedMutation
