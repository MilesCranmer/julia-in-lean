import JuliaLean.Proofs.base.int
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.int.ExtendedContracts

open JuliaLean JuliaLean.Registry JuliaLean.Reasonable JuliaLean.base.int

private def SingleByteAt (s : IntTy) (x : JInt s) : Prop :=
  s.bits = 8 → ∀ i, bitOf (bswap x) i = bitOf x i

def SingleByte : Prop := (∀ s x, SingleByteAt s x) ∧
  ∀ b : Bool, Bool.toNat (bswap_small b) = Bool.toNat b

def SingleByteReasonable : Prop :=
  (∀ s (x : JInt s), ReasonableJInt x → SingleByteAt s x) ∧
  ∀ b : Bool, ReasonableInt (Bool.toNat b) → Bool.toNat (bswap_small b) = Bool.toNat b

theorem singleByte_proven : SingleByte := by
  refine ⟨?_, fun _ => rfl⟩
  intro s x width i
  simp [bswap, bswap_small, width]

theorem singleByte_weaken : SingleByte → SingleByteReasonable :=
  fun p => ⟨fun s x _ => p.1 s x, fun b _ => p.2 b⟩
theorem singleByte_reasonable : SingleByteReasonable := singleByte_weaken singleByte_proven

private def CompareAt {u s : IntTy} (x : JInt u) (y : JInt s) : Prop :=
  u.signed = false → s.signed = true →
  eq_BitUnsigned_BitSigned x y = decide (x.val = y.val) ∧
  lt_BitUnsigned_BitSigned x y = decide (x.val < y.val) ∧
  le_BitUnsigned_BitSigned x y = decide (x.val ≤ y.val)

def Compare : Prop := ∀ {u s} (x : JInt u) (y : JInt s), CompareAt x y

def CompareReasonable : Prop := ∀ {u s} (x : JInt u) (y : JInt s),
  ReasonableJInt x → ReasonableJInt y → CompareAt x y

theorem compare_proven : Compare := by
  intro u s x y unsigned signed
  exact ⟨eqUnsignedSigned_eq unsigned signed x y, ltUnsignedSigned_eq unsigned signed x y,
    leUnsignedSigned_eq unsigned signed x y⟩

theorem compare_weaken : Compare → CompareReasonable := fun p {_ _} x y _ _ => p x y
theorem compare_reasonable : CompareReasonable := compare_weaken compare_proven

private inductive Op where
  | add | sub | mul | band | bor | xor | addWrap | subWrap | mulWrap

private def run {A B Ty : Type} {V : Ty → Type} (which : Op)
    (promote : A → B → Ty) (aRem : (a : A) → (t : Ty) → Jl (V t))
    (bRem : (b : B) → (t : Ty) → Jl (V t))
    (guard : A × B → (t : Ty) → V t × V t → Jl Unit)
    (applyOp : (t : Ty) → V t → V t → Jl (V t)) (a : A) (b : B) : Jl (V (promote a b)) :=
  let method := match which with
    | .add => Generated.add_Integer
    | .sub => Generated.sub_Integer
    | .mul => Generated.mul_Integer
    | .band => Generated.and_Integer
    | .bor => Generated.or_Integer
    | .xor => Generated.xor_Integer
    | .addWrap => Generated.addWrap_Integer
    | .subWrap => Generated.subWrap_Integer
    | .mulWrap => Generated.mulWrap_Integer
  method promote aRem bRem guard applyOp a b

private def RedispatchAt {A B Ty : Type} {V : Ty → Type} (which : Op)
    (promote : A → B → Ty) (aRem : (a : A) → (t : Ty) → Jl (V t))
    (bRem : (b : B) → (t : Ty) → Jl (V t))
    (guard : A × B → (t : Ty) → V t × V t → Jl Unit)
    (applyOp : (t : Ty) → V t → V t → Jl (V t)) (a : A) (b : B) : Prop :=
  let t := promote a b
  let result := run which promote aRem bRem guard applyOp a b
  (∀ error, aRem a t = .error error → result = .error error) ∧
  (∀ av error, aRem a t = .ok av → bRem b t = .error error → result = .error error) ∧
  (∀ av bv, aRem a t = .ok av → bRem b t = .ok bv →
    (∀ error, guard (a, b) t (av, bv) = .error error → result = .error error) ∧
    (guard (a, b) t (av, bv) = .ok () → result = applyOp t av bv))

def Redispatch : Prop := ∀ {A B Ty : Type} {V : Ty → Type} which promote aRem bRem guard applyOp a b,
  RedispatchAt (A := A) (B := B) (V := V) which promote aRem bRem guard applyOp a b

def RedispatchReasonable : Prop := ∀ {A B Ty : Type} {V : Ty → Type} which promote aRem bRem guard applyOp a b
    (av : A → Int) (bv : B → Int), ReasonableInt (av a) → ReasonableInt (bv b) →
  RedispatchAt (V := V) which promote aRem bRem guard applyOp a b

theorem redispatch_proven : Redispatch := by
  intro A B Ty V which promote aRem bRem guard applyOp a b
  cases which <;>
    simp [RedispatchAt, run, Generated.add_Integer, Generated.sub_Integer, Generated.mul_Integer,
      Generated.and_Integer, Generated.or_Integer, Generated.xor_Integer, Generated.addWrap_Integer,
      Generated.subWrap_Integer, Generated.mulWrap_Integer] <;>
    (refine ⟨?_, ?_, ?_⟩
     · intro error bad; simp [bad, bind, Except.bind]
     · intro av error good bad; simp [good, bad, bind, Except.bind]
     · intro av bv left right
       constructor
       · intro error bad; simp [left, right, bad, bind, Except.bind]
       · intro good; simp [left, right, good, bind, Except.bind])

theorem redispatch_weaken : Redispatch → RedispatchReasonable :=
  fun p {_ _ _ _} which promote aRem bRem guard applyOp a b _ _ _ _ =>
    p which promote aRem bRem guard applyOp a b

theorem redispatch_reasonable : RedispatchReasonable := redispatch_weaken redispatch_proven

def entries : List Entry := [
  { id := "int-bswap-single-byte-bits", juliaFile := "base/int.jl", juliaFns := ["bswap(::Union{Int8,UInt8,Bool})"]
    statement := "Reversing a single byte preserves each bit and leaves Bool's numeric value unchanged."
    source := "base/int.jl:434-457", status := .proven, prop := ``SingleByte, thm := some ``singleByte_proven
    rprop := some ``SingleByteReasonable, rweaken := some ``singleByte_weaken, rstatus := .proven, rthm := some ``singleByte_reasonable },
  { id := "int-unsigned-signed-comparison-loop", juliaFile := "base/int.jl", juliaFns := ["==", "<", "<="]
    statement := "Unsigned vs. signed comparisons agree with mathematical integer comparison at every width."
    source := "base/int.jl:581-589", status := .proven, prop := ``Compare, thm := some ``compare_proven
    rprop := some ``CompareReasonable, rweaken := some ``compare_weaken, rstatus := .proven, rthm := some ``compare_reasonable },
  { id := "int-unchecked-redispatch-errors", juliaFile := "base/int.jl"
    juliaFns := ["+", "-", "*", "&", "|", "xor", "+%", "-%", "*%"]
    statement := "Unchecked integer fallback propagates either remainder or the unchanged-type guard's error before dispatching on the two coerced operands."
    source := "base/int.jl:1092-1100", status := .proven, prop := ``Redispatch, thm := some ``redispatch_proven
    rprop := some ``RedispatchReasonable, rweaken := some ``redispatch_weaken, rstatus := .proven, rthm := some ``redispatch_reasonable }
]

end JuliaLean.Proofs.base.int.ExtendedContracts
