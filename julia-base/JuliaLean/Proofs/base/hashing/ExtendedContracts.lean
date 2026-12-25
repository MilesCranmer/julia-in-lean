import JuliaLean.Proofs.base.hashing
import JuliaLean.Proofs.base.int
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.hashing.ExtendedContracts

open JuliaLean JuliaLean.base.hashing JuliaLean.Registry JuliaLean.Promotion
open JuliaLean.Reasonable (ReasonableInt ReasonableFl)
open JuliaLean.Derived.Topic4.Group21 (HashingIntegerCodeunits_proven HashingIntegerSignMix_proven)

private def negSeed (h : Word) : Word := xorWord h (JInt.lit .u64 1)

private def IntegerAt (x : Int) (h : Word) : Prop :=
  let units := codeUnitsForInt x
  units.numBytes = Int.ofNat (max 1 ((x.natAbs.log2 + 8) / 8)) ∧
  (codeUnitsForInt (-x)).numBytes = units.numBytes ∧
  (0 < x → hashIntegerInt (-x) h = hashIntegerInt x (negSeed h))

def IntegerMagnitudeHash : Prop := ∀ x h, IntegerAt x h
def IntegerMagnitudeHashReasonable : Prop := ∀ (x : Int) h, ReasonableInt x → IntegerAt x h

theorem integerMagnitudeHash_proven : IntegerMagnitudeHash := by
  intro x h
  refine ⟨(HashingIntegerCodeunits_proven x).1, ?_, HashingIntegerSignMix_proven x h⟩
  rw [(HashingIntegerCodeunits_proven (-x)).1, (HashingIntegerCodeunits_proven x).1, Int.natAbs_neg]

theorem integerMagnitudeHash_weaken : IntegerMagnitudeHash → IntegerMagnitudeHashReasonable :=
  fun p x h _ => p x h

theorem integerMagnitudeHash_reasonable : IntegerMagnitudeHashReasonable :=
  integerMagnitudeHash_weaken integerMagnitudeHash_proven

private def idxSub (i : JInt .i64) := i - JInt.lit .i64 1
private def idxMul (i : JInt .i64) := JInt.lit .i64 8 * i
private def logicalShift (x : Word) (i : JInt .i64) := JuliaLean.base.int.lshr_Int x i
private def byte (w : Word) := UInt8.ofNat w.val.toNat
private def load64 := loadLEArrayU64UnitsDispatch idxSub idxMul logicalShift id
private def load32 := loadLEArrayU32UnitsDispatch idxSub idxMul logicalShift lowWord32

private def NativeLoadsAt (u : IntegerCodeUnits Word) (i : JInt .i64) : Prop :=
  getindexIntegerCodeUnitsNative logicalShift byte u i = byte (load64 u i) ∧
  load32 u i = lowWord32 (load64 u i) ∧
  (i = JInt.lit .i64 1 → load64 u i = u.uvalue)

def NativeLoads : Prop := ∀ u i, NativeLoadsAt u i
def NativeLoadsReasonable : Prop := ∀ u (i : JInt .i64), ReasonableInt i.val → NativeLoadsAt u i

theorem nativeLoads_proven : NativeLoads := by
  intro u i
  refine ⟨rfl, rfl, ?_⟩
  rintro rfl
  have h : idxMul (idxSub (JInt.lit .i64 1)) = JInt.lit .i64 0 := by decide
  unfold load64 loadLEArrayU64UnitsDispatch
  rw [h]
  change JuliaLean.base.int.lshr_Int u.uvalue (JInt.lit .i64 0) = u.uvalue
  let zero : JInt .i64 := JInt.lit .i64 0
  have hz : zero.val = 0 := by decide
  have hp := JuliaLean.Proofs.base.int.pattern_lshr_Int u.uvalue zero (by omega)
  rw [hz] at hp
  simp only [Int.toNat_zero, Nat.pow_zero, Nat.div_one] at hp
  exact JuliaLean.Proofs.base.int.jint_eq_of_pattern hp

theorem nativeLoads_weaken : NativeLoads → NativeLoadsReasonable := fun p u i _ => p u i

theorem nativeLoads_reasonable : NativeLoadsReasonable := nativeLoads_weaken nativeLoads_proven

private def Shift := hashShlDispatch (fun (x : Word) (n : JInt .i64) => JuliaLean.base.int.shl_Int x n)

def SignedShift : Prop := ∀ (x : Word) (n : JInt .i64),
  n.val < 0 → Shift x n = JuliaLean.base.int.shrU x (JuliaLean.base.int.unsigned (JuliaLean.base.int.neg n))
def SignedShiftReasonable : Prop := ∀ (x : Word) (n : JInt .i64),
  ReasonableInt n.val → n.val < 0 →
  Shift x n = JuliaLean.base.int.shrU x (JuliaLean.base.int.unsigned (JuliaLean.base.int.neg n))

theorem signedShift_proven : SignedShift := by
  intro x n hn
  unfold Shift hashShlDispatch JuliaLean.base.int.shl_Int
  have hb : JuliaLean.base.int.le_BitSigned (JuliaLean.base.int.lit .i64 0) n = false := by
    rw [JuliaLean.Proofs.base.int.le_zero_eq]
    simp [Int.not_le.mpr hn]
  simp [hb, JuliaLean.base.int.ifelse]

theorem signedShift_weaken : SignedShift → SignedShiftReasonable := fun p x n _ => p x n

theorem signedShift_reasonable : SignedShiftReasonable := signedShift_weaken signedShift_proven

private def Hash32 (x : Fl single) (h : Word) : Word := hashFloat32 Fl.convert standardHashFloat64Ops x h

private def FloatHashAt (x y : Fl single) (h : Word) : Prop :=
  ((Fl.convert x : Fl double) = Fl.convert y → Hash32 x h = Hash32 y h) ∧
  (standardHashFloat64Ops.leIntFloat (JInt.typemin .i64) (Fl.convert x) = true →
    standardHashFloat64Ops.ltFloatInt (Fl.convert x) (JInt.typemax .i64) = true →
    let n := standardHashFloat64Ops.fptosi (Fl.convert x)
    standardHashFloat64Ops.isequalI64 n (Fl.convert x) = true → Hash32 x h = hashInt64 n h)

def Float32Hash : Prop := ∀ x y h, FloatHashAt x y h
def Float32HashReasonable : Prop := ∀ (x y : Fl single) h,
  ReasonableFl x → ReasonableFl y → FloatHashAt x y h

theorem float32Hash_proven : Float32Hash := by
  intro x y h
  constructor
  · intro he; unfold Hash32 hashFloat32; rw [he]
  · intro hl ht
    dsimp only
    intro he
    simp [Hash32, hashFloat32, hashFloat64, hl, ht, he]

theorem float32Hash_weaken : Float32Hash → Float32HashReasonable := fun p x y h _ _ => p x y h

theorem float32Hash_reasonable : Float32HashReasonable := float32Hash_weaken float32Hash_proven

private def TypeAt {T : Type} (runtime : T → Word) (a b : T) (h k : Word) : Prop :=
  (runtime a = runtime b → hashType runtime hashUInt64 a h = hashType runtime hashUInt64 b h) ∧
  (JInt.lit .u64 3 * (h - k) = runtime a - runtime b →
    hashType runtime hashUInt64 a h = hashType runtime hashUInt64 b k)

def TypeHashConsistency : Prop := ∀ {T : Type} (runtime : T → Word) a b h k,
  TypeAt runtime a b h k
def TypeHashConsistencyReasonable : Prop := ∀ {T : Type} (runtime : T → Word) a b (h k : Word),
  ReasonableInt h.val → ReasonableInt k.val → TypeAt runtime a b h k

theorem typeHashConsistency_proven : TypeHashConsistency := by
  intro T runtime a b h k
  constructor
  · intro he; simp [hashType, jlTypeHash, he]
  · intro he
    unfold hashType jlTypeHash hashUInt64 hashMixLinear
    apply congrArg hash64_64
    apply Subtype.ext
    change wrapInt .u64 (wrapInt .u64 (3 * h.val) - wrapInt .u64 (runtime a).val) =
      wrapInt .u64 (wrapInt .u64 (3 * k.val) - wrapInt .u64 (runtime b).val)
    simp only [JuliaLean.Proofs.base.int.wrapInt_val, JuliaLean.Proofs.base.int.wrapInt_sub_left]
    have valEq := congrArg Subtype.val he
    change wrapInt .u64 (3 * wrapInt .u64 (h.val - k.val)) =
      wrapInt .u64 ((runtime a).val - (runtime b).val) at valEq
    rw [JuliaLean.Proofs.base.int.wrapInt_mul_right] at valEq
    change (3 * h.val - (runtime a).val) % (2 ^ 64 : Int) =
      (3 * k.val - (runtime b).val) % (2 ^ 64 : Int)
    change (3 * (h.val - k.val)) % (2 ^ 64 : Int) =
      ((runtime a).val - (runtime b).val) % (2 ^ 64 : Int) at valEq
    omega

theorem typeHashConsistency_weaken : TypeHashConsistency → TypeHashConsistencyReasonable := by
  intro p T rt a b h k _ _
  exact p rt a b h k

theorem typeHashConsistency_reasonable : TypeHashConsistencyReasonable :=
  typeHashConsistency_weaken typeHashConsistency_proven

private def entry (id lines statement : String) (fns : List String) (p t rp w rt : Lean.Name) : Entry :=
  {id, juliaFile := "base/hashing.jl", juliaFns := fns, statement, source := "base/hashing.jl:" ++ lines,
    status := .proven, prop := p, thm := some t, rprop := some rp, rweaken := some w,
    rstatus := .proven, rthm := some rt}

def entries : List Entry := [
  entry "hashing-integer-magnitude-and-sign-seed" "84-89,148-159"
    "Negating an integer keeps its codeunit count; a negative value hashes its magnitude with seed bit zero flipped."
    ["IntegerCodeUnits(::Integer)", "_hash_integer"]
    ``IntegerMagnitudeHash ``integerMagnitudeHash_proven ``IntegerMagnitudeHashReasonable
    ``integerMagnitudeHash_weaken ``integerMagnitudeHash_reasonable,
  entry "hashing-native-integer-codeunit-load-coherence" "93-95"
    "At the same native index, the single byte and UInt32 load agree with the low bits of the UInt64 load, and index one recovers the stored word."
    ["getindex(::IntegerCodeUnits, ::Int)", "load_le_array(::Type{UInt64}, ::IntegerCodeUnits, idx)",
      "load_le_array(::Type{UInt32}, ::IntegerCodeUnits, idx)"]
    ``NativeLoads ``nativeLoads_proven ``NativeLoadsReasonable ``nativeLoads_weaken ``nativeLoads_reasonable,
  entry "hashing-signed-left-shift-reverses-direction" "199"
    "A negative native shift count selects right shift with the unsigned magnitude."
    ["_hash_shl!"] ``SignedShift ``signedShift_proven ``SignedShiftReasonable ``signedShift_weaken ``signedShift_reasonable,
  entry "hashing-float32-exact-integer-coherence" "183"
    "Equal widened Float32 values hash alike; values exactly equal to a signed integer in range use that integer's hash."
    ["hash(::Float32, ::UInt)"] ``Float32Hash ``float32Hash_proven ``Float32HashReasonable
    ``float32Hash_weaken ``float32Hash_reasonable,
  entry "hashing-type-runtime-identity-coherence" "45"
    "Type hashes agree when runtime hashes agree at a common seed or a seed adjustment cancels the runtime-hash difference."
    ["hash(::Type, ::UInt)"] ``TypeHashConsistency ``typeHashConsistency_proven ``TypeHashConsistencyReasonable
    ``typeHashConsistency_weaken ``typeHashConsistency_reasonable
]

end JuliaLean.Proofs.base.hashing.ExtendedContracts
