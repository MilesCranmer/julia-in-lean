import JuliaLean.Proofs.base.int
import JuliaLean.Proofs.base.multidimensional.cartesian_contracts_native
import JuliaLean.Proofs.base.multidimensional.native_iteration_contracts
import JuliaLean.Proofs.base.multidimensional.atomic_protocol

namespace JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic1

open JuliaLean JuliaLean.base.multidimensional JuliaLean.C

/-! ## 1. `multidimensional-colexicographic-order` -/

section Colexicographic

open JuliaLean.base.multidimensional.Models1Group5

private theorem islessShort_coord_iff :
    ∀ (xs ys : CI), xs.length = ys.length →
      (JuliaLean.base.tuple.islessShort coordinateTupleOps xs ys = true ↔
        ∃ (i : Nat) (x y : I64), i < xs.length ∧
          xs[i]? = some x ∧ ys[i]? = some y ∧ x.val < y.val ∧
          ∀ p : Nat, p < i → xs[p]? = ys[p]?)
  | [], [], _ => by
      constructor
      · intro h
        unfold JuliaLean.base.tuple.islessShort JuliaLean.base.tuple.islessEmptyEmpty at h
        cases h
      · rintro ⟨i, _, _, hi, _⟩
        simp at hi
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen
  | a :: xs, b :: ys, hlen => by
      have htail : xs.length = ys.length := by simpa using hlen
      unfold JuliaLean.base.tuple.islessShort
      change (JuliaLean.base.int.lt a b ||
        (JuliaLean.base.int.eq a b &&
          JuliaLean.base.tuple.islessShort coordinateTupleOps xs ys)) = true ↔ _
      rw [JuliaLean.Proofs.base.int.lt_eq, JuliaLean.Proofs.base.int.eq_eq]
      constructor
      · intro h
        rcases Bool.or_eq_true_iff.mp h with hlt | hrest
        · have hlt' : a.val < b.val := of_decide_eq_true hlt
          exact ⟨0, a, b, by simp, rfl, rfl, hlt', fun p hp => by omega⟩
        · rcases Bool.and_eq_true_iff.mp hrest with ⟨heq, hsub⟩
          have heq' : a = b := Subtype.ext (of_decide_eq_true heq)
          obtain ⟨i, x, y, hi, hx, hy, hxy, hpref⟩ :=
            (islessShort_coord_iff xs ys htail).mp hsub
          refine ⟨i + 1, x, y, by simp; omega, hx, hy, hxy, ?_⟩
          intro p hp
          cases p with
          | zero => simp [heq']
          | succ p => exact hpref p (by omega)
      · rintro ⟨i, x, y, hi, hx, hy, hxy, hpref⟩
        cases i with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
            subst hx; subst hy
            rw [decide_eq_true hxy, Bool.true_or]
        | succ i =>
            have h0 := hpref 0 (by omega)
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
            have hltFalse : decide (a.val < b.val) = false :=
              decide_eq_false (by rw [h0]; omega)
            have heqTrue : decide (a.val = b.val) = true :=
              decide_eq_true (by rw [h0])
            rw [hltFalse, heqTrue, Bool.false_or, Bool.true_and]
            apply (islessShort_coord_iff xs ys htail).mpr
            refine ⟨i, x, y, by simpa using hi, hx, hy, hxy, ?_⟩
            intro p hp
            exact hpref (p + 1) (by omega)

private theorem islessLong_coord_eq_short (xs ys : CI) (hlen : xs.length = ys.length) :
    ∀ (k i : Nat), i + k = xs.length →
      JuliaLean.base.tuple.islessLong coordinateTupleOps xs ys i k =
        JuliaLean.base.tuple.islessShort coordinateTupleOps (xs.drop i) (ys.drop i)
  | 0, i, hik => by
      have hi1 : xs.length ≤ i := by omega
      have hi2 : ys.length ≤ i := by omega
      rw [List.drop_eq_nil_of_le hi1, List.drop_eq_nil_of_le hi2]
      unfold JuliaLean.base.tuple.islessLong JuliaLean.base.tuple.islessShort
        JuliaLean.base.tuple.islessEmptyEmpty
      rw [hlen]
      simp
  | k + 1, i, hik => by
      have hi1 : i < xs.length := by omega
      have hi2 : i < ys.length := by omega
      unfold JuliaLean.base.tuple.islessLong
      rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2]
      rw [List.drop_eq_getElem_cons hi1, List.drop_eq_getElem_cons hi2]
      unfold JuliaLean.base.tuple.islessShort
      change (if !JuliaLean.base.int.eq xs[i] ys[i] then JuliaLean.base.int.lt xs[i] ys[i]
          else JuliaLean.base.tuple.islessLong coordinateTupleOps xs ys (i + 1) k) =
        (JuliaLean.base.int.lt xs[i] ys[i] ||
          (JuliaLean.base.int.eq xs[i] ys[i] &&
            JuliaLean.base.tuple.islessShort coordinateTupleOps (xs.drop (i + 1)) (ys.drop (i + 1))))
      rw [islessLong_coord_eq_short xs ys hlen k (i + 1) (by omega)]
      rw [JuliaLean.Proofs.base.int.lt_eq, JuliaLean.Proofs.base.int.eq_eq]
      by_cases heq : xs[i].val = ys[i].val
      · have hlt : decide (xs[i].val < ys[i].val) = false := decide_eq_false (by omega)
        simp [heq, hlt]
      · simp [heq]

private theorem islessTuple_coord_eq_short (xs ys : CI) (hlen : xs.length = ys.length) :
    JuliaLean.base.tuple.islessTuple coordinateTupleOps xs ys =
      JuliaLean.base.tuple.islessShort coordinateTupleOps xs ys := by
  unfold JuliaLean.base.tuple.islessTuple
  split
  · rw [hlen, Nat.min_self]
    have h := islessLong_coord_eq_short xs ys hlen ys.length 0 (by omega)
    simpa using h
  · rfl

theorem colexicographicOrderCorrect_proven :
    Models1Group5.ColexicographicOrderCorrect := by
  intro a b _ hlen
  unfold less cartesianIsless
  have hrevLen : a.reverse.length = b.reverse.length := by simp [hlen]
  rw [islessTuple_coord_eq_short a.reverse b.reverse hrevLen]
  rw [islessShort_coord_iff a.reverse b.reverse hrevLen]
  constructor
  · rintro ⟨i, x, y, hi, hx, hy, hxy, hpref⟩
    have hilen : i < a.length := by simpa using hi
    have hrevA : a.reverse[i]? = a[a.length - 1 - i]? := by
      rw [List.getElem?_reverse (by simpa using hilen)]
    have hrevB : b.reverse[i]? = b[a.length - 1 - i]? := by
      rw [List.getElem?_reverse (by omega), hlen]
    rw [hrevA] at hx
    rw [hrevB] at hy
    refine ⟨a.length - 1 - i, x, y, by omega, hx, hy, hxy, ?_⟩
    intro j hkj hjlen
    have hp : a.length - 1 - j < i := by omega
    have h0 := hpref (a.length - 1 - j) hp
    have hrA : a.reverse[a.length - 1 - j]? = a[j]? := by
      rw [List.getElem?_reverse (by omega)]
      congr 1; omega
    have hrB : b.reverse[a.length - 1 - j]? = b[j]? := by
      rw [List.getElem?_reverse (by omega)]
      congr 1; omega
    rw [hrA, hrB] at h0
    exact h0
  · rintro ⟨k, x, y, hk, hx, hy, hxy, hsuf⟩
    refine ⟨a.length - 1 - k, x, y, by simp; omega, ?_, ?_, hxy, ?_⟩
    · rw [List.getElem?_reverse (by omega)]
      have heq : a.length - 1 - (a.length - 1 - k) = k := by omega
      rw [heq]; exact hx
    · rw [List.getElem?_reverse (by omega)]
      have heq : b.length - 1 - (a.length - 1 - k) = k := by omega
      rw [heq]; exact hy
    · intro p hp
      have hjlt : a.length - 1 - p < a.length := by omega
      have hkj : k < a.length - 1 - p := by omega
      rw [List.getElem?_reverse (by omega), List.getElem?_reverse (by omega), hlen]
      rw [← hlen]
      exact hsuf (a.length - 1 - p) hkj hjlt

end Colexicographic

/-! ## 2. `multidimensional-hash-seed-injective` -/

section HashSeed

open JuliaLean.base.multidimensional.Models1Group5

private abbrev B64 := BitVec IntTy.u64.bits

private theorem fromJInt_toJInt_u64 (b : B64) :
    fromJInt (toJInt .u64 b) = b := by
  have hval : (toJInt .u64 b).val = (b.toNat : Int) := by
    rw [JuliaLean.Proofs.base.int.toJInt_val]
    simp only [IntTy.signed, Bool.false_eq_true, ↓reduceIte]
    apply wrapInt_of_inRange .u64
    change 0 ≤ (b.toNat : Int) ∧ (b.toNat : Int) ≤ 18446744073709551615
    have hlt : b.toNat < 2 ^ 64 := b.isLt
    omega
  apply BitVec.eq_of_toNat_eq
  unfold fromJInt
  rw [hval, BitVec.toNat_ofInt]
  have hlt : b.toNat < 2 ^ IntTy.u64.bits := b.isLt
  rw [← Int.natCast_emod, Nat.mod_eq_of_lt hlt, Int.toNat_natCast]

private theorem u64_ext_fromJInt {a b : JInt .u64} (h : fromJInt a = fromJInt b) : a = b := by
  have ha := JuliaLean.Proofs.base.int.toJInt_fromJInt a
  have hb := JuliaLean.Proofs.base.int.toJInt_fromJInt b
  rw [← ha, ← hb, h]

private theorem nat_xorshift_inv (k n : Nat) (hk : 32 ≤ k) (hn : n < 2 ^ 64) :
    let m := n ^^^ (n / 2 ^ k)
    m ^^^ (m / 2 ^ k) = n := by
  intro m
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  dsimp only [m]
  rw [Nat.testBit_xor, Nat.testBit_xor, ← Nat.shiftRight_eq_div_pow,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  have hzero : n.testBit (k + (k + i)) = false := by
    apply Nat.testBit_lt_two_pow
    have hpow : 2 ^ 64 ≤ 2 ^ (k + (k + i)) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [hzero, Bool.xor_false, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private theorem b64_xorshift_toNat (k : Nat) (x : B64) :
    (x ^^^ BitVec.ofNat IntTy.u64.bits (x.toNat / 2 ^ k)).toNat =
      x.toNat ^^^ (x.toNat / 2 ^ k) := by
  have hdiv : x.toNat / 2 ^ k < 2 ^ IntTy.u64.bits :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv]

private theorem b64_xorshift_inv (k : Nat) (hk : 32 ≤ k) (b : B64) :
    let f : B64 → B64 := fun x => x ^^^ BitVec.ofNat IntTy.u64.bits (x.toNat / 2 ^ k)
    f (f b) = b := by
  intro f
  apply BitVec.eq_of_toNat_eq
  change (f b ^^^ BitVec.ofNat IntTy.u64.bits ((f b).toNat / 2 ^ k)).toNat = b.toNat
  rw [b64_xorshift_toNat k (f b)]
  dsimp only [f]
  rw [b64_xorshift_toNat k b]
  exact nat_xorshift_inv k b.toNat hk b.isLt

private theorem shr_Int_u64_const (x : JInt .u64) (k : Nat) (hk : k < 64) :
    fromJInt (JuliaLean.base.int.shr_Int x (int (k : Int))) =
      BitVec.ofNat IntTy.u64.bits ((fromJInt x).toNat / 2 ^ k) := by
  have hkval : (int (k : Int)).val = (k : Int) := by
    apply wrapInt_of_inRange .i64
    change -9223372036854775808 ≤ (k : Int) ∧ (k : Int) ≤ 9223372036854775807
    omega
  have hle : JuliaLean.base.int.le_BitSigned (JuliaLean.base.int.lit .i64 0) (int (k : Int)) = true := by
    rw [JuliaLean.Proofs.base.int.le_zero_eq, hkval]
    exact decide_eq_true (by omega)
  have huval : (JuliaLean.base.int.unsigned (int (k : Int))).val = (k : Int) := by
    unfold JuliaLean.base.int.unsigned
    have hrem := JuliaLean.Proofs.base.int.remT_val .u64 (int (k : Int))
    rw [hkval] at hrem
    change (JuliaLean.base.int.remT .u64 (int (k : Int))).val = (k : Int)
    rw [hrem]
    exact wrapInt_of_inRange .u64 (k : Int) (by
      change 0 ≤ (k : Int) ∧ (k : Int) ≤ 18446744073709551615; omega)
  have huNat : (fromJInt (JuliaLean.base.int.unsigned (int (k : Int)))).toNat = k := by
    have h1 := JuliaLean.Proofs.base.int.fromJInt_toNat_unsigned
      (JuliaLean.base.int.unsigned (int (k : Int))) rfl
    rw [huval] at h1
    omega
  unfold JuliaLean.base.int.shr_Int JuliaLean.base.int.ifelse
  rw [hle, if_pos rfl]
  unfold JuliaLean.base.int.shrU
  simp only [IntTy.signed, Bool.false_eq_true, ↓reduceIte]
  unfold JuliaLean.base.int.shr_BitUnsigned_BitUnsigned JuliaLean.base.int.lshr_int
  rw [fromJInt_toJInt_u64]
  unfold jlLshrInt
  rw [huNat]
  have hnotge : ¬ (k ≥ IntTy.u64.bits) := by change ¬ (k ≥ 64); omega
  rw [if_neg hnotge]

private theorem xorshift_u64_injective (k : Nat) (hk1 : 32 ≤ k) (hk2 : k < 64) :
    Function.Injective (fun x : JInt .u64 =>
      JuliaLean.base.int.bxor x (JuliaLean.base.int.shr_Int x (int (k : Int)))) := by
  intro a b h
  apply u64_ext_fromJInt
  have hf : ∀ z : JInt .u64,
      fromJInt (JuliaLean.base.int.bxor z (JuliaLean.base.int.shr_Int z (int (k : Int)))) =
        fromJInt z ^^^ BitVec.ofNat IntTy.u64.bits ((fromJInt z).toNat / 2 ^ k) := by
    intro z
    unfold JuliaLean.base.int.bxor JuliaLean.base.int.xor_int jlXorInt
    rw [fromJInt_toJInt_u64, shr_Int_u64_const z k hk2]
  dsimp only at h
  have hbv : fromJInt a ^^^ BitVec.ofNat IntTy.u64.bits ((fromJInt a).toNat / 2 ^ k) =
      fromJInt b ^^^ BitVec.ofNat IntTy.u64.bits ((fromJInt b).toNat / 2 ^ k) := by
    rw [← hf a, ← hf b, h]
  have ha := b64_xorshift_inv k hk1 (fromJInt a)
  have hb := b64_xorshift_inv k hk1 (fromJInt b)
  dsimp only at ha hb
  rw [← ha, ← hb, hbv]

private theorem mulWrap_u64_right_injective (c cinv : JInt .u64)
    (hinv : fromJInt c * fromJInt cinv = BitVec.ofNat IntTy.u64.bits 1) :
    Function.Injective (fun x : JInt .u64 => JuliaLean.base.int.mulWrap x c) := by
  intro a b h
  apply u64_ext_fromJInt
  have hbv : fromJInt a * fromJInt c = fromJInt b * fromJInt c := by
    have h1 := congrArg fromJInt h
    unfold JuliaLean.base.int.mulWrap JuliaLean.base.int.mul_int jlMulInt at h1
    rw [fromJInt_toJInt_u64, fromJInt_toJInt_u64] at h1
    exact h1
  calc fromJInt a = fromJInt a * BitVec.ofNat IntTy.u64.bits 1 := (BitVec.mul_one _).symm
    _ = fromJInt a * (fromJInt c * fromJInt cinv) := by rw [hinv]
    _ = (fromJInt a * fromJInt c) * fromJInt cinv := (BitVec.mul_assoc _ _ _).symm
    _ = (fromJInt b * fromJInt c) * fromJInt cinv := by rw [hbv]
    _ = fromJInt b * (fromJInt c * fromJInt cinv) := BitVec.mul_assoc _ _ _
    _ = fromJInt b * BitVec.ofNat IntTy.u64.bits 1 := by rw [hinv]
    _ = fromJInt b := BitVec.mul_one _

private theorem hashLinear64_injective (x : JInt .u64) :
    Function.Injective (fun seed : JInt .u64 => hashLinear64 x seed) := by
  intro a b h
  apply u64_ext_fromJInt
  have h1 := congrArg fromJInt h
  unfold hashLinear64 JuliaLean.base.int.subWrap JuliaLean.base.int.mulWrap
    JuliaLean.base.int.sub_int JuliaLean.base.int.mul_int jlSubInt jlMulInt at h1
  rw [fromJInt_toJInt_u64, fromJInt_toJInt_u64, fromJInt_toJInt_u64, fromJInt_toJInt_u64] at h1
  have hmul : fromJInt (JInt.lit .u64 3) * fromJInt a =
      fromJInt (JInt.lit .u64 3) * fromJInt b := by
    have h2 := congrArg (· + fromJInt x) h1
    simpa [BitVec.sub_add_cancel] using h2
  have hinv : BitVec.ofNat IntTy.u64.bits 0xaaaaaaaaaaaaaaab * fromJInt (JInt.lit .u64 3) =
      BitVec.ofNat IntTy.u64.bits 1 := by
    apply BitVec.eq_of_toNat_eq
    decide
  calc fromJInt a = BitVec.ofNat IntTy.u64.bits 1 * fromJInt a := (BitVec.one_mul _).symm
    _ = (BitVec.ofNat IntTy.u64.bits 0xaaaaaaaaaaaaaaab * fromJInt (JInt.lit .u64 3)) * fromJInt a := by rw [hinv]
    _ = BitVec.ofNat IntTy.u64.bits 0xaaaaaaaaaaaaaaab * (fromJInt (JInt.lit .u64 3) * fromJInt a) := BitVec.mul_assoc _ _ _
    _ = BitVec.ofNat IntTy.u64.bits 0xaaaaaaaaaaaaaaab * (fromJInt (JInt.lit .u64 3) * fromJInt b) := by rw [hmul]
    _ = (BitVec.ofNat IntTy.u64.bits 0xaaaaaaaaaaaaaaab * fromJInt (JInt.lit .u64 3)) * fromJInt b := (BitVec.mul_assoc _ _ _).symm
    _ = BitVec.ofNat IntTy.u64.bits 1 * fromJInt b := by rw [hinv]
    _ = fromJInt b := BitVec.one_mul _

private theorem hashFinal64_injective : Function.Injective hashFinal64 := by
  have h1 := xorshift_u64_injective 32 (by omega) (by omega)
  have h2 : Function.Injective (fun x : JInt .u64 =>
      JuliaLean.base.int.mulWrap x (JInt.lit .u64 0x63652a4cd374b267)) :=
    mulWrap_u64_right_injective (JInt.lit .u64 0x63652a4cd374b267)
      (JInt.lit .u64 0x68afd03a24c84957) (by apply BitVec.eq_of_toNat_eq; decide)
  have h3 := xorshift_u64_injective 33 (by omega) (by omega)
  intro a b h
  exact h1 (h2 (h3 h))

private theorem hashSigned64_injective (x : I64) :
    Function.Injective (fun seed : JInt .u64 => hashSigned64 x seed) := by
  intro a b h
  exact hashLinear64_injective _ (hashFinal64_injective h)

private theorem foldl_injective {α β : Type} (f : β → α → β)
    (hf : ∀ x, Function.Injective (fun acc => f acc x)) :
    ∀ (xs : List α), Function.Injective (fun init => xs.foldl f init)
  | [], _, _, h => h
  | x :: xs, a, b, h => hf x (foldl_injective f hf xs h)

private theorem seed_xor_injective :
    Function.Injective (fun h : JInt .u64 =>
      JInt.wrap .u64 (Int.ofNat (Nat.xor h.val.toNat 0xd60ca92f8284b8b0))) := by
  intro a b h
  have ha_lo : 0 ≤ a.val := a.property.1
  have ha_hi : a.val.toNat < 2 ^ 64 := by
    have := a.property.2
    change a.val ≤ 18446744073709551615 at this
    omega
  have hb_lo : 0 ≤ b.val := b.property.1
  have hb_hi : b.val.toNat < 2 ^ 64 := by
    have := b.property.2
    change b.val ≤ 18446744073709551615 at this
    omega
  have hc_lt : 0xd60ca92f8284b8b0 < 2 ^ 64 := by decide
  have hxa : Nat.xor a.val.toNat 0xd60ca92f8284b8b0 < 2 ^ 64 :=
    Nat.xor_lt_two_pow ha_hi hc_lt
  have hxb : Nat.xor b.val.toNat 0xd60ca92f8284b8b0 < 2 ^ 64 :=
    Nat.xor_lt_two_pow hb_hi hc_lt
  have hval := congrArg Subtype.val h
  have hwa : (JInt.wrap .u64 (Int.ofNat (Nat.xor a.val.toNat 0xd60ca92f8284b8b0))).val =
      Int.ofNat (Nat.xor a.val.toNat 0xd60ca92f8284b8b0) :=
    wrapInt_of_inRange .u64 _ (by
      rw [Int.ofNat_eq_natCast]
      change 0 ≤ ((Nat.xor a.val.toNat 0xd60ca92f8284b8b0 : Nat) : Int) ∧
        ((Nat.xor a.val.toNat 0xd60ca92f8284b8b0 : Nat) : Int) ≤ 18446744073709551615
      omega)
  have hwb : (JInt.wrap .u64 (Int.ofNat (Nat.xor b.val.toNat 0xd60ca92f8284b8b0))).val =
      Int.ofNat (Nat.xor b.val.toNat 0xd60ca92f8284b8b0) :=
    wrapInt_of_inRange .u64 _ (by
      rw [Int.ofNat_eq_natCast]
      change 0 ≤ ((Nat.xor b.val.toNat 0xd60ca92f8284b8b0 : Nat) : Int) ∧
        ((Nat.xor b.val.toNat 0xd60ca92f8284b8b0 : Nat) : Int) ≤ 18446744073709551615
      omega)
  rw [hwa, hwb] at hval
  have hnat : Nat.xor a.val.toNat 0xd60ca92f8284b8b0 =
      Nat.xor b.val.toNat 0xd60ca92f8284b8b0 := Int.ofNat.inj hval
  have hnat' : a.val.toNat = b.val.toNat := by
    have hx := congrArg (fun n => Nat.xor n 0xd60ca92f8284b8b0) hnat
    simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using hx
  exact Subtype.ext (by omega)

theorem hashSeedInjective_proven : Models1Group5.HashSeedInjective := by
  intro index _ a b
  constructor
  · intro h
    unfold hashCoordinates cartesianHash at h
    exact seed_xor_injective (foldl_injective (fun h i => hashSigned64 i h) hashSigned64_injective index h)
  · intro h
    rw [h]

end HashSeed

/-! ## 3. `multidimensional-prechecked-unit-successor` -/

section PrecheckedUnit

open JuliaLean.base.multidimensional.Models1Group6.NativePrechecked
open JuliaLean.Proofs.base.multidimensional.Models1Group6.NativePrechecked

private abbrev NPAdd := JuliaLean.base.multidimensional.Models1Group6.NativePrechecked.add
private abbrev NPStep := JuliaLean.base.multidimensional.Models1Group6.NativePrechecked.step
private abbrev NPEl := JuliaLean.base.multidimensional.Models1Group6.NativePrechecked.elementType
private abbrev NPConv := JuliaLean.base.multidimensional.Models1Group6.NativePrechecked.convert

private theorem bitStep_val {R : Type} (type : IntTy) (range : R) :
    (bitStep type range).val = 1 := by
  unfold bitStep JuliaLean.base.range.step_AbstractUnitRange
  change (JuliaLean.base.int.sub (JInt.lit type 1) (JuliaLean.base.int.lit type 0)).val = 1
  cases type <;> decide

private theorem remBool_val (type : IntTy) (value : Bool) :
    (JuliaLean.base.int.rem_Bool_Type type value).val = if value then 1 else 0 := by
  cases type <;> cases value <;> decide

private theorem binop_eq_remT (op : {r : IntTy} → JInt r → JInt r → JInt r)
    {s t : IntTy} (x : JInt s) (y : JInt t) :
    JuliaLean.base.int.binop op x y =
      op (JuliaLean.base.int.remT (s.promote t) x)
        (JuliaLean.base.int.remT (s.promote t) y) := by
  unfold JuliaLean.base.int.binop JuliaLean.base.int.op_Integer
  split <;> rfl

private theorem add_bits_one (state : IntegerValue) (tt : IntTy) (one : JInt tt) (hone : one.val = 1) :
    NPAdd state (.bits tt one) =
      IntegerValue.bits (AdditionType (ValueType state) (.bits tt))
        (JInt.wrap (AdditionType (ValueType state) (.bits tt)) (ValueInteger state + 1)) := by
  cases state with
  | bits st sv =>
      simp only [NPAdd, JuliaLean.base.multidimensional.Models1Group6.NativePrechecked.add,
        ValueType, ValueInteger, AdditionType]
      congr 1
      apply Subtype.ext
      rw [binop_eq_remT]
      change (JuliaLean.base.int.add_int _ _).val = _
      rw [JuliaLean.Proofs.base.int.add_int_val, JuliaLean.Proofs.base.int.remT_val,
        JuliaLean.Proofs.base.int.remT_val, hone,
        JuliaLean.Proofs.base.int.wrapInt_add_left, JuliaLean.Proofs.base.int.wrapInt_add_right]
      rfl
  | boolean b =>
      simp only [NPAdd, JuliaLean.base.multidimensional.Models1Group6.NativePrechecked.add,
        ValueType, ValueInteger, AdditionType, JuliaLean.base.int.op_Integer]
      congr 1
      apply Subtype.ext
      change (JuliaLean.base.int.add_int _ _).val = _
      rw [JuliaLean.Proofs.base.int.add_int_val, remBool_val,
        JuliaLean.Proofs.base.int.remT_val, hone,
        JuliaLean.Proofs.base.int.wrapInt_add_right]
      rfl

private theorem add_bool_true (state : IntegerValue) :
    NPAdd state (.boolean true) =
      IntegerValue.bits (AdditionType (ValueType state) .boolean)
        (JInt.wrap (AdditionType (ValueType state) .boolean) (ValueInteger state + 1)) := by
  cases state with
  | bits st sv =>
      simp only [NPAdd, JuliaLean.base.multidimensional.Models1Group6.NativePrechecked.add,
        ValueType, ValueInteger, AdditionType, JuliaLean.base.int.op_Integer]
      congr 1
      apply Subtype.ext
      change (JuliaLean.base.int.add_int _ _).val = _
      rw [JuliaLean.Proofs.base.int.add_int_val, JuliaLean.Proofs.base.int.remT_val,
        remBool_val, if_pos rfl, JuliaLean.Proofs.base.int.wrapInt_add_left]
      rfl
  | boolean b =>
      cases b <;> decide

private theorem add_unitStep (range : UnitRangeFields) (state : IntegerValue) :
    NPAdd state (NPStep range) =
      IntegerValue.bits (AdditionType (ValueType state) (DeclaredElement range))
        (JInt.wrap (AdditionType (ValueType state) (DeclaredElement range))
          (ValueInteger state + 1)) := by
  cases range with
  | oneToBits type r =>
      exact add_bits_one state type (bitStep type r) (bitStep_val type r)
  | unitBits type r =>
      exact add_bits_one state type (bitStep type r) (bitStep_val type r)
  | oneToBool r =>
      exact add_bool_true state
  | unitBool r =>
      exact add_bool_true state
  | slice r =>
      exact add_bits_one state .i64 (bitStep .i64 (UnitRangeFields.slice r))
        (bitStep_val .i64 (UnitRangeFields.slice r))
  | identity r =>
      exact add_bits_one state .i64 (bitStep .i64 (UnitRangeFields.identity r))
        (bitStep_val .i64 (UnitRangeFields.identity r))

private theorem elementType_eq_declared (range : UnitRangeFields) :
    NPEl range = DeclaredElement range := by
  cases range <;> rfl

private theorem convert_checkedPair (target : IntegerType) (promoted : IntTy) (w : JInt promoted) :
    CheckedPairOutcome target w.val
      (do
        let next ← NPConv target (.bits promoted w)
        pure (next, next)) := by
  cases target with
  | bits tt =>
      unfold NPConv JuliaLean.base.multidimensional.Models1Group6.NativePrechecked.convert
      change CheckedPairOutcome (.bits tt) w.val
        (do
          let next ← (do
            let result ← JuliaLean.base.range.liftJl (JInt.convert _ tt w.val)
            pure (IntegerValue.bits tt result))
          pure (next, next))
      by_cases hfit : Fits (.bits tt) w.val
      · have hfit' : tt.min ≤ w.val ∧ w.val ≤ tt.max := hfit
        rw [JInt.convert, dif_pos hfit']
        simp only [JuliaLean.base.range.liftJl, bind, Except.bind, pure, Except.pure]
        exact ⟨rfl, hfit, rfl, rfl⟩
      · have hfit' : ¬ (tt.min ≤ w.val ∧ w.val ≤ tt.max) := hfit
        rw [JInt.convert, dif_neg hfit']
        simp only [JuliaLean.base.range.liftJl, bind, Except.bind, pure, Except.pure]
        exact hfit
  | boolean =>
      unfold NPConv JuliaLean.base.multidimensional.Models1Group6.NativePrechecked.convert
        JuliaLean.base.bool.boolFromReal
      have heq0 : JuliaLean.base.int.eq w (int 0) = decide (w.val = 0) := by
        rw [JuliaLean.Proofs.base.int.eq_eq]; rfl
      have heq1 : JuliaLean.base.int.eq w (int 1) = decide (w.val = 1) := by
        rw [JuliaLean.Proofs.base.int.eq_eq]; rfl
      by_cases h0 : w.val = 0
      · have hd0 : JuliaLean.base.int.eq w (int 0) = true := by rw [heq0]; exact decide_eq_true h0
        simp only [pure, Except.pure, hd0, JuliaLean.base.range.liftJl, bind, Except.bind]
        exact ⟨rfl, Or.inl h0, rfl, h0.symm⟩
      · have hd0 : JuliaLean.base.int.eq w (int 0) = false := by rw [heq0]; exact decide_eq_false h0
        by_cases h1 : w.val = 1
        · have hd1 : JuliaLean.base.int.eq w (int 1) = true := by rw [heq1]; exact decide_eq_true h1
          simp only [pure, Except.pure, hd0, hd1, JuliaLean.base.range.liftJl, bind, Except.bind]
          exact ⟨rfl, Or.inr h1, rfl, h1.symm⟩
        · have hd1 : JuliaLean.base.int.eq w (int 1) = false := by rw [heq1]; exact decide_eq_false h1
          simp only [pure, Except.pure, hd0, hd1, JuliaLean.base.range.liftJl, bind, Except.bind,
            CheckedPairOutcome, Fits]
          intro hor
          rcases hor with hw | hw
          · exact h0 hw
          · exact h1 hw

theorem unitSuccessorArithmetic_proven : UnitSuccessorArithmetic := by
  intro range state
  unfold unitNext
  change CheckedPairOutcome (DeclaredElement range) _ (do
    let next ← NPConv (NPEl range) (NPAdd state (NPStep range))
    pure (next, next))
  rw [elementType_eq_declared, add_unitStep]
  exact convert_checkedPair (DeclaredElement range)
    (AdditionType (ValueType state) (DeclaredElement range))
    (JInt.wrap (AdditionType (ValueType state) (DeclaredElement range)) (ValueInteger state + 1))

end PrecheckedUnit

/-! ## 4 & 5. `multidimensional-atomic-length-reads` and `multidimensional-atomic-primitive-order` -/

section AtomicProtocols

open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.Proofs.base.multidimensional.Models1Group6.AtomicProtocol

private theorem observe_pure {S A : Type} (v : A) (s : S) :
    observe (pure v : Effects S A) s = (.ok v, s) := rfl

private theorem observe_bind {S A B : Type} (a : Effects S A) (f : A → Effects S B) (s : S) :
    observe (a >>= f) s =
      match observe a s with
      | (.error e, s') => (.error e, s')
      | (.ok v, s') => observe (f v) s' := by
  simp only [observe, ExceptT.run, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
    StateT.bind, Pure.pure, StateT.pure]
  cases a s with
  | mk r s' => cases r <;> rfl

private theorem observe_preserveCounter {S A : Type} (a : Effects S A) (s : S) (n : Nat) :
    observe (preserveCounter a) (s, n) =
      let p := observe a s
      (p.1, (p.2, n)) := rfl

private theorem observe_countLengthRead {S A : Type} (a : Effects S A) (s : S) (n : Nat) :
    observe (countLengthRead a) (s, n) =
      let p := observe a s
      (p.1, (p.2, n + 1)) := rfl

private theorem observe_atomicScalar_counter
    {State Memory Pointer Element Value Expected Operation Output : Type}
    (runtime : AtomicRuntime (Effects State)
      Memory Pointer Element Value Expected Operation Output)
    (boundsChecking : Bool) (memory : Memory)
    (request : AtomicRequest Value Expected Operation) (index : I64)
    (s : State) (n : Nat) :
    observe (atomicScalarClosed (counterRuntime runtime) boundsChecking memory request index) (s, n) =
      let p := observe (atomicScalarClosed runtime boundsChecking memory request index) s
      (p.1, (p.2, n)) := by
  cases request with
  | get order =>
      unfold atomicScalarClosed JuliaLean.base.genericmemory.getindexAtomic
      simp only [observe_bind, counterRuntime, observe_preserveCounter]
      cases observe (runtime.memoryrefAt memory index) s with
      | mk r s' => cases r <;> rfl
  | set order value =>
      unfold atomicScalarClosed JuliaLean.base.genericmemory.setindexAtomic
        JuliaLean.base.genericmemory.setindexAtomicChecked
      simp only [observe_bind, counterRuntime, observe_preserveCounter]
      cases observe (runtime.memoryrefAt memory index) s with
      | mk r s' =>
          cases r with
          | error e => rfl
          | ok ref =>
              cases runtime.castElement value with
              | some v => simp only [pure_bind, observe_preserveCounter]
              | none =>
                  simp only [observe_bind, observe_preserveCounter]
                  cases observe (runtime.convertElement value) s' with
                  | mk r2 s'' => cases r2 <;> simp [pure_bind, observe_pure, observe_preserveCounter]
  | setOnce success failure value =>
      unfold atomicScalarClosed JuliaLean.base.genericmemory.setindexonceAtomic
        JuliaLean.base.genericmemory.setindexonceAtomicChecked
      simp only [observe_bind, counterRuntime, observe_preserveCounter]
      cases observe (runtime.memoryrefAt memory index) s with
      | mk r s' =>
          cases r with
          | error e => rfl
          | ok ref =>
              cases runtime.castElement value with
              | some v => simp only [pure_bind, observe_preserveCounter]
              | none =>
                  simp only [observe_bind, observe_preserveCounter]
                  cases observe (runtime.convertElement value) s' with
                  | mk r2 s'' => cases r2 <;> simp [pure_bind, observe_pure, observe_preserveCounter]
  | modify order op value =>
      unfold atomicScalarClosed JuliaLean.base.genericmemory.modifyindexAtomic
      simp only [observe_bind, counterRuntime, observe_preserveCounter]
      cases observe (runtime.memoryrefAt memory index) s with
      | mk r s' => cases r <;> rfl
  | swap order value =>
      unfold atomicScalarClosed JuliaLean.base.genericmemory.swapindexAtomic
        JuliaLean.base.genericmemory.swapindexAtomicChecked
      simp only [observe_bind, counterRuntime, observe_preserveCounter]
      cases observe (runtime.memoryrefAt memory index) s with
      | mk r s' =>
          cases r with
          | error e => rfl
          | ok ref =>
              cases runtime.castElement value with
              | some v => simp only [pure_bind, observe_preserveCounter]
              | none =>
                  simp only [observe_bind, observe_preserveCounter]
                  cases observe (runtime.convertElement value) s' with
                  | mk r2 s'' => cases r2 <;> simp [pure_bind, observe_pure, observe_preserveCounter]
  | replace success failure expected desired =>
      unfold atomicScalarClosed JuliaLean.base.genericmemory.replaceindexAtomic
        JuliaLean.base.genericmemory.replaceindexAtomicChecked
      simp only [observe_bind, counterRuntime, observe_preserveCounter]
      cases observe (runtime.memoryrefAt memory index) s with
      | mk r s' =>
          cases r with
          | error e => rfl
          | ok ref =>
              cases runtime.castElement desired with
              | some v => simp only [pure_bind, observe_preserveCounter]
              | none =>
                  simp only [observe_bind, observe_preserveCounter]
                  cases observe (runtime.convertElement desired) s' with
                  | mk r2 s'' => cases r2 <;> simp [pure_bind, observe_pure, observe_preserveCounter]

private theorem atomicEmptyLinearIndex_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    {Memory : Type} (readLengthField : Memory → m I64) (memory : Memory) :
    atomicEmptyLinearIndex readLengthField memory =
      (do let _ ← readLengthField memory; pure (int 1)) := by
  unfold atomicEmptyLinearIndex JuliaLean.base.indices.first_LinearIndices_1
    JuliaLean.base.range.first_OneTo JuliaLean.base.range.JOneunit.oneunit
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, pure_bind]

private theorem observe_atomicNativeIntegersFields_counter
    {State Memory Pointer Element Value Expected Operation Output : Type}
    (runtime : AtomicRuntime (Effects State)
      Memory Pointer Element Value Expected Operation Output)
    (memoryType : JuliaLean.base.genericmemory.GenericMemoryType)
    (boundsChecking : Bool) (memory : Memory)
    (request : AtomicRequest Value Expected Operation)
    (coords : CI) (initial : State) :
    observe (atomicNativeIntegersFields (counterRuntime runtime)
        memoryType boundsChecking memory request coords) (initial, 0) =
      let p := observe (atomicNativeIntegersFields runtime
        memoryType boundsChecking memory request coords) initial
      (p.1, (p.2, if coords.isEmpty then 1 else 0)) := by
  cases coords with
  | nil =>
      unfold atomicNativeIntegersFields
      simp only [List.isEmpty_nil, ↓reduceIte, JuliaLean.base.indices.to_indices_A_Tuple0,
        JuliaLean.base.genericmemory.indexStyle, atomicEmptyLinearIndex_eq,
        observe_bind, observe_pure]
      have hread : (counterRuntime runtime).readLengthField memory =
          countLengthRead (runtime.readLengthField memory) := rfl
      rw [hread, observe_countLengthRead]
      cases observe (runtime.readLengthField memory) initial with
      | mk r s' =>
          cases r with
          | error e => rfl
          | ok _ =>
              exact observe_atomicScalar_counter runtime boundsChecking memory request (int 1) s' 1
  | cons c cs =>
      unfold atomicNativeIntegersFields
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        JuliaLean.base.indices.to_indices_A_Ints, JuliaLean.base.genericmemory.indexStyle,
        JuliaLean.base.abstractarray.toLinearVector, observe_bind, observe_pure]
      exact observe_atomicScalar_counter runtime boundsChecking memory request c initial 0

theorem lengthReadAccounting_proven : LengthReadAccounting := by
  intro State Memory Pointer Element Value Expected Operation Output
    runtime memoryType boundsChecking memory request indices initial
  constructor
  · unfold atomicCartesianClosed cartesianToTuple
    cases hcoords : indices.coordinates with
    | nil =>
        simpa [hcoords] using observe_atomicNativeIntegersFields_counter runtime
          memoryType boundsChecking memory request [] initial
    | cons c cs =>
        cases cs with
        | nil =>
            simpa [hcoords] using observe_atomicScalar_counter runtime boundsChecking memory request c initial 0
        | cons d ds =>
            simpa [hcoords] using observe_atomicNativeIntegersFields_counter runtime
              memoryType boundsChecking memory request (c :: d :: ds) initial
  · unfold atomicNativeIntegers
    exact observe_atomicNativeIntegersFields_counter runtime memoryType boundsChecking memory
      request indices.coordinates initial

private def expectedFrom (failureAt : Option Nat) (ret : I64) (pref rem : List Event) :
    Except Error I64 × List Event :=
  match failureAt with
  | some pos =>
      if pos < (pref ++ rem).length then (.error probeError, (pref ++ rem).take (pos + 1))
      else (.ok ret, pref ++ rem)
  | none => (.ok ret, pref ++ rem)

private theorem expectedFrom_nil (failureAt : Option Nat) (ret : I64) (evs : List Event) :
    expectedFrom failureAt ret [] evs =
      match failureAt with
      | some position =>
          if position < evs.length then (.error probeError, evs.take (position + 1))
          else (.ok ret, evs)
      | none => (.ok ret, evs) := by
  unfold expectedFrom
  simp only [List.nil_append]

private theorem expectedFrom_step (failureAt : Option Nat) (ret : I64) {V : Type}
    (e : Event) (v : V) (pref rem : List Event)
    (hpref : ∀ p, failureAt = some p → pref.length ≤ p)
    (f : V → Effects (List Event) I64)
    (hf : ∀ (hnext : ∀ p, failureAt = some p → (pref ++ [e]).length ≤ p),
      observe (f v) (pref ++ [e]) = expectedFrom failureAt ret (pref ++ [e]) rem) :
    observe (record failureAt e v >>= f) pref = expectedFrom failureAt ret pref (e :: rem) := by
  rw [observe_bind]
  have hrec : observe (record failureAt e v) pref =
      (if failureAt = some pref.length then Except.error probeError else Except.ok v, pref ++ [e]) := rfl
  rw [hrec]
  by_cases hfail : failureAt = some pref.length
  · rw [if_pos hfail]
    subst hfail
    unfold expectedFrom
    dsimp only
    have hlt : pref.length < (pref ++ e :: rem).length := by simp
    rw [if_pos hlt]
    congr 1
    have htake : (pref ++ e :: rem).take (pref.length + 1) = pref ++ [e] := by
      have : pref ++ e :: rem = (pref ++ [e]) ++ rem := by simp
      rw [this, List.take_append_of_le_length (by simp)]
      have hlen : (pref ++ [e]).length = pref.length + 1 := by simp
      rw [← hlen, List.take_length]
    exact htake.symm
  · rw [if_neg hfail]
    dsimp only
    have hnext : ∀ p, failureAt = some p → (pref ++ [e]).length ≤ p := by
      intro p hp
      have hle := hpref p hp
      have hne : p ≠ pref.length := fun heq => hfail (heq ▸ hp)
      simp only [List.length_append, List.length_singleton]
      omega
    rw [hf hnext]
    unfold expectedFrom
    have happ : (pref ++ [e]) ++ rem = pref ++ e :: rem := by simp
    rw [happ]

private theorem expectedFrom_last (failureAt : Option Nat) (ret : I64)
    (e : Event) (pref : List Event)
    (hpref : ∀ p, failureAt = some p → pref.length ≤ p) :
    observe (record failureAt e ret) pref = expectedFrom failureAt ret pref [e] := by
  have h := expectedFrom_step failureAt ret e ret pref [] hpref pure (fun hnext => by
    unfold expectedFrom
    cases failureAt with
    | none => simp [observe_pure]
    | some p =>
        dsimp only
        have hp := hnext p rfl
        simp only [List.length_append, List.length_singleton] at hp
        have hnot : ¬ (p < (pref ++ [e] ++ []).length) := by simp; omega
        rw [if_neg hnot]
        simp [observe_pure])
  simpa using h

private abbrev memRef (index : I64) : JuliaLean.base.genericmemory.GenericMemoryRef Unit I64 :=
  ⟨(), index⟩

private theorem observe_atomicScalar_recording (headerLength : I64)
    (castSucceeds boundsChecking : Bool) (failureAt : Option Nat)
    (request : AtomicRequest I64 I64 I64) (index : I64) (pref : List Event)
    (hpref : ∀ p, failureAt = some p → pref.length ≤ p) :
    observe (atomicScalarClosed (recordingRuntime headerLength castSucceeds failureAt)
        boundsChecking () request index) pref =
      expectedFrom failureAt index pref
        ([Event.reference index] ++
          (match ConversionArgument request with
            | none => []
            | some value => if castSucceeds then [] else [Event.converted value]) ++
          [AtomicEvent index castSucceeds boundsChecking request]) := by
  cases request with
  | get order =>
      unfold atomicScalarClosed JuliaLean.base.genericmemory.getindexAtomic
      simp only [recordingRuntime, ConversionArgument, AtomicEvent, List.append_nil, List.cons_append, List.nil_append]
      refine expectedFrom_step failureAt index (.reference index) (memRef index) pref
        [.get index order boundsChecking] hpref _ (fun hnext => ?_)
      exact expectedFrom_last failureAt index (.get index order boundsChecking) (pref ++ [.reference index]) hnext
  | modify order op value =>
      unfold atomicScalarClosed JuliaLean.base.genericmemory.modifyindexAtomic
      simp only [recordingRuntime, ConversionArgument, AtomicEvent, List.append_nil, List.cons_append, List.nil_append]
      refine expectedFrom_step failureAt index (.reference index) (memRef index) pref
        [.modify index op value order boundsChecking] hpref _ (fun hnext => ?_)
      exact expectedFrom_last failureAt index (.modify index op value order boundsChecking)
        (pref ++ [.reference index]) hnext
  | set order value =>
      unfold atomicScalarClosed JuliaLean.base.genericmemory.setindexAtomic
        JuliaLean.base.genericmemory.setindexAtomicChecked
      cases castSucceeds with
      | true =>
          simp only [recordingRuntime, ConversionArgument, AtomicEvent, ↓reduceIte,
            List.append_nil, List.cons_append, List.nil_append]
          refine expectedFrom_step failureAt index (.reference index) (memRef index) pref
            [.set index value order boundsChecking] hpref _ (fun hnext => ?_)
          simp only [pure_bind]
          exact expectedFrom_last failureAt index (.set index value order boundsChecking)
            (pref ++ [.reference index]) hnext
      | false =>
          simp only [recordingRuntime, ConversionArgument, AtomicEvent, Bool.false_eq_true, ↓reduceIte,
            List.cons_append, List.nil_append]
          refine expectedFrom_step failureAt index (.reference index) (memRef index) pref
            [.converted value, .set index (JuliaLean.base.int.add value (int 1)) order boundsChecking]
            hpref _ (fun hnext => ?_)
          simp only [bind_assoc, pure_bind]
          refine expectedFrom_step failureAt index (.converted value)
            (JuliaLean.base.int.add value (int 1)) (pref ++ [.reference index])
            [.set index (JuliaLean.base.int.add value (int 1)) order boundsChecking] hnext _ (fun hnext2 => ?_)
          exact expectedFrom_last failureAt index
            (.set index (JuliaLean.base.int.add value (int 1)) order boundsChecking)
            ((pref ++ [.reference index]) ++ [.converted value]) hnext2
  | setOnce success failure value =>
      unfold atomicScalarClosed JuliaLean.base.genericmemory.setindexonceAtomic
        JuliaLean.base.genericmemory.setindexonceAtomicChecked
      cases castSucceeds with
      | true =>
          simp only [recordingRuntime, ConversionArgument, AtomicEvent, ↓reduceIte,
            List.append_nil, List.cons_append, List.nil_append]
          refine expectedFrom_step failureAt index (.reference index) (memRef index) pref
            [.setOnce index value success failure boundsChecking] hpref _ (fun hnext => ?_)
          simp only [pure_bind]
          exact expectedFrom_last failureAt index
            (.setOnce index value success failure boundsChecking)
            (pref ++ [.reference index]) hnext
      | false =>
          simp only [recordingRuntime, ConversionArgument, AtomicEvent, Bool.false_eq_true, ↓reduceIte,
            List.cons_append, List.nil_append]
          refine expectedFrom_step failureAt index (.reference index) (memRef index) pref
            [.converted value, .setOnce index (JuliaLean.base.int.add value (int 1)) success failure boundsChecking]
            hpref _ (fun hnext => ?_)
          simp only [bind_assoc, pure_bind]
          refine expectedFrom_step failureAt index (.converted value)
            (JuliaLean.base.int.add value (int 1)) (pref ++ [.reference index])
            [.setOnce index (JuliaLean.base.int.add value (int 1)) success failure boundsChecking]
            hnext _ (fun hnext2 => ?_)
          exact expectedFrom_last failureAt index
            (.setOnce index (JuliaLean.base.int.add value (int 1)) success failure boundsChecking)
            ((pref ++ [.reference index]) ++ [.converted value]) hnext2
  | swap order value =>
      unfold atomicScalarClosed JuliaLean.base.genericmemory.swapindexAtomic
        JuliaLean.base.genericmemory.swapindexAtomicChecked
      cases castSucceeds with
      | true =>
          simp only [recordingRuntime, ConversionArgument, AtomicEvent, ↓reduceIte,
            List.append_nil, List.cons_append, List.nil_append]
          refine expectedFrom_step failureAt index (.reference index) (memRef index) pref
            [.swap index value order boundsChecking] hpref _ (fun hnext => ?_)
          simp only [pure_bind]
          exact expectedFrom_last failureAt index
            (.swap index value order boundsChecking)
            (pref ++ [.reference index]) hnext
      | false =>
          simp only [recordingRuntime, ConversionArgument, AtomicEvent, Bool.false_eq_true, ↓reduceIte,
            List.cons_append, List.nil_append]
          refine expectedFrom_step failureAt index (.reference index) (memRef index) pref
            [.converted value, .swap index (JuliaLean.base.int.add value (int 1)) order boundsChecking]
            hpref _ (fun hnext => ?_)
          simp only [bind_assoc, pure_bind]
          refine expectedFrom_step failureAt index (.converted value)
            (JuliaLean.base.int.add value (int 1)) (pref ++ [.reference index])
            [.swap index (JuliaLean.base.int.add value (int 1)) order boundsChecking]
            hnext _ (fun hnext2 => ?_)
          exact expectedFrom_last failureAt index
            (.swap index (JuliaLean.base.int.add value (int 1)) order boundsChecking)
            ((pref ++ [.reference index]) ++ [.converted value]) hnext2
  | replace success failure expected desired =>
      unfold atomicScalarClosed JuliaLean.base.genericmemory.replaceindexAtomic
        JuliaLean.base.genericmemory.replaceindexAtomicChecked
      cases castSucceeds with
      | true =>
          simp only [recordingRuntime, ConversionArgument, AtomicEvent, ↓reduceIte,
            List.append_nil, List.cons_append, List.nil_append]
          refine expectedFrom_step failureAt index (.reference index) (memRef index) pref
            [.replace index expected desired success failure boundsChecking] hpref _ (fun hnext => ?_)
          simp only [pure_bind]
          exact expectedFrom_last failureAt index
            (.replace index expected desired success failure boundsChecking)
            (pref ++ [.reference index]) hnext
      | false =>
          simp only [recordingRuntime, ConversionArgument, AtomicEvent, Bool.false_eq_true, ↓reduceIte,
            List.cons_append, List.nil_append]
          refine expectedFrom_step failureAt index (.reference index) (memRef index) pref
            [.converted desired,
              .replace index expected (JuliaLean.base.int.add desired (int 1)) success failure boundsChecking]
            hpref _ (fun hnext => ?_)
          simp only [bind_assoc, pure_bind]
          refine expectedFrom_step failureAt index (.converted desired)
            (JuliaLean.base.int.add desired (int 1)) (pref ++ [.reference index])
            [.replace index expected (JuliaLean.base.int.add desired (int 1)) success failure boundsChecking]
            hnext _ (fun hnext2 => ?_)
          exact expectedFrom_last failureAt index
            (.replace index expected (JuliaLean.base.int.add desired (int 1)) success failure boundsChecking)
            ((pref ++ [.reference index]) ++ [.converted desired]) hnext2

private theorem expectedProbeResult_eq (indices : AtomicIndexTuple)
    (castSucceeds boundsChecking : Bool) (request : AtomicRequest I64 I64 I64)
    (failureAt : Option Nat) :
    ExpectedProbeResult indices castSucceeds boundsChecking request failureAt =
      expectedFrom failureAt (indices.coordinates.head?.getD (int 1)) []
        (PlannedEvents indices castSucceeds boundsChecking request) :=
  (expectedFrom_nil failureAt _ _).symm

private theorem observe_atomicNativeIntegersFields_recording
    (memoryType : JuliaLean.base.genericmemory.GenericMemoryType)
    (indices : AtomicIndexTuple) (request : AtomicRequest I64 I64 I64)
    (headerLength : I64) (castSucceeds boundsChecking : Bool) (failureAt : Option Nat) :
    observe (atomicNativeIntegersFields (recordingRuntime headerLength castSucceeds failureAt)
        memoryType boundsChecking () request indices.coordinates) [] =
      ExpectedProbeResult indices castSucceeds boundsChecking request failureAt := by
  rw [expectedProbeResult_eq]
  have hzero : ∀ p, failureAt = some p → ([] : List Event).length ≤ p := fun _ _ => Nat.zero_le _
  cases hcoords : indices.coordinates with
  | nil =>
      unfold atomicNativeIntegersFields PlannedEvents
      simp only [hcoords, List.isEmpty_nil, ↓reduceIte, List.head?_nil, Option.getD_none,
        JuliaLean.base.indices.to_indices_A_Tuple0, JuliaLean.base.genericmemory.indexStyle,
        atomicEmptyLinearIndex_eq, bind_assoc, pure_bind]
      have hread : (recordingRuntime headerLength castSucceeds failureAt).readLengthField () =
          record failureAt Event.length headerLength := rfl
      rw [hread]
      have hstep := expectedFrom_step failureAt (int 1) .length headerLength []
        ([Event.reference (int 1)] ++
          (match ConversionArgument request with
            | none => []
            | some value => if castSucceeds then [] else [Event.converted value]) ++
          [AtomicEvent (int 1) castSucceeds boundsChecking request])
        hzero
        (fun _ => atomicScalarClosed (recordingRuntime headerLength castSucceeds failureAt)
          boundsChecking () request (int 1))
        (fun hnext => observe_atomicScalar_recording headerLength castSucceeds boundsChecking
          failureAt request (int 1) ([] ++ [Event.length]) hnext)
      rw [hstep]
      congr 1
  | cons c cs =>
      unfold atomicNativeIntegersFields PlannedEvents
      simp only [hcoords, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.head?_cons, Option.getD_some, JuliaLean.base.indices.to_indices_A_Ints,
        JuliaLean.base.genericmemory.indexStyle, JuliaLean.base.abstractarray.toLinearVector,
        pure_bind, List.nil_append]
      exact observe_atomicScalar_recording headerLength castSucceeds boundsChecking
        failureAt request c [] hzero

theorem primitiveOrderAndFailure_proven : PrimitiveOrderAndFailure := by
  intro memoryType indices request headerLength castSucceeds boundsChecking failureAt
  constructor
  · unfold atomicCartesianClosed cartesianToTuple
    cases hcoords : indices.coordinates with
    | nil =>
        have h := observe_atomicNativeIntegersFields_recording memoryType indices request
          headerLength castSucceeds boundsChecking failureAt
        simpa [hcoords] using h
    | cons c cs =>
        cases cs with
        | nil =>
            rw [expectedProbeResult_eq]
            have hzero : ∀ p, failureAt = some p → ([] : List Event).length ≤ p :=
              fun _ _ => Nat.zero_le _
            have hsc := observe_atomicScalar_recording headerLength castSucceeds boundsChecking
              failureAt request c [] hzero
            unfold PlannedEvents
            simp only [hcoords, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              List.head?_cons, Option.getD_some, List.nil_append]
            exact hsc
        | cons d ds =>
            have h := observe_atomicNativeIntegersFields_recording memoryType indices request
              headerLength castSucceeds boundsChecking failureAt
            simpa [hcoords] using h
  · unfold atomicNativeIntegers
    exact observe_atomicNativeIntegersFields_recording memoryType indices request
      headerLength castSucceeds boundsChecking failureAt

end AtomicProtocols

end JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic1
