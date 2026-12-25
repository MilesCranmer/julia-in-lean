import JuliaLean.Proofs.Search.parse.DecimalLoop
import JuliaLean.Proofs.base.parsers.ints.HexProofs
import JuliaLean.Proofs.Search.parse.IntegerContracts
import JuliaLean.Proofs.Search.parse.IntegerCheckedOverflow
import JuliaLean.Proofs.Search.parse.IntegerNarrowing
import JuliaLean.Proofs.Search.parse.IntegerPrefixBounds
import JuliaLean.Proofs.Search.parse.SafePrefix

namespace JuliaLean.Proofs.Search.parse.Numerals

open JuliaLean JuliaLean.ParsePrint

/-- Mathematical positional value, without a machine-width intermediate. -/
def positionalValue (base : Int) (digits : List Nat) : Int :=
  digits.foldl (fun (value : Int) (digit : Nat) => value * base + Int.ofNat digit) 0

/-- The documented alphabet relation. Lowercase and uppercase agree through
base 36; above that base uppercase denotes 10..35 and lowercase 36..61.
This is a relation describing the input numeral, not an alternative parser. -/
def RepresentsDigit (base : Int) (c : IntParse.Byte) (d : Nat) : Prop :=
  (d : Int) < base ∧
    ((d < 10 ∧ c.val = 48 + (d : Int)) ∨
     (10 ≤ d ∧ d < 36 ∧ c.val = 65 + ((d : Int) - 10)) ∨
     (base ≤ 36 ∧ 10 ≤ d ∧ d < 36 ∧ c.val = 97 + ((d : Int) - 10)) ∨
     (36 < base ∧ 36 ≤ d ∧ d < 62 ∧ c.val = 97 + ((d : Int) - 36)))

def RepresentsDigits (base : Int) : IntParse.Bytes → List Nat → Prop
  | [], [] => True
  | c :: cs, d :: ds => RepresentsDigit base c d ∧ RepresentsDigits base cs ds
  | _, _ => False

inductive Sign where
  | none | plus | minus
  deriving DecidableEq, Repr

def signedValue (sign : Sign) (value : Int) : Int :=
  match sign with | .minus => -value | _ => value

def withSign (sign : Sign) (bytes : IntParse.Bytes) : IntParse.Bytes :=
  match sign with
  | .none => bytes
  | .plus => IntParse.byte 43 :: bytes
  | .minus => IntParse.byte 45 :: bytes

end JuliaLean.Proofs.Search.parse.Numerals

namespace JuliaLean.Proofs.Search.parse

open JuliaLean JuliaLean.ParsePrint

private theorem prefix_getD {α : Type} (pre tail : List α) (i : Nat) (d : α) :
    (pre ++ tail).getD (pre.length + i) d = tail.getD i d := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega : pre.length ≤ pre.length + i)]
  simp

theorem prefixed_cu (pre tail : IntParse.Bytes) (i : Int) (hi : 1 ≤ i) :
    IntParse.cu (pre ++ tail) ((pre.length : Int) + i) = IntParse.cu tail i := by
  unfold IntParse.cu
  rw [show ((pre.length : Int) + i - 1).toNat = pre.length + (i - 1).toNat by omega]
  exact prefix_getD pre tail (i - 1).toNat (JInt.lit .u8 0)

theorem u64WrapNat (n : Nat) :
    (JInt.wrap .u64 (n : Int)).val.toNat = n % 2 ^ 64 := by
  change ((n : Int) % (2 : Int) ^ 64).toNat = n % 2 ^ 64
  simp only [Int.reducePow, Nat.reducePow]
  omega

theorem eightPositions (k : Nat) (hk : k < 8) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
  omega

theorem underscoreWordBound (w : JInt .u64) : w.val.toNat < 2 ^ 64 := by
  have h := w.property
  change 0 ≤ w.val ∧ w.val ≤ 18446744073709551615 at h
  simp only [Nat.reducePow]
  omega

private theorem decimal_byte_bound (c : IntParse.Byte)
    (accepted : (c - IntParse.byte 48).val ≤ 9) :
    48 ≤ c.val ∧ c.val ≤ 57 := by
  have range := c.property
  change 0 ≤ c.val ∧ c.val ≤ 255 at range
  change (c.val - 48) % 256 ≤ 9 at accepted
  omega

private theorem nonzero_decimal_byte_bound (c : IntParse.Byte)
    (accepted : (c - IntParse.byte 49).val ≤ 8) :
    49 ≤ c.val ∧ c.val ≤ 57 := by
  have range := c.property
  change 0 ≤ c.val ∧ c.val ≤ 255 at range
  change (c.val - 49) % 256 ≤ 8 at accepted
  omega

theorem skipspace_at_plain_ascii (buf : IntParse.Bytes) (i j : Int)
    (lower : 14 ≤ (IntParse.cu buf i).val)
    (notSpace : (IntParse.cu buf i).val ≠ 32)
    (upper : (IntParse.cu buf i).val < 128) :
    IntParse.skipspace buf i j = i := by
  have notControl : ¬ (IntParse.cu buf i).val ≤ 13 := by omega
  have notHigh : ¬ (IntParse.cu buf i).val ≥ 128 := by omega
  simp [IntParse.skipspace, IntParse.skipspaceLoop, IntParse.isspaceAscii,
    notSpace, notControl, notHigh]

theorem skipspaceBack_at_plain_ascii (buf : IntParse.Bytes) (i j : Int)
    (lower : 14 ≤ (IntParse.cu buf j).val)
    (notSpace : (IntParse.cu buf j).val ≠ 32)
    (upper : (IntParse.cu buf j).val < 128) :
    IntParse.skipspaceBack buf i j = j := by
  have notControl : ¬ (IntParse.cu buf j).val ≤ 13 := by omega
  have notHigh : ¬ (IntParse.cu buf j).val ≥ 128 := by omega
  simp [IntParse.skipspaceBack, IntParse.skipspaceBackLoop, IntParse.isspaceAscii,
    notSpace, notControl, notHigh]

private theorem cu_value_from_nat (buf : IntParse.Bytes) (i : Int) (n : Nat)
    (value : IntParse.cuN buf i = n) : (IntParse.cu buf i).val = (n : Int) := by
  have nonnegative : 0 ≤ (IntParse.cu buf i).val := (IntParse.cu buf i).property.1
  change (IntParse.cu buf i).val.toNat = n at value
  omega

private theorem fast_preamble
    (t : IntTy) (buf : IntParse.Bytes) (i j base : Int)
    (fast : IntParse.fastCond t buf i j base) :
    IntParse.preamble t.signed base buf i j =
      (if IntParse.fastNeg t buf i then -1 else 1, 10, IntParse.fastK t buf i) := by
  have first := nonzero_decimal_byte_bound (IntParse.cu buf (IntParse.fastK t buf i))
    fast.2.2.2.1
  have inside := fast.2.1
  have digitInside := fast.2.2.1
  have baseChoice := fast.1
  cases signed : t.signed with
  | false =>
    have k : IntParse.fastK t buf i = i := by simp [IntParse.fastK, IntParse.fastNeg, signed]
    rw [k] at first digitInside
    have skip : IntParse.skipspace buf i j = i :=
      skipspace_at_plain_ascii buf i j (by omega) (by omega) (by omega)
    have notZero : IntParse.cuN buf i ≠ 48 := by
      unfold IntParse.cuN
      omega
    have notBeyond : ¬ i > j := by omega
    rcases baseChoice with zero | ten <;> subst base
    all_goals simp [IntParse.preamble, signed, skip, notBeyond, notZero,
      IntParse.fastK, IntParse.fastNeg]
  | true =>
    by_cases minus : IntParse.cuN buf i = 45
    · have value := cu_value_from_nat buf i 45 minus
      have k : IntParse.fastK t buf i = i + 1 := by
        simp [IntParse.fastK, IntParse.fastNeg, signed, minus]
      rw [k] at first digitInside
      have skip : IntParse.skipspace buf i j = i :=
        skipspace_at_plain_ascii buf i j (by omega) (by omega) (by omega)
      have after : IntParse.skipspace buf (i + 1) j = i + 1 :=
        skipspace_at_plain_ascii buf (i + 1) j (by omega) (by omega) (by omega)
      have notZero : IntParse.cuN buf (i + 1) ≠ 48 := by
        unfold IntParse.cuN
        omega
      have notBeyond : ¬ i > j := by omega
      have digitNotBeyond : ¬ i + 1 > j := by omega
      rcases baseChoice with zero | ten <;> subst base
      all_goals simp [IntParse.preamble, signed, skip, after, notBeyond, digitNotBeyond,
        notZero, minus, IntParse.fastK, IntParse.fastNeg]
    · by_cases plus : IntParse.cuN buf i = 43
      · have value := cu_value_from_nat buf i 43 plus
        have k : IntParse.fastK t buf i = i + 1 := by
          simp [IntParse.fastK, IntParse.fastNeg, signed, plus]
        rw [k] at first digitInside
        have skip : IntParse.skipspace buf i j = i :=
          skipspace_at_plain_ascii buf i j (by omega) (by omega) (by omega)
        have after : IntParse.skipspace buf (i + 1) j = i + 1 :=
          skipspace_at_plain_ascii buf (i + 1) j (by omega) (by omega) (by omega)
        have notZero : IntParse.cuN buf (i + 1) ≠ 48 := by
          unfold IntParse.cuN
          omega
        have notBeyond : ¬ i > j := by omega
        have digitNotBeyond : ¬ i + 1 > j := by omega
        rcases baseChoice with zero | ten <;> subst base
        all_goals simp [IntParse.preamble, signed, skip, after, notBeyond, digitNotBeyond,
          notZero, plus, minus, IntParse.fastK, IntParse.fastNeg]
      · have k : IntParse.fastK t buf i = i := by
          simp [IntParse.fastK, IntParse.fastNeg, signed, plus, minus]
        rw [k] at first digitInside
        have skip : IntParse.skipspace buf i j = i :=
          skipspace_at_plain_ascii buf i j (by omega) (by omega) (by omega)
        have notZero : IntParse.cuN buf i ≠ 48 := by
          unfold IntParse.cuN
          omega
        have notBeyond : ¬ i > j := by omega
        rcases baseChoice with zero | ten <;> subst base
        all_goals simp [IntParse.preamble, signed, skip, notBeyond, notZero,
          plus, minus, IntParse.fastK, IntParse.fastNeg]

theorem parseintUtf8Core_eq_slowPath
    (t : IntTy) (buf : IntParse.Bytes) (i j base : Int) (positive : 1 ≤ i) :
    IntParse.parseintUtf8Core t buf i j base =
      IntParse.slowPath t buf j (IntParse.preamble t.signed base buf i j) := by
  by_cases fast : IntParse.fastCond t buf i j base
  · have normalized := fast_preamble t buf i j base fast
    have last := decimal_byte_bound (IntParse.cu buf j) fast.2.2.2.2
    have back : IntParse.skipspaceBack buf (IntParse.fastK t buf i) j = j :=
      skipspaceBack_at_plain_ascii buf (IntParse.fastK t buf i) j
        (by omega) (by omega) (by omega)
    have digitPositive : 1 ≤ IntParse.fastK t buf i := by
      unfold IntParse.fastK
      split <;> omega
    have digitNonzero : IntParse.fastK t buf i ≠ 0 := by omega
    rw [IntParse.parseintUtf8Core, if_pos fast, normalized]
    cases negative : IntParse.fastNeg t buf i <;>
      simp [IntParse.slowPath, negative, digitNonzero, back]
  · simp [IntParse.parseintUtf8Core, fast]

end JuliaLean.Proofs.Search.parse

namespace JuliaLean.Proofs.Search.parse

open JuliaLean JuliaLean.ParsePrint

/- Insert inside JuliaLean.Proofs.Search.parse, before callers. -/

private theorem load8_slice_congr (s1 s2 : IntParse.Bytes) (i1 i2 : Int)
    (same : ∀ k : Nat, k < 8 → IntParse.cu s1 (i1 + k) = IntParse.cu s2 (i2 + k)) :
    IntParse.load8 s1 i1 = IntParse.load8 s2 i2 := by
  have hn (k : Nat) (hk : k < 8) :
      IntParse.cuN s1 (i1 + k) = IntParse.cuN s2 (i2 + k) := by
    change (IntParse.cu s1 (i1 + k)).val.toNat = (IntParse.cu s2 (i2 + k)).val.toNat
    rw [same k hk]
  have h0 := hn 0 (by decide)
  have h1 := hn 1 (by decide)
  have h2 := hn 2 (by decide)
  have h3 := hn 3 (by decide)
  have h4 := hn 4 (by decide)
  have h5 := hn 5 (by decide)
  have h6 := hn 6 (by decide)
  have h7 := hn 7 (by decide)
  have folded :
      (List.range 8).foldr (fun (k : Nat) (acc : Nat) => acc * 256 + IntParse.cuN s1 (i1 + k)) 0 =
      (List.range 8).foldr (fun (k : Nat) (acc : Nat) => acc * 256 + IntParse.cuN s2 (i2 + k)) 0 := by
    change ((((((((0 * 256 + IntParse.cuN s1 (i1 + 7)) * 256 + IntParse.cuN s1 (i1 + 6)) * 256 +
      IntParse.cuN s1 (i1 + 5)) * 256 + IntParse.cuN s1 (i1 + 4)) * 256 +
      IntParse.cuN s1 (i1 + 3)) * 256 + IntParse.cuN s1 (i1 + 2)) * 256 +
      IntParse.cuN s1 (i1 + 1)) * 256 + IntParse.cuN s1 (i1 + 0)) =
      ((((((((0 * 256 + IntParse.cuN s2 (i2 + 7)) * 256 + IntParse.cuN s2 (i2 + 6)) * 256 +
      IntParse.cuN s2 (i2 + 5)) * 256 + IntParse.cuN s2 (i2 + 4)) * 256 +
      IntParse.cuN s2 (i2 + 3)) * 256 + IntParse.cuN s2 (i2 + 2)) * 256 +
      IntParse.cuN s2 (i2 + 1)) * 256 + IntParse.cuN s2 (i2 + 0))
    simp only [Int.natCast_zero, Int.natCast_one, Int.ofNat_eq_coe,
      Nat.ToInt.natCast_ofNat] at h0 h1 h2 h3 h4 h5 h6 h7
    erw [h0, h1, h2, h3, h4, h5, h6, h7] <;> rfl
  exact congrArg (fun n : Nat => JInt.wrap .u64 (n : Int)) folded

private theorem dec8Loop_index_mono {u : IntTy} (buf : IntParse.Bytes) (k : Int)
    (fuel : Nat) (n out : JInt u) (i j : Int)
    (run : IntParse.dec8Loop buf k fuel (n, i) = some (out, j)) : i ≤ j := by
  induction fuel generalizing n i with
  | zero =>
    simp only [IntParse.dec8Loop, Option.some.injEq, Prod.mk.injEq] at run
    omega
  | succ fuel ih =>
    simp only [IntParse.dec8Loop] at run
    split at run
    · split at run
      · cases run
      · have step := ih _ _ run
        omega
    · simp only [Option.some.injEq, Prod.mk.injEq] at run
      omega

private theorem dec1Loop_index_mono {u : IntTy} (buf : IntParse.Bytes) (k : Int)
    (fuel : Nat) (n out : JInt u) (i j : Int)
    (run : IntParse.dec1Loop buf k fuel (n, i) = some (out, j)) : i ≤ j := by
  induction fuel generalizing n i with
  | zero =>
    simp only [IntParse.dec1Loop, Option.some.injEq, Prod.mk.injEq] at run
    omega
  | succ fuel ih =>
    simp only [IntParse.dec1Loop] at run
    split at run
    · split at run
      · cases run
      · have step := ih _ _ run
        omega
    · simp only [Option.some.injEq, Prod.mk.injEq] at run
      omega

private theorem decTPLoop_index_mono (buf : IntParse.Bytes) (k : Int)
    (fuel : Nat) (n p out q : JInt .u64) (i j : Int)
    (run : IntParse.decTPLoop buf k fuel (n, p, i) = some (out, q, j)) : i ≤ j := by
  induction fuel generalizing n p i with
  | zero =>
    simp only [IntParse.decTPLoop, Option.some.injEq, Prod.mk.injEq] at run
    omega
  | succ fuel ih =>
    simp only [IntParse.decTPLoop] at run
    split at run
    · split at run
      · cases run
      · have step := ih _ _ _ run
        omega
    · simp only [Option.some.injEq, Prod.mk.injEq] at run
      omega

private theorem hex8Loop_index_mono {u : IntTy} (buf : IntParse.Bytes) (k : Int)
    (fuel : Nat) (n out : JInt u) (i j : Int)
    (run : IntParse.hex8Loop buf k fuel (n, i) = some (out, j)) : i ≤ j := by
  induction fuel generalizing n i with
  | zero =>
    simp only [IntParse.hex8Loop, Option.some.injEq, Prod.mk.injEq] at run
    omega
  | succ fuel ih =>
    simp only [IntParse.hex8Loop] at run
    split at run
    · split at run
      · cases run
      · have step := ih _ _ run
        omega
    · simp only [Option.some.injEq, Prod.mk.injEq] at run
      omega

private theorem hex1Loop_index_mono {u : IntTy} (buf : IntParse.Bytes) (k : Int)
    (fuel : Nat) (n out : JInt u) (i j : Int)
    (run : IntParse.hex1Loop buf k fuel (n, i) = some (out, j)) : i ≤ j := by
  induction fuel generalizing n i with
  | zero =>
    simp only [IntParse.hex1Loop, Option.some.injEq, Prod.mk.injEq] at run
    omega
  | succ fuel ih =>
    simp only [IntParse.hex1Loop] at run
    split at run
    · split at run
      · cases run
      · have step := ih _ _ run
        omega
    · simp only [Option.some.injEq, Prod.mk.injEq] at run
      omega

private theorem safeLoop_index_mono {u : IntTy} (buf : IntParse.Bytes) (k base : Int)
    (fuel : Nat) (n out : JInt u) (i j : Int)
    (run : IntParse.safeLoop buf k base fuel (n, i) = some (out, j)) : i ≤ j := by
  induction fuel generalizing n i with
  | zero =>
    simp only [IntParse.safeLoop, Option.some.injEq, Prod.mk.injEq] at run
    omega
  | succ fuel ih =>
    simp only [IntParse.safeLoop] at run
    split at run
    · split at run
      · cases run
      · have step := ih _ _ run
        omega
    · simp only [Option.some.injEq, Prod.mk.injEq] at run
      omega

end JuliaLean.Proofs.Search.parse

namespace JuliaLean.Proofs.Search.parse

open JuliaLean JuliaLean.ParsePrint

private theorem dec1Loop_slice_congr
    {u : IntTy} (left right : IntParse.Bytes) (offset k : Int)
    (fuel1 fuel2 : Nat) (n : JInt u) (i : Int)
    (look : ∀ r, i ≤ r → r ≤ k → IntParse.cu left r = IntParse.cu right (offset + r))
    (enough1 : k - i < (fuel1 : Int)) (enough2 : k - i < (fuel2 : Int)) :
    (IntParse.dec1Loop left k fuel1 (n, i)).map
      (fun r => (r.1, offset + r.2)) =
      IntParse.dec1Loop right (offset + k) fuel2 (n, offset + i) := by
  induction fuel1 generalizing fuel2 n i with
  | zero =>
    have outside : ¬ offset + i ≤ offset + k := by omega
    cases fuel2 <;> simp [IntParse.dec1Loop, outside]
  | succ fuel1 ih =>
    cases fuel2 with
    | zero =>
      have outside : ¬ i ≤ k := by omega
      simp [IntParse.dec1Loop, outside]
    | succ fuel2 =>
      by_cases inside : i ≤ k
      · have shifted : offset + i ≤ offset + k := by omega
        have equalByte := (look i (by omega) inside).symm
        by_cases invalid : (IntParse.cu left i - IntParse.byte 48).val > 9
        · simp [IntParse.dec1Loop, inside, shifted, equalByte, invalid]
        · simp only [IntParse.dec1Loop, if_pos inside, if_pos shifted,
            equalByte, if_neg invalid]
          simpa only [Int.add_assoc] using
            ih (fuel2 := fuel2)
              (n := n * JInt.lit u 10 + JInt.rem u (IntParse.cu left i - IntParse.byte 48))
              (i := i + 1) (fun r hr hk => look r (by omega) hk) (by omega) (by omega)
      · have outside : ¬ offset + i ≤ offset + k := by omega
        simp [IntParse.dec1Loop, inside, outside]

private theorem decTPLoop_slice_congr
    (left right : IntParse.Bytes) (offset k : Int)
    (fuel1 fuel2 : Nat) (n p : JInt .u64) (i : Int)
    (look : ∀ r, i ≤ r → r ≤ k → IntParse.cu left r = IntParse.cu right (offset + r))
    (enough1 : k - i < (fuel1 : Int)) (enough2 : k - i < (fuel2 : Int)) :
    (IntParse.decTPLoop left k fuel1 (n, p, i)).map
      (fun r => (r.1, r.2.1, offset + r.2.2)) =
      IntParse.decTPLoop right (offset + k) fuel2 (n, p, offset + i) := by
  induction fuel1 generalizing fuel2 n p i with
  | zero =>
    have outside : ¬ offset + i ≤ offset + k := by omega
    cases fuel2 <;> simp [IntParse.decTPLoop, outside]
  | succ fuel1 ih =>
    cases fuel2 with
    | zero =>
      have outside : ¬ i ≤ k := by omega
      simp [IntParse.decTPLoop, outside]
    | succ fuel2 =>
      by_cases inside : i ≤ k
      · have shifted : offset + i ≤ offset + k := by omega
        have equalByte := (look i (by omega) inside).symm
        by_cases invalid : (IntParse.cu left i - IntParse.byte 48).val > 9
        · simp [IntParse.decTPLoop, inside, shifted, equalByte, invalid]
        · simp only [IntParse.decTPLoop, if_pos inside, if_pos shifted,
            equalByte, if_neg invalid]
          simpa only [Int.add_assoc] using
            ih (fuel2 := fuel2)
              (n := n * JInt.lit .u64 10 + JInt.rem .u64 (IntParse.cu left i - IntParse.byte 48))
              (p := p * JInt.lit .u64 10) (i := i + 1)
              (fun r hr hk => look r (by omega) hk) (by omega) (by omega)
      · have outside : ¬ offset + i ≤ offset + k := by omega
        simp [IntParse.decTPLoop, inside, outside]

private theorem safeLoop_slice_congr
    {u : IntTy} (left right : IntParse.Bytes) (offset k base : Int)
    (fuel1 fuel2 : Nat) (n : JInt u) (i : Int)
    (look : ∀ r, i ≤ r → r ≤ k → IntParse.cu left r = IntParse.cu right (offset + r))
    (enough1 : k - i < (fuel1 : Int)) (enough2 : k - i < (fuel2 : Int)) :
    (IntParse.safeLoop left k base fuel1 (n, i)).map
      (fun r => (r.1, offset + r.2)) =
      IntParse.safeLoop right (offset + k) base fuel2 (n, offset + i) := by
  induction fuel1 generalizing fuel2 n i with
  | zero =>
    have outside : ¬ offset + i ≤ offset + k := by omega
    cases fuel2 <;> simp [IntParse.safeLoop, outside]
  | succ fuel1 ih =>
    cases fuel2 with
    | zero =>
      have outside : ¬ i ≤ k := by omega
      simp [IntParse.safeLoop, outside]
    | succ fuel2 =>
      by_cases inside : i ≤ k
      · have shifted : offset + i ≤ offset + k := by omega
        have equalByte := (look i (by omega) inside).symm
        by_cases invalid : (IntParse.digitvalue (IntParse.cu left i) base).val ≥ base
        · simp [IntParse.safeLoop, inside, shifted, equalByte, invalid]
        · simp only [IntParse.safeLoop, if_pos inside, if_pos shifted,
            equalByte, if_neg invalid]
          simpa only [Int.add_assoc] using
            ih (fuel2 := fuel2)
              (n := n * JInt.wrap u base + JInt.rem u (IntParse.digitvalue (IntParse.cu left i) base))
              (i := i + 1) (fun r hr hk => look r (by omega) hk) (by omega) (by omega)
      · have outside : ¬ offset + i ≤ offset + k := by omega
        simp [IntParse.safeLoop, inside, outside]

private theorem hex1Loop_slice_congr
    {u : IntTy} (left right : IntParse.Bytes) (offset k : Int)
    (fuel1 fuel2 : Nat) (n : JInt u) (i : Int)
    (look : ∀ r, i ≤ r → r ≤ k → IntParse.cu left r = IntParse.cu right (offset + r))
    (enough1 : k - i < (fuel1 : Int)) (enough2 : k - i < (fuel2 : Int)) :
    (IntParse.hex1Loop left k fuel1 (n, i)).map
      (fun r => (r.1, offset + r.2)) =
      IntParse.hex1Loop right (offset + k) fuel2 (n, offset + i) := by
  induction fuel1 generalizing fuel2 n i with
  | zero =>
    have outside : ¬ offset + i ≤ offset + k := by omega
    cases fuel2 <;> simp [IntParse.hex1Loop, outside]
  | succ fuel1 ih =>
    cases fuel2 with
    | zero =>
      have outside : ¬ i ≤ k := by omega
      simp [IntParse.hex1Loop, outside]
    | succ fuel2 =>
      by_cases inside : i ≤ k
      · have shifted : offset + i ≤ offset + k := by omega
        have equalByte := (look i (by omega) inside).symm
        by_cases invalid : (IntParse.digitvalue (IntParse.cu left i) 16).val ≥ 16
        · simp [IntParse.hex1Loop, inside, shifted, equalByte, invalid]
        · simp only [IntParse.hex1Loop, if_pos inside, if_pos shifted,
            equalByte, if_neg invalid]
          simpa only [Int.add_assoc] using
            ih (fuel2 := fuel2)
              (n := bor (shl n 4) (JInt.rem u (IntParse.digitvalue (IntParse.cu left i) 16)))
              (i := i + 1) (fun r hr hk => look r (by omega) hk) (by omega) (by omega)
      · have outside : ¬ offset + i ≤ offset + k := by omega
        simp [IntParse.hex1Loop, inside, outside]

private theorem dec8Loop_slice_congr
    {u : IntTy} (left right : IntParse.Bytes) (offset k : Int)
    (fuel1 fuel2 : Nat) (n : JInt u) (i : Int)
    (look : ∀ r, i ≤ r → r ≤ k → IntParse.cu left r = IntParse.cu right (offset + r))
    (enough1 : k - i < (fuel1 : Int)) (enough2 : k - i < (fuel2 : Int)) :
    (IntParse.dec8Loop left k fuel1 (n, i)).map
      (fun r => (r.1, offset + r.2)) =
      IntParse.dec8Loop right (offset + k) fuel2 (n, offset + i) := by
  induction fuel1 generalizing fuel2 n i with
  | zero =>
    have outside : ¬ offset + k - (offset + i) ≥ 7 := by omega
    cases fuel2 <;> simp [IntParse.dec8Loop, outside]
  | succ fuel1 ih =>
    cases fuel2 with
    | zero =>
      have outside : ¬ k - i ≥ 7 := by omega
      simp [IntParse.dec8Loop, outside]
    | succ fuel2 =>
      by_cases inside : k - i ≥ 7
      · have shifted : offset + k - (offset + i) ≥ 7 := by omega
        have equalWord : IntParse.load8 left i = IntParse.load8 right (offset + i) := by
          apply load8_slice_congr
          intro r hr
          simpa only [Int.add_assoc] using look (i + r) (by omega) (by omega)
        cases classified : IntParse.isdigits8 (IntParse.load8 left i) with
        | false =>
          simp [IntParse.dec8Loop, inside, shifted, ← equalWord, classified]
        | true =>
          simp only [IntParse.dec8Loop, if_pos inside, if_pos shifted,
            ← equalWord, classified, Bool.not_true, Bool.false_eq_true, ite_false]
          simpa only [Int.add_assoc] using
            ih (fuel2 := fuel2)
              (n := n * JInt.lit u 100000000 + JInt.rem u (IntParse.digits8 (IntParse.load8 left i)))
              (i := i + 8) (fun r hr hk => look r (by omega) hk) (by omega) (by omega)
      · have outside : ¬ offset + k - (offset + i) ≥ 7 := by omega
        simp [IntParse.dec8Loop, inside, outside]

private theorem hex8Loop_slice_congr
    {u : IntTy} (left right : IntParse.Bytes) (offset k : Int)
    (fuel1 fuel2 : Nat) (n : JInt u) (i : Int)
    (look : ∀ r, i ≤ r → r ≤ k → IntParse.cu left r = IntParse.cu right (offset + r))
    (enough1 : k - i < (fuel1 : Int)) (enough2 : k - i < (fuel2 : Int)) :
    (IntParse.hex8Loop left k fuel1 (n, i)).map
      (fun r => (r.1, offset + r.2)) =
      IntParse.hex8Loop right (offset + k) fuel2 (n, offset + i) := by
  induction fuel1 generalizing fuel2 n i with
  | zero =>
    have outside : ¬ offset + k - (offset + i) ≥ 7 := by omega
    cases fuel2 <;> simp [IntParse.hex8Loop, outside]
  | succ fuel1 ih =>
    cases fuel2 with
    | zero =>
      have outside : ¬ k - i ≥ 7 := by omega
      simp [IntParse.hex8Loop, outside]
    | succ fuel2 =>
      by_cases inside : k - i ≥ 7
      · have shifted : offset + k - (offset + i) ≥ 7 := by omega
        have equalWord : IntParse.load8 left i = IntParse.load8 right (offset + i) := by
          apply load8_slice_congr
          intro r hr
          simpa only [Int.add_assoc] using look (i + r) (by omega) (by omega)
        cases classified : IntParse.ishexdigits8 (IntParse.load8 left i) with
        | false =>
          simp [IntParse.hex8Loop, inside, shifted, ← equalWord, classified]
        | true =>
          simp only [IntParse.hex8Loop, if_pos inside, if_pos shifted,
            ← equalWord, classified, Bool.not_true, Bool.false_eq_true, ite_false]
          simpa only [Int.add_assoc] using
            ih (fuel2 := fuel2)
              (n := bor (shl n 32) (JInt.rem u (IntParse.hexdigits8 (IntParse.load8 left i))))
              (i := i + 8) (fun r hr hk => look r (by omega) hk) (by omega) (by omega)
      · have outside : ¬ offset + k - (offset + i) ≥ 7 := by omega
        simp [IntParse.hex8Loop, inside, outside]

private theorem list_all_congr_on {α : Type} (xs : List α) (p q : α → Bool)
    (equal : ∀ x ∈ xs, p x = q x) : xs.all p = xs.all q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := equal x (by simp)
    have tail := ih (fun y hy => equal y (by simp [hy]))
    simp [head, tail]

private theorem overflowfailure_slice_congr
    (left right : IntParse.Bytes) (offset i j base : Int)
    (look : ∀ r, i ≤ r → r ≤ j → IntParse.cu left r = IntParse.cu right (offset + r)) :
    IntParse.overflowfailure left i j base =
      IntParse.overflowfailure right (offset + i) (offset + j) base := by
  unfold IntParse.overflowfailure
  rw [show offset + j - (offset + i) + 1 = j - i + 1 by omega]
  apply list_all_congr_on
  intro r member
  have hr := List.mem_range.mp member
  have byte := look (i + r) (by omega) (by omega)
  simpa only [Int.add_assoc] using
    congrArg (fun b : IntParse.Byte => decide ((IntParse.digitvalue b base).val < base)) byte

private theorem checkedLoop_slice_congr
    {u : IntTy} (t : IntTy) (left right : IntParse.Bytes) (offset j base : Int)
    (fuel1 fuel2 : Nat) (n : JInt u) (i : Int)
    (look : ∀ r, i ≤ r → r ≤ j → IntParse.cu left r = IntParse.cu right (offset + r))
    (enough1 : j - i < (fuel1 : Int)) (enough2 : j - i < (fuel2 : Int)) :
    IntParse.checkedLoop t left j base fuel1 (n, i) =
      IntParse.checkedLoop t right (offset + j) base fuel2 (n, offset + i) := by
  induction fuel1 generalizing fuel2 n i with
  | zero =>
    have outside : ¬ offset + i ≤ offset + j := by omega
    cases fuel2 <;> simp [IntParse.checkedLoop, outside, Pure.pure, Except.pure]
  | succ fuel1 ih =>
    cases fuel2 with
    | zero =>
      have outside : ¬ i ≤ j := by omega
      simp [IntParse.checkedLoop, outside, Pure.pure, Except.pure]
    | succ fuel2 =>
      by_cases inside : i ≤ j
      · have shifted : offset + i ≤ offset + j := by omega
        have equalByte := (look i (by omega) inside).symm
        by_cases invalid : (IntParse.digitvalue (IntParse.cu left i) base).val ≥ base
        · simp [IntParse.checkedLoop, inside, shifted, equalByte, invalid]
        · have overflow := overflowfailure_slice_congr left right offset (i + 1) j base
            (fun r hr hj => look r (by omega) hj)
          cases product : JuliaLean.IntArith.Checked.mulWithOverflow n (JInt.wrap u base) with
          | error e =>
            simp [IntParse.checkedLoop, inside, shifted, equalByte, invalid, product,
              Bind.bind, Except.bind]
          | ok pair =>
            rcases pair with ⟨multiplied, mulOverflow⟩
            cases addition : JuliaLean.IntArith.Checked.addWithOverflow multiplied
                (JInt.rem u (IntParse.digitvalue (IntParse.cu left i) base)) with
            | mk added addOverflow =>
              have next := ih (fuel2 := fuel2) (n := added) (i := i + 1)
                (fun r hr hj => look r (by omega) hj) (by omega) (by omega)
              cases mulOverflow <;> cases addOverflow
              · simpa [IntParse.checkedLoop, inside, shifted, equalByte, invalid, product,
                  addition, Bind.bind, Except.bind, Pure.pure, Except.pure,
                  Int.add_assoc] using next
              all_goals simp [IntParse.checkedLoop, inside, shifted, equalByte, invalid,
                product, addition, Bind.bind, Except.bind, Pure.pure, Except.pure,
                Int.add_assoc, overflow]
      · have outside : ¬ offset + i ≤ offset + j := by omega
        simp [IntParse.checkedLoop, inside, outside, Pure.pure, Except.pure]

end JuliaLean.Proofs.Search.parse

namespace JuliaLean.Proofs.Search.parse

open JuliaLean JuliaLean.ParsePrint

private theorem decimalTail_slice_congr
    (u : IntTy) (left right : IntParse.Bytes) (offset k : Int)
    (fuel1 fuel2 : Nat) (n : JInt u) (i : Int)
    (look : ∀ r, i ≤ r → r ≤ k → IntParse.cu left r = IntParse.cu right (offset + r))
    (enough1 : k - i < (fuel1 : Int)) (enough2 : k - i < (fuel2 : Int)) :
    ((if u == .u64 then IntParse.dec1Loop left k fuel1 (n, i)
      else match IntParse.decTPLoop left k fuel1 (JInt.lit .u64 0, JInt.lit .u64 1, i) with
        | none => none
        | some (t, p, q) => some (n * JInt.rem u p + JInt.rem u t, q)).map
      (fun r => (r.1, offset + r.2))) =
    (if u == .u64 then IntParse.dec1Loop right (offset + k) fuel2 (n, offset + i)
      else match IntParse.decTPLoop right (offset + k) fuel2
          (JInt.lit .u64 0, JInt.lit .u64 1, offset + i) with
        | none => none
        | some (t, p, q) => some (n * JInt.rem u p + JInt.rem u t, q)) := by
  by_cases narrow : u = .u64
  · have test : (u == .u64) = true := by simp [narrow]
    simp only [test, ite_true]
    exact dec1Loop_slice_congr left right offset k fuel1 fuel2 n i look enough1 enough2
  · have test : (u == .u64) = false := by simp [narrow]
    simp only [test, ite_false]
    have tails := decTPLoop_slice_congr left right offset k fuel1 fuel2
      (JInt.lit .u64 0) (JInt.lit .u64 1) i look enough1 enough2
    cases first : IntParse.decTPLoop left k fuel1
        (JInt.lit .u64 0, JInt.lit .u64 1, i) with
    | none =>
      have second : IntParse.decTPLoop right (offset + k) fuel2
          (JInt.lit .u64 0, JInt.lit .u64 1, offset + i) = none := by
        simpa only [first, Option.map_none] using tails.symm
      simp [first, second]
    | some triple =>
      rcases triple with ⟨t, p, q⟩
      have second : IntParse.decTPLoop right (offset + k) fuel2
          (JInt.lit .u64 0, JInt.lit .u64 1, offset + i) = some (t, p, offset + q) := by
        simpa only [first, Option.map_some] using tails.symm
      simp [first, second]

private theorem safePrefix_slice_congr
    (t : IntTy) (left right : IntParse.Bytes) (offset i j base : Int)
    (look : ∀ r, i ≤ r → r ≤ j → IntParse.cu left r = IntParse.cu right (offset + r))
    (enough1 : j - i < ((left.length + 1 : Nat) : Int))
    (enough2 : j - i < ((right.length + 1 : Nat) : Int)) :
    (IntParse.safePrefix t left i j base).map (fun r => (r.1, offset + r.2)) =
      IntParse.safePrefix t right (offset + i) (offset + j) base := by
  by_cases decimal : base = 10
  · subst base
    let k := min j (i + (if IntParse.uTy t == .u64 then 18 else 37))
    have shifted : min (offset + j)
        (offset + i + (if IntParse.uTy t == .u64 then 18 else 37)) = offset + k := by
      dsimp only [k]
      omega
    have upper : k ≤ j := by dsimp only [k]; omega
    have packed := dec8Loop_slice_congr left right offset k
      (left.length + 1) (right.length + 1) (JInt.lit (IntParse.uTy t) 0) i
      (fun r hr hk => look r hr (by omega)) (by omega) (by omega)
    cases first : IntParse.dec8Loop left k (left.length + 1)
        (JInt.lit (IntParse.uTy t) 0, i) with
    | none =>
      have second : IntParse.dec8Loop right (offset + k) (right.length + 1)
          (JInt.lit (IntParse.uTy t) 0, offset + i) = none := by
        simpa only [first, Option.map_none] using packed.symm
      simp only [IntParse.safePrefix, beq_self_eq_true, ite_true, shifted]
      rw [first, second]
      rfl
    | some pair =>
      rcases pair with ⟨n, q⟩
      have second : IntParse.dec8Loop right (offset + k) (right.length + 1)
          (JInt.lit (IntParse.uTy t) 0, offset + i) = some (n, offset + q) := by
        simpa only [first, Option.map_some] using packed.symm
      have monotone := dec8Loop_index_mono left k (left.length + 1)
        (JInt.lit (IntParse.uTy t) 0) n i q first
      have tails := decimalTail_slice_congr (IntParse.uTy t) left right offset k
        (left.length + 1) (right.length + 1) n q
        (fun r hr hk => look r (by omega) (by omega)) (by omega) (by omega)
      simp only [IntParse.safePrefix, beq_self_eq_true, ite_true, shifted]
      rw [first, second]
      exact tails
  · by_cases small : t.bits < 32
    · simp [IntParse.safePrefix, decimal, small]
    · by_cases hex : base = 16
      · subst base
        let k := min j (i + (if IntParse.uTy t == .u64 then 15 else 31))
        have shifted : min (offset + j)
            (offset + i + (if IntParse.uTy t == .u64 then 15 else 31)) = offset + k := by
          dsimp only [k]
          omega
        have upper : k ≤ j := by dsimp only [k]; omega
        have packed := hex8Loop_slice_congr left right offset k
          (left.length + 1) (right.length + 1) (JInt.lit (IntParse.uTy t) 0) i
          (fun r hr hk => look r hr (by omega)) (by omega) (by omega)
        cases first : IntParse.hex8Loop left k (left.length + 1)
            (JInt.lit (IntParse.uTy t) 0, i) with
        | none =>
          have second : IntParse.hex8Loop right (offset + k) (right.length + 1)
              (JInt.lit (IntParse.uTy t) 0, offset + i) = none := by
            simpa only [first, Option.map_none] using packed.symm
          simp only [IntParse.safePrefix, show (16 == (10 : Int)) = false by decide,
            Bool.false_eq_true, ite_false, small, beq_self_eq_true, ite_true, shifted]
          rw [first, second]
          rfl
        | some pair =>
          rcases pair with ⟨n, q⟩
          have second : IntParse.hex8Loop right (offset + k) (right.length + 1)
              (JInt.lit (IntParse.uTy t) 0, offset + i) = some (n, offset + q) := by
            simpa only [first, Option.map_some] using packed.symm
          have monotone := hex8Loop_index_mono left k (left.length + 1)
            (JInt.lit (IntParse.uTy t) 0) n i q first
          have tails := hex1Loop_slice_congr left right offset k
            (left.length + 1) (right.length + 1) n q
            (fun r hr hk => look r (by omega) (by omega)) (by omega) (by omega)
          simp only [IntParse.safePrefix, show (16 == (10 : Int)) = false by decide,
            Bool.false_eq_true, ite_false, small, beq_self_eq_true, ite_true, shifted]
          rw [first, second]
          exact tails
      · let k := min j (i + IntParse.safedigits (IntParse.uTy t) base - 1)
        have shifted : min (offset + j)
            (offset + i + IntParse.safedigits (IntParse.uTy t) base - 1) = offset + k := by
          dsimp only [k]
          omega
        have upper : k ≤ j := by dsimp only [k]; omega
        have loops := safeLoop_slice_congr left right offset k base
          (left.length + 1) (right.length + 1) (JInt.lit (IntParse.uTy t) 0) i
          (fun r hr hk => look r hr (by omega)) (by omega) (by omega)
        simpa [IntParse.safePrefix, decimal, small, hex, shifted] using loops

private theorem safePrefix_index_mono
    (t : IntTy) (buf : IntParse.Bytes) (i j base : Int)
    (out : JInt (IntParse.uTy t)) (q : Int)
    (run : IntParse.safePrefix t buf i j base = some (out, q)) : i ≤ q := by
  by_cases decimal : base = 10
  · subst base
    let k := min j (i + (if IntParse.uTy t == .u64 then 18 else 37))
    cases first : IntParse.dec8Loop buf k (buf.length + 1)
        (JInt.lit (IntParse.uTy t) 0, i) with
    | none =>
      simp only [k] at first
      simp only [IntParse.safePrefix, beq_self_eq_true, ite_true, first, reduceCtorEq] at run
    | some pair =>
      rcases pair with ⟨n, mid⟩
      have firstMono := dec8Loop_index_mono buf k (buf.length + 1)
        (JInt.lit (IntParse.uTy t) 0) n i mid first
      unfold IntParse.safePrefix at run
      simp only [beq_self_eq_true, ite_true] at run
      rw [first] at run
      by_cases narrow : IntParse.uTy t = .u64
      · have test : (IntParse.uTy t == .u64) = true := by simp [narrow]
        have next : IntParse.dec1Loop buf k (buf.length + 1) (n, mid) = some (out, q) := by
          simpa only [k, test, ite_true] using run
        have tailMono := dec1Loop_index_mono buf k (buf.length + 1) n out mid q next
        omega
      · have test : (IntParse.uTy t == .u64) = false := by simp [narrow]
        simp only [test, Bool.false_eq_true, ite_false] at run
        cases tail : IntParse.decTPLoop buf k (buf.length + 1)
            (JInt.lit .u64 0, JInt.lit .u64 1, mid) with
        | none =>
          simp only [k, test, Bool.false_eq_true, ite_false] at tail
          simp only [tail, reduceCtorEq] at run
        | some triple =>
          rcases triple with ⟨tailValue, tailPower, endIndex⟩
          have tailMono := decTPLoop_index_mono buf k (buf.length + 1)
            (JInt.lit .u64 0) (JInt.lit .u64 1) tailValue tailPower mid endIndex tail
          simp only [k, test, Bool.false_eq_true, ite_false] at tail
          simp only [tail, Option.some.injEq, Prod.mk.injEq] at run
          omega
  · by_cases small : t.bits < 32
    · simp [IntParse.safePrefix, decimal, small] at run
      omega
    · by_cases hex : base = 16
      · subst base
        let k := min j (i + (if IntParse.uTy t == .u64 then 15 else 31))
        cases first : IntParse.hex8Loop buf k (buf.length + 1)
            (JInt.lit (IntParse.uTy t) 0, i) with
        | none =>
          simp only [k] at first
          simp only [IntParse.safePrefix, show (16 == (10 : Int)) = false by decide,
            Bool.false_eq_true, ite_false, small, beq_self_eq_true, ite_true, first, reduceCtorEq] at run
        | some pair =>
          rcases pair with ⟨n, mid⟩
          have firstMono := hex8Loop_index_mono buf k (buf.length + 1)
            (JInt.lit (IntParse.uTy t) 0) n i mid first
          have next : IntParse.hex1Loop buf k (buf.length + 1) (n, mid) = some (out, q) := by
            simp only [k] at first
            simpa only [IntParse.safePrefix, show (16 == (10 : Int)) = false by decide,
              Bool.false_eq_true, ite_false, small, beq_self_eq_true, ite_true, first] using run
          have tailMono := hex1Loop_index_mono buf k (buf.length + 1) n out mid q next
          omega
      · have next : IntParse.safeLoop buf
            (min j (i + IntParse.safedigits (IntParse.uTy t) base - 1)) base (buf.length + 1)
            (JInt.lit (IntParse.uTy t) 0, i) = some (out, q) := by
          simpa [IntParse.safePrefix, decimal, small, hex] using run
        exact safeLoop_index_mono buf _ base (buf.length + 1)
          (JInt.lit (IntParse.uTy t) 0) out i q next

end JuliaLean.Proofs.Search.parse

namespace JuliaLean.Proofs.Search.parse

open JuliaLean JuliaLean.ParsePrint

private theorem parseint_slice_congr
    (t : IntTy) (left right : IntParse.Bytes) (offset i j base : Int) (neg : Bool)
    (look : ∀ r, i ≤ r → r ≤ j → IntParse.cu left r = IntParse.cu right (offset + r))
    (enough1 : j - i < ((left.length + 1 : Nat) : Int))
    (enough2 : j - i < ((right.length + 1 : Nat) : Int)) :
    IntParse.parseint t left i j base neg =
      IntParse.parseint t right (offset + i) (offset + j) base neg := by
  by_cases inside : i ≤ j
  · have shifted : offset + i ≤ offset + j := by omega
    have pre := safePrefix_slice_congr t left right offset i j base look enough1 enough2
    cases first : IntParse.safePrefix t left i j base with
    | none =>
      have other : IntParse.safePrefix t right (offset + i) (offset + j) base = none := by
        simpa only [first, Option.map_none] using pre.symm
      simp [IntParse.parseint, inside, shifted, first, other]
    | some pair =>
      rcases pair with ⟨n, q⟩
      have other : IntParse.safePrefix t right (offset + i) (offset + j) base =
          some (n, offset + q) := by
        simpa only [first, Option.map_some] using pre.symm
      have advanced := safePrefix_index_mono t left i j base n q first
      have checked := checkedLoop_slice_congr t left right offset j base
        (left.length + 1) (right.length + 1) n q
        (fun r hr hj => look r (by omega) hj) (by omega) (by omega)
      simp [IntParse.parseint, inside, shifted, first, other, checked]
  · have outside : ¬ offset + i ≤ offset + j := by omega
    simp [IntParse.parseint, inside, outside]

theorem appended_cu (body tail : IntParse.Bytes) (i : Int)
    (positive : 1 ≤ i) (bounded : i ≤ IntParse.ncu body) :
    IntParse.cu (body ++ tail) i = IntParse.cu body i := by
  have index : (i - 1).toNat < body.length := by
    simp only [IntParse.ncu] at bounded
    omega
  simp only [IntParse.cu, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left index]

theorem padded_cu (pre body tail : IntParse.Bytes) (i : Int)
    (positive : 1 ≤ i) (bounded : i ≤ IntParse.ncu body) :
    IntParse.cu (pre ++ body ++ tail) ((pre.length : Int) + i) = IntParse.cu body i := by
  rw [List.append_assoc, prefixed_cu pre (body ++ tail) i positive]
  exact appended_cu body tail i positive bounded

theorem parseint_padded_slice
    (t : IntTy) (pre body tail : IntParse.Bytes) (i j base : Int) (neg : Bool)
    (positive : 1 ≤ i) (bounded : j ≤ IntParse.ncu body) :
    IntParse.parseint t body i j base neg =
      IntParse.parseint t (pre ++ body ++ tail)
        ((pre.length : Int) + i) ((pre.length : Int) + j) base neg := by
  apply parseint_slice_congr
  · intro r hr hj
    exact (padded_cu pre body tail r (by omega) (by omega)).symm
  · simp only [IntParse.ncu] at bounded
    omega
  · simp only [IntParse.ncu] at bounded
    simp only [List.length_append]
    omega

end JuliaLean.Proofs.Search.parse
namespace JuliaLean.Proofs.Search.parse

open JuliaLean JuliaLean.ParsePrint

open IntegerCheckedLoop in
private theorem digitsAt_drop_digits (s : IntParse.Bytes) (base i : Int)
    (digits : List Int) (h : DigitsAt s base i digits) (count : Nat) :
    DigitsAt s base (i + (count : Int)) (digits.drop count) := by
  induction count generalizing i digits with
  | zero => simpa using h
  | succ count ih =>
    cases digits with
    | nil => trivial
    | cons d ds =>
      simpa only [List.drop_succ_cons, Int.natCast_add, Int.natCast_one,
        Int.add_assoc, Int.add_left_comm, Int.add_comm] using ih (i + 1) ds h.2

open IntegerArithmetic IntegerCheckedLoop IntegerCheckedOverflow IntegerNarrowing in
private theorem parseintOfPrefix (t : IntTy) (s : IntParse.Bytes)
    (i j base : Int) (neg : Bool) (digits : List Int) (count : Nat)
    (hblo : 2 ≤ base) (hbhi : base ≤ 62)
    (hsign : neg = true → t.signed = true) (hne : digits ≠ [])
    (hspan : j + 1 = i + (digits.length : Int))
    (hfuel : digits.length ≤ s.length + 1)
    (hdigits : ∀ d ∈ digits, 0 ≤ d ∧ d < base)
    (hread : DigitsAt s base i digits)
    (hcount : count ≤ digits.length)
    (hprefixFit : (digits.take count).foldl (fun n d => n * base + d) 0 ≤ (IntParse.uTy t).max)
    (hprefix : IntParse.safePrefix t s i j base =
      some (JInt.wrap (IntParse.uTy t)
        ((digits.take count).foldl (fun n d => n * base + d) 0), i + (count : Int))) :
    let magnitude := digits.foldl (fun n d => n * base + d) 0
    let value := if neg then -magnitude else magnitude
    IntParse.parseint t s i j base neg =
      .ok (if t.min ≤ value ∧ value ≤ t.max then .val (JInt.lit t value) else .overflow) := by
  let magnitude := digits.foldl (fun n d => n * base + d) 0
  let value := if neg then -magnitude else magnitude
  let prefixValue := (digits.take count).foldl (fun n d => n * base + d) 0
  have hu : IntParse.uTy t = .u64 ∨ IntParse.uTy t = .u128 := by
    unfold IntParse.uTy
    split <;> simp
  have hmag0 : 0 ≤ magnitude :=
    nonnegative_digit_fold base (by omega) digits (fun d hd => (hdigits d hd).1) 0 (by decide)
  have hpre0 : 0 ≤ prefixValue := nonnegative_digit_fold base (by omega)
    (digits.take count)
    (fun d hd => (hdigits d (List.mem_of_mem_take hd)).1) 0 (by decide)
  have hpreVal : (JInt.wrap (IntParse.uTy t) prefixValue).val = prefixValue :=
    unsigned_wrap_value hu prefixValue hpre0 hprefixFit
  have htailValue : (digits.drop count).foldl (fun n d => n * base + d)
      (JInt.wrap (IntParse.uTy t) prefixValue).val = magnitude := by
    rw [hpreVal]
    dsimp only [prefixValue, magnitude]
    rw [← List.foldl_append, List.take_append_drop]
  have htailSpan : j + 1 = (i + (count : Int)) + ((digits.drop count).length : Int) := by
    simp only [List.length_drop]
    omega
  have htailFuel : (digits.drop count).length ≤ s.length + 1 := by
    simp only [List.length_drop]
    omega
  have htailDigits : ∀ d ∈ digits.drop count, 0 ≤ d ∧ d < base :=
    fun d hd => hdigits d (List.mem_of_mem_drop hd)
  have htailRead := digitsAt_drop_digits s base i digits hread count
  have hlen : 0 < digits.length := List.length_pos_iff.mpr hne
  have hi : i ≤ j := by omega
  change IntParse.parseint t s i j base neg =
    .ok (if t.min ≤ value ∧ value ≤ t.max then .val (JInt.lit t value) else .overflow)
  simp only [IntParse.parseint, hi, not_true_eq_false, ite_false, hprefix]
  by_cases hmagFit : magnitude ≤ (IntParse.uTy t).max
  · have hmagVal := unsigned_wrap_value hu magnitude hmag0 hmagFit
    have hloop := checkedLoopExact hu t s base hblo hbhi (digits.drop count)
      (i + (count : Int)) j (s.length + 1) (JInt.wrap (IntParse.uTy t) prefixValue)
      htailSpan htailFuel htailDigits htailRead (by rw [htailValue]; exact hmagFit)
    rw [htailValue] at hloop
    dsimp only [prefixValue] at hloop
    simp only [hloop, Bind.bind, Except.bind]
    have hbound : (JInt.wrap (IntParse.uTy t) magnitude).val ≤
        (JInt.rem (IntParse.uTy t) (JInt.typemax t) + ofBool (IntParse.uTy t) neg).val ↔
        t.min ≤ value ∧ value ≤ t.max := by
      simpa only [hmagVal, value] using
        final_magnitude_bound t neg hsign (JInt.wrap (IntParse.uTy t) magnitude)
    by_cases hrange : t.min ≤ value ∧ value ≤ t.max
    · have hconvert := final_narrowing_exact t neg hsign
        (JInt.wrap (IntParse.uTy t) magnitude) (hbound.mpr hrange)
      have htarget : JInt.rem t (if neg then -(JInt.wrap (IntParse.uTy t) magnitude)
          else JInt.wrap (IntParse.uTy t) magnitude) = JInt.lit t value := by
        apply Subtype.ext
        rw [hconvert, hmagVal]
        exact (wrapInt_of_inRange t value hrange).symm
      simp [hbound.mpr hrange, hrange, htarget, Pure.pure, Except.pure]
    · have hbad := Int.lt_of_not_ge (fun h => hrange (hbound.mp h))
      simp [hbad, hrange, Pure.pure, Except.pure]
  · have hrange : ¬ (t.min ≤ value ∧ value ≤ t.max) := fun h =>
      hmagFit (representable_magnitude_fits_accumulator t neg hsign magnitude hmag0 h).2
    have hloop := checkedLoopOverflow hu t s base hblo hbhi (digits.drop count)
      (i + (count : Int)) j (s.length + 1) (JInt.wrap (IntParse.uTy t) prefixValue)
      htailSpan htailFuel htailDigits htailRead (by rw [htailValue]; omega)
    dsimp only [prefixValue] at hloop
    simp [hloop, hrange, Bind.bind, Except.bind, Pure.pure, Except.pure]

open IntegerCheckedLoop in
theorem checkedLoopAcceptedDigits {u : IntTy} (t : IntTy) (s : IntParse.Bytes)
    (j base : Int) (fuel : Nat) (i : Int) (n result : JInt u)
    (hspan : i ≤ j + 1) (hfuel : j + 1 - i ≤ (fuel : Int))
    (h : IntParse.checkedLoop t s j base fuel (n, i) = .ok (.inl result)) :
    ∃ digits : List Int, j + 1 = i + (digits.length : Int) ∧
      DigitsAt s base i digits ∧ ∀ d ∈ digits, 0 ≤ d ∧ d < base := by
  induction fuel generalizing i n with
  | zero => exact ⟨[], by simp; omega, trivial, by simp⟩
  | succ fuel ih =>
    by_cases hi : i ≤ j
    · let d := IntParse.digitvalue (IntParse.cu s i) base
      have hd : ¬ d.val ≥ base := by
        intro hd
        simp [IntParse.checkedLoop, hi, ← show d = IntParse.digitvalue (IntParse.cu s i) base from rfl,
          hd, Pure.pure, Except.pure] at h
      simp only [IntParse.checkedLoop, if_pos hi, ← show d =
        IntParse.digitvalue (IntParse.cu s i) base from rfl, if_neg hd] at h
      cases hm : JuliaLean.IntArith.Checked.mulWithOverflow n (JInt.wrap u base) with
      | error e => simp [hm, Bind.bind, Except.bind] at h
      | ok p =>
        rcases p with ⟨n', ovm⟩
        let q := JuliaLean.IntArith.Checked.addWithOverflow n' (JInt.rem u d)
        have hcheck : ¬ (ovm || q.2) = true := by
          intro hb
          simp [hm, Bind.bind, Except.bind, ← show q =
            JuliaLean.IntArith.Checked.addWithOverflow n' (JInt.rem u d) from rfl,
            hb, Pure.pure, Except.pure] at h
        have hrec : IntParse.checkedLoop t s j base fuel (q.1, i + 1) = .ok (.inl result) := by
          simpa [hm, Bind.bind, Except.bind, ← show q =
            JuliaLean.IntArith.Checked.addWithOverflow n' (JInt.rem u d) from rfl,
            hcheck] using h
        obtain ⟨ds, hs, hr, hb⟩ := ih (i + 1) q.1 (by omega) (by omega) hrec
        have hnonneg : 0 ≤ d.val := d.property.1
        exact ⟨d.val :: ds, by simp; omega, ⟨rfl, hr⟩, by
          simp only [List.forall_mem_cons]
          exact ⟨⟨hnonneg, by omega⟩, hb⟩⟩
    · exact ⟨[], by simp; omega, trivial, by simp⟩

open IntegerArithmetic IntegerCheckedLoop IntegerPrefixBounds in
private theorem parseintScalar (t : IntTy) (s : IntParse.Bytes)
    (i j base : Int) (neg : Bool) (digits : List Int)
    (hb0 : 2 ≤ base) (hb1 : base ≤ 62) (hb10 : base ≠ 10) (hb16 : base ≠ 16)
    (hsign : neg = true → t.signed = true) (hne : digits ≠ [])
    (hspan : j + 1 = i + (digits.length : Int))
    (hfuel : digits.length ≤ s.length + 1)
    (hdigits : ∀ d ∈ digits, 0 ≤ d ∧ d < base)
    (hread : DigitsAt s base i digits) :
    let magnitude := digits.foldl (fun n d => n * base + d) 0
    let value := if neg then -magnitude else magnitude
    IntParse.parseint t s i j base neg =
      .ok (if t.min ≤ value ∧ value ≤ t.max then .val (JInt.lit t value) else .overflow) := by
  let u := IntParse.uTy t
  have hu : u = .u64 ∨ u = .u128 := by
    unfold u IntParse.uTy
    split <;> simp
  have hz : 0 ≤ u.max := unsigned_max_nonnegative hu
  have hdec : (base == 10) = false := by simp [hb10]
  have hhex : (base == 16) = false := by simp [hb16]
  by_cases hsmall : t.bits < 32
  · apply parseintOfPrefix t s i j base neg digits 0 hb0 hb1 hsign hne hspan hfuel hdigits hread
      (by omega) (by simpa using hz)
    simp [IntParse.safePrefix, hdec, hsmall, JInt.lit]
  · let limit := IntParse.safedigits u base
    let count := min digits.length limit.toNat
    let k := min j (i + limit - 1)
    have hlimit : 0 ≤ limit := by
      change (0 : Int) ≤ (↑(if 2 ^ u.bits - 1 < base.toNat then 1 else
        IntParse.natDigits base.toNat 129 ((2 ^ u.bits - 1) / base.toNat) + 1) : Int) - 1
      split <;> simp <;> omega
    have hcount : count ≤ digits.length := Nat.min_le_left ..
    have hlength : (digits.take count).length = count := List.length_take_of_le hcount
    have hnext : k + 1 = i + (count : Int) := by
      dsimp only [k, count]
      by_cases h : (digits.length : Int) ≤ limit
      · rw [Int.min_eq_left (by omega), Nat.min_eq_left (by omega)]
        exact hspan
      · rw [Int.min_eq_right (by omega), Nat.min_eq_right (by omega)]
        omega
    have hpre : ∀ d ∈ digits.take count, 0 ≤ d ∧ d < base :=
      fun d hd => hdigits d (List.mem_of_mem_take hd)
    have hfit := safe_digit_prefix_fits hu base hb0 hb1 (digits.take count) hpre
      (by rw [hlength]; exact Nat.min_le_right ..)
    have hreadPre : DigitsAt s base i (digits.take count) := by
      clear hspan hfuel hdigits hne hlength hnext hpre hfit hcount
      generalize count = n
      induction n generalizing i digits with
      | zero => trivial
      | succ n ih =>
        cases digits with
        | nil => trivial
        | cons d ds => exact ⟨hread.1, ih (i + 1) ds hread.2⟩
    have hzero : (JInt.lit u 0).val = 0 := unsigned_wrap_value hu 0 (by decide) hz
    have hloop := SafePrefix.safeLoopExact hu s base hb0 hb1 (digits.take count) i k
      (s.length + 1) (JInt.lit u 0) (by rw [hlength]; exact hnext)
      (by rw [hlength]; omega) hpre hreadPre (by rw [hzero]; exact hfit)
    rw [hzero, hnext] at hloop
    exact parseintOfPrefix t s i j base neg digits count hb0 hb1 hsign hne hspan hfuel
      hdigits hread hcount hfit (by
        simpa only [IntParse.safePrefix, hdec, hhex, Bool.false_eq_true, ite_false, hsmall] using hloop)

/-! ### Represented digit bytes -/

theorem shape_wrap_byte (x : Int) (h : 0 ≤ x ∧ x ≤ 255) :
    wrapInt .u8 x = x := by
  apply wrapInt_of_inRange
  simpa [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] using h

theorem shape_digit_ascii (base : Int) (c : IntParse.Byte) (d : Nat)
    (h : Numerals.RepresentsDigit base c d) : 48 ≤ c.val ∧ c.val < 128 := by
  rcases h with ⟨_, h⟩
  rcases h with h | h | h | h <;> omega

theorem shape_decimal_digit_range (c : IntParse.Byte) (d : Nat)
    (h : Numerals.RepresentsDigit 10 c d) : 48 ≤ c.val ∧ c.val ≤ 57 := by
  rcases h with ⟨small, h⟩
  rcases h with h | h | h | h <;> omega

private theorem shape_digitvalue_eq (base : Int) (c : IntParse.Byte) (d : Nat)
    (h : Numerals.RepresentsDigit base c d) :
    (IntParse.digitvalue c base).val = (d : Int) := by
  rcases h with ⟨small, h⟩
  rcases h with h | h | h | h
  · have range : 48 ≤ c.val ∧ c.val ≤ 57 := by omega
    rw [IntParse.digitvalue, if_pos range]
    change wrapInt .u8 (c.val - 48) = (d : Int)
    rw [shape_wrap_byte (c.val - 48) (by omega)]
    omega
  · have notDecimal : ¬ (48 ≤ c.val ∧ c.val ≤ 57) := by omega
    have range : 65 ≤ c.val ∧ c.val ≤ 90 := by omega
    rw [IntParse.digitvalue, if_neg notDecimal, if_pos range]
    change wrapInt .u8 (wrapInt .u8 (c.val - 65) + 10) = (d : Int)
    rw [shape_wrap_byte (c.val - 65) (by omega),
      shape_wrap_byte (c.val - 65 + 10) (by omega)]
    omega
  · have notDecimal : ¬ (48 ≤ c.val ∧ c.val ≤ 57) := by omega
    have notUpper : ¬ (65 ≤ c.val ∧ c.val ≤ 90) := by omega
    have range : 97 ≤ c.val ∧ c.val ≤ 122 := by omega
    have smallBase : base ≤ 36 := h.1
    rw [IntParse.digitvalue, if_neg notDecimal, if_neg notUpper, if_pos range,
      if_pos smallBase]
    change wrapInt .u8 (wrapInt .u8 (c.val - 97) + 10) = (d : Int)
    rw [shape_wrap_byte (c.val - 97) (by omega),
      shape_wrap_byte (c.val - 97 + 10) (by omega)]
    omega
  · have notDecimal : ¬ (48 ≤ c.val ∧ c.val ≤ 57) := by omega
    have notUpper : ¬ (65 ≤ c.val ∧ c.val ≤ 90) := by omega
    have range : 97 ≤ c.val ∧ c.val ≤ 122 := by omega
    have largeBase : ¬ base ≤ 36 := by omega
    rw [IntParse.digitvalue, if_neg notDecimal, if_neg notUpper, if_pos range,
      if_neg largeBase]
    change wrapInt .u8 (wrapInt .u8 (c.val - 97) + 36) = (d : Int)
    rw [shape_wrap_byte (c.val - 97) (by omega),
      shape_wrap_byte (c.val - 97 + 36) (by omega)]
    omega

private theorem shape_digitvalue_lt (base : Int) (c : IntParse.Byte) (d : Nat)
    (h : Numerals.RepresentsDigit base c d) :
    (IntParse.digitvalue c base).val < base := by
  rw [shape_digitvalue_eq base c d h]
  exact h.1

open IntegerCheckedLoop in
private theorem shape_digitsAt (base : Int) (bytes : IntParse.Bytes) (digits : List Nat)
    (h : Numerals.RepresentsDigits base bytes digits) :
    ∀ (s : IntParse.Bytes) (i : Int),
      (∀ k : Int, 1 ≤ k → IntParse.cu s (i + k - 1) = IntParse.cu bytes k) →
      DigitsAt s base i (digits.map Int.ofNat) ∧
        ∀ d ∈ digits.map Int.ofNat, 0 ≤ d ∧ d < base := by
  induction bytes generalizing digits with
  | nil =>
    cases digits with
    | nil => intro s i _; simp [DigitsAt]
    | cons d ds => cases h
  | cons c cs ih =>
    cases digits with
    | nil => cases h
    | cons d ds =>
      intro s i hcu
      have tailCu (k : Int) (hk : 1 ≤ k) :
          IntParse.cu s (i + 1 + k - 1) = IntParse.cu cs k := by
        rw [show i + 1 + k - 1 = i + (1 + k) - 1 by omega, hcu (1 + k) (by omega)]
        exact prefixed_cu [c] cs k hk
      obtain ⟨hAt, hBounds⟩ := ih ds h.2 s (i + 1) tailCu
      have headCu : IntParse.cu s i = c := by
        simpa [show IntParse.cu (c :: cs) 1 = c from rfl] using hcu 1 (by decide)
      refine ⟨⟨headCu ▸ shape_digitvalue_eq base c d h.1, hAt⟩, ?_⟩
      simp only [List.map_cons, List.forall_mem_cons]
      exact ⟨⟨Int.ofNat_nonneg d, h.1.1⟩, hBounds⟩

theorem shape_represents_lengths (base : Int) (bytes : IntParse.Bytes)
    (digits : List Nat) (h : Numerals.RepresentsDigits base bytes digits) :
    bytes.length = digits.length := by
  induction bytes generalizing digits with
  | nil => cases digits <;> simp_all [Numerals.RepresentsDigits]
  | cons c cs ih =>
    cases digits with
    | nil => cases h
    | cons d ds => simp only [List.length_cons, ih ds h.2]

/-- Every one-based position inside a represented numeral holds a digit byte. -/
theorem shape_represented_cu (base : Int) :
    ∀ (bytes : IntParse.Bytes) (digits : List Nat),
      Numerals.RepresentsDigits base bytes digits →
      ∀ i : Int, 1 ≤ i → i ≤ IntParse.ncu bytes →
        ∃ d, Numerals.RepresentsDigit base (IntParse.cu bytes i) d := by
  intro bytes
  induction bytes with
  | nil =>
    intro digits represented i positive bounded
    have empty : i ≤ 0 := bounded
    omega
  | cons c cs ih =>
    intro digits represented i positive bounded
    cases digits with
    | nil => cases represented
    | cons d ds =>
      by_cases atHead : i = 1
      · subst atHead
        exact ⟨d, represented.1⟩
      · have size : i ≤ ((cs.length + 1 : Nat) : Int) := bounded
        have shifted : IntParse.cu (c :: cs) (1 + (i - 1)) = IntParse.cu cs (i - 1) :=
          prefixed_cu [c] cs (i - 1) (by omega)
        rw [show (1 : Int) + (i - 1) = i by omega] at shifted
        rw [shifted]
        exact ih ds represented.2 (i - 1) (by omega) (by
          show i - 1 ≤ ((cs.length : Nat) : Int)
          omega)

/-! ### The radix stage of `parseint_preamble`, `base/parse.jl:112-122` -/

def shapeRadixStage (s : IntParse.Bytes) (sgn base i j : Int) : Int × Int × Int :=
  if base == 0 then
    if i < j ∧ IntParse.cuN s i = 48 then
      let c := IntParse.cuN s (i + 1)
      let b : Int := if c = 98 then 2 else if c = 111 then 8 else if c = 120 then 16 else 10
      if b == 10 then (sgn, b, i) else (sgn, b, if i + 2 ≤ j then i + 2 else 0)
    else (sgn, 10, i)
  else (sgn, base, i)

theorem shape_preamble_unsigned (signed : Bool) (s : IntParse.Bytes)
    (base j start : Int)
    (skip : IntParse.skipspace s 1 j = start) (inside : ¬ start > j)
    (notMinus : IntParse.cuN s start ≠ 45) (notPlus : IntParse.cuN s start ≠ 43) :
    IntParse.preamble signed base s 1 j = shapeRadixStage s 1 base start j := by
  simp [IntParse.preamble, shapeRadixStage, skip, inside, notMinus, notPlus]

theorem shape_preamble_signed (s : IntParse.Bytes) (base j start nextIndex : Int)
    (skip : IntParse.skipspace s 1 j = start) (inside : ¬ start > j)
    (signHere : IntParse.cuN s start = 45 ∨ IntParse.cuN s start = 43)
    (after : IntParse.skipspace s (start + 1) j = nextIndex)
    (remaining : ¬ nextIndex > j) :
    IntParse.preamble true base s 1 j =
      shapeRadixStage s (if IntParse.cuN s start = 45 then -1 else 1) base nextIndex j := by
  rcases signHere with minus | plus
  · simp [IntParse.preamble, shapeRadixStage, skip, inside, minus, after, remaining]
  · have notMinus : IntParse.cuN s start ≠ 45 := by omega
    simp [IntParse.preamble, shapeRadixStage, skip, inside, plus, notMinus, after, remaining]

theorem shape_valid
    (base : Int) (Q bytes trailing : IntParse.Bytes) (digits : List Nat)
    (represented : Numerals.RepresentsDigits base bytes digits) :
    ∀ p, (Q.length : Int) + 1 ≤ p → p ≤ (Q.length : Int) + IntParse.ncu bytes →
      (IntParse.digitvalue (IntParse.cu (Q ++ bytes ++ trailing) p) base).val < base := by
  intro p lower upper
  have moved := padded_cu Q bytes trailing (p - (Q.length : Int)) (by omega) (by omega)
  rw [show (Q.length : Int) + (p - (Q.length : Int)) = p by omega] at moved
  obtain ⟨digit, isDigit⟩ := shape_represented_cu base bytes digits represented
    (p - (Q.length : Int)) (by omega) (by omega)
  rw [moved]
  exact shape_digitvalue_lt base _ digit isDigit

/-! ### From the backend result to the public entry points -/

private theorem shape_scan_to_end (s : IntParse.Bytes) (base j : Int) (steps : List Nat)
    (i : Int) (hi : i ≤ j + 1)
    (hvalid : ∀ p, i ≤ p → p ≤ j →
      (IntParse.digitvalue (IntParse.cu s p) base).val < base)
    (hfuel : j + 1 - i ≤ (steps.length : Int)) :
    steps.foldl (fun p _ =>
      if p ≤ j ∧ (IntParse.digitvalue (IntParse.cu s p) base).val < base
      then p + 1 else p) i = j + 1 := by
  induction steps generalizing i with
  | nil =>
    simp only [List.foldl_nil]
    simp only [List.length_nil] at hfuel
    omega
  | cons x xs ih =>
    by_cases hgo : i ≤ j
    · have hv := hvalid i (Int.le_refl i) hgo
      simp only [List.foldl_cons, hgo, hv, and_self, ite_true]
      apply ih (i + 1)
      · omega
      · intro p hip hpj
        apply hvalid p <;> omega
      · simp only [List.length_cons, Int.natCast_add, Int.natCast_one] at hfuel
        omega
    · have hstop : ¬ (i ≤ j ∧ (IntParse.digitvalue (IntParse.cu s i) base).val < base) :=
        fun h => hgo h.1
      simp only [List.foldl_cons, hstop, ite_false]
      apply ih i hi hvalid
      simp only [List.length_cons, Int.natCast_add, Int.natCast_one] at hfuel
      omega

private theorem shape_throw
    (t : IntTy) (s : IntParse.Bytes) (j sgn base d k stop : Int)
    (sgnNonzero : sgn ≠ 0) (baseLower : 2 ≤ base) (baseUpper : base ≤ 62)
    (digitNonzero : d ≠ 0)
    (back : IntParse.skipspaceBack s d j = k)
    (scan : (List.range (s.length + 1)).foldl (fun p _ =>
        if p ≤ k ∧ (IntParse.digitvalue (IntParse.cu s p) base).val < base
        then p + 1 else p) d = stop)
    (advanced : stop > d)
    (overflow : IntParse.parseint t s d (stop - 1) base (decide (sgn < 0)) = .ok .overflow) :
    IntParse.throwParseintError t s j sgn base d =
      .ok (.overflowError "overflow parsing") := by
  simp [IntParse.throwParseintError, sgnNonzero, digitNonzero, baseLower, baseUpper,
    back, scan, advanced, overflow, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Both public entry points, given the preamble result, the trimmed end of
the digit interval, and validity of every byte in that interval. -/
theorem shape_public
    (t : IntTy) (buf : IntParse.Bytes) (requested : Option Int) (initial sgn base d k : Int)
    (baseOk : IntParse.validBase requested = .ok initial)
    (pre : IntParse.preamble t.signed initial buf 1 (IntParse.ncu buf) = (sgn, base, d))
    (sgnNonzero : sgn ≠ 0) (baseLower : 2 ≤ base) (baseUpper : base ≤ 62)
    (digitNonzero : d ≠ 0)
    (back : IntParse.skipspaceBack buf d (IntParse.ncu buf) = k)
    (inside : d ≤ k)
    (valid : ∀ p, d ≤ p → p ≤ k →
      (IntParse.digitvalue (IntParse.cu buf p) base).val < base)
    (fuel : k + 1 - d ≤ ((buf.length + 1 : Nat) : Int)) :
    (∀ v : JInt t,
      IntParse.parseint t buf d k base (decide (sgn < 0)) = .ok (.val v) →
      IntParse.tryparse t buf requested = .ok (some v) ∧ IntParse.parse t buf requested = .ok v) ∧
    (IntParse.parseint t buf d k base (decide (sgn < 0)) = .ok .overflow →
      IntParse.tryparse t buf requested = .ok none ∧
      ∃ message, IntParse.parse t buf requested = .error (.overflowError message)) := by
  have enabled : sgn ≠ 0 ∧ 2 ≤ base ∧ base ≤ 62 ∧ d ≠ 0 :=
    ⟨sgnNonzero, baseLower, baseUpper, digitNonzero⟩
  constructor
  · intro v parsed
    have core : IntParse.parseintUtf8Core t buf 1 (IntParse.ncu buf) initial = .ok (.inl v) := by
      rw [parseintUtf8Core_eq_slowPath t buf 1 (IntParse.ncu buf) initial (by omega), pre,
        IntParse.slowPath, if_pos enabled, back, parsed]
      all_goals rfl
    have tried : IntParse.tryparse t buf requested = .ok (some v) := by
      simp [IntParse.tryparse, baseOk, IntParse.parseintUtf8, core,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
    exact ⟨tried, (parseTryparseSuccessAgreement t buf requested v).mpr tried⟩
  · intro parsed
    have core : IntParse.parseintUtf8Core t buf 1 (IntParse.ncu buf) initial =
        .ok (.inr ⟨sgn, base, d⟩) := by
      rw [parseintUtf8Core_eq_slowPath t buf 1 (IntParse.ncu buf) initial (by omega), pre,
        IntParse.slowPath, if_pos enabled, back, parsed]
      all_goals rfl
    have scan := shape_scan_to_end buf base k (List.range (buf.length + 1)) d
      (by omega) valid (by rw [List.length_range]; exact fuel)
    have thrown := shape_throw t buf (IntParse.ncu buf) sgn base d k (k + 1)
      sgnNonzero baseLower baseUpper digitNonzero back scan (by omega)
      (by rw [show k + 1 - 1 = k by omega]; exact parsed)
    refine ⟨?_, "overflow parsing", ?_⟩
    · simp [IntParse.tryparse, baseOk, IntParse.parseintUtf8, core,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
    · simp [IntParse.parse, baseOk, IntParse.parseintUtf8, core, thrown,
        Bind.bind, Except.bind, Pure.pure, Except.pure]

end JuliaLean.Proofs.Search.parse

namespace JuliaLean.Proofs.Search.parse.Grammar

open JuliaLean JuliaLean.ParsePrint

/-- The digit-loop obligation shared by the two public grammar wrappers below.
On a buffer consisting of exactly the represented digits, read over the whole
one-based interval, the supplied backend returns the exact value when the
signed mathematical value fits the target type and reports overflow otherwise.
All whitespace, sign and radix-prefix handling is discharged by the wrappers. -/
def RepresentedParseintContract : Prop :=
  ∀ (t : IntTy) (base : Int) (neg : Bool) (bytes : IntParse.Bytes)
      (digits : List Nat) (value : Int),
    2 ≤ base → base ≤ 62 → digits ≠ [] → (neg = true → t.signed = true) →
    Numerals.RepresentsDigits base bytes digits →
    value = (if neg then -Numerals.positionalValue base digits
      else Numerals.positionalValue base digits) →
    ((t.min ≤ value ∧ value ≤ t.max) →
      IntParse.parseint t bytes 1 (IntParse.ncu bytes) base neg =
        .ok (.val (JInt.lit t value))) ∧
    ((value < t.min ∨ t.max < value) →
      IntParse.parseint t bytes 1 (IntParse.ncu bytes) base neg = .ok .overflow)

end JuliaLean.Proofs.Search.parse.Grammar
namespace JuliaLean.Proofs.Search.parse

open JuliaLean JuliaLean.ParsePrint

/-! ### Byte lanes of a 64-bit word -/

/-- Little-endian byte lanes: `b0` is the lowest byte. -/
private def pdWord (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Nat :=
  b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))))))

private theorem pdWordInj (a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 : Nat)
    (ha0 : a0 < 256) (ha1 : a1 < 256) (ha2 : a2 < 256) (ha3 : a3 < 256)
    (ha4 : a4 < 256) (ha5 : a5 < 256) (ha6 : a6 < 256) (ha7 : a7 < 256)
    (hc0 : c0 < 256) (hc1 : c1 < 256) (hc2 : c2 < 256) (hc3 : c3 < 256)
    (hc4 : c4 < 256) (hc5 : c5 < 256) (hc6 : c6 < 256) (hc7 : c7 < 256)
    (h : pdWord a0 a1 a2 a3 a4 a5 a6 a7 = pdWord c0 c1 c2 c3 c4 c5 c6 c7) :
    a0 = c0 ∧ a1 = c1 ∧ a2 = c2 ∧ a3 = c3 ∧ a4 = c4 ∧ a5 = c5 ∧ a6 = c6 ∧ a7 = c7 := by
  unfold pdWord at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ### `UInt64` operations as `Nat` operations -/

private theorem pdU64Ext (x y : JInt .u64) (h : x.val.toNat = y.val.toNat) : x = y := by
  have hx : 0 ≤ x.val := x.property.1
  have hy : 0 ≤ y.val := y.property.1
  apply Subtype.ext
  omega

private theorem pdBandNat (x y : JInt .u64) :
    (band x y).val.toNat = x.val.toNat &&& y.val.toNat := by
  change (JInt.wrap .u64 ((x.val.toNat &&& y.val.toNat : Nat) : Int)).val.toNat = _
  rw [u64WrapNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left (underscoreWordBound x))

private theorem pdOrNat (x y : JInt .u64) :
    (bor x y).val.toNat = x.val.toNat ||| y.val.toNat := by
  change (JInt.wrap .u64 ((x.val.toNat ||| y.val.toNat : Nat) : Int)).val.toNat = _
  rw [u64WrapNat]
  exact Nat.mod_eq_of_lt
    (Nat.or_lt_two_pow (underscoreWordBound x) (underscoreWordBound y))

private theorem pdShrNat (x : JInt .u64) (shift : Nat) :
    (shr x shift).val.toNat = x.val.toNat / 2 ^ shift := by
  change (JInt.wrap .u64 ((x.val.toNat / 2 ^ shift : Nat) : Int)).val.toNat = _
  rw [u64WrapNat]
  exact Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (underscoreWordBound x))

private theorem pdAddNat (x y : JInt .u64) :
    (x + y).val.toNat = (x.val.toNat + y.val.toNat) % 2 ^ 64 := by
  have hx : 0 ≤ x.val := x.property.1
  have hy : 0 ≤ y.val := y.property.1
  have cast : x.val + y.val = ((x.val.toNat + y.val.toNat : Nat) : Int) := by omega
  change (wrapInt .u64 (x.val + y.val)).toNat = _
  rw [cast]
  change (JInt.wrap .u64 ((x.val.toNat + y.val.toNat : Nat) : Int)).val.toNat = _
  exact u64WrapNat _

private theorem pdMulNat (x y : JInt .u64) :
    (x * y).val.toNat = (x.val.toNat * y.val.toNat) % 2 ^ 64 := by
  have hx : 0 ≤ x.val := x.property.1
  have hy : 0 ≤ y.val := y.property.1
  have cast : x.val * y.val = ((x.val.toNat * y.val.toNat : Nat) : Int) := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]
  change (wrapInt .u64 (x.val * y.val)).toNat = _
  rw [cast]
  change (JInt.wrap .u64 ((x.val.toNat * y.val.toNat : Nat) : Int)).val.toNat = _
  exact u64WrapNat _

private theorem pdSubNat (x y : JInt .u64) (h : y.val.toNat ≤ x.val.toNat) :
    (x - y).val.toNat = x.val.toNat - y.val.toNat := by
  have hx : 0 ≤ x.val := x.property.1
  have hy : 0 ≤ y.val := y.property.1
  have cast : x.val - y.val = ((x.val.toNat - y.val.toNat : Nat) : Int) := by omega
  change (wrapInt .u64 (x.val - y.val)).toNat = _
  rw [cast]
  change (JInt.wrap .u64 ((x.val.toNat - y.val.toNat : Nat) : Int)).val.toNat = _
  rw [u64WrapNat]
  exact Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (underscoreWordBound x))

/-! ### Lane-wise `&&&` -/

private theorem pdAndLane (a x m y : Nat) (ha : a < 256) (hm : m < 256) :
    (a + 256 * x) &&& (m + 256 * y) = (a &&& m) + 256 * (x &&& y) := by
  have hmod : ((a + 256 * x) &&& (m + 256 * y)) % 2 ^ 8 =
      ((a + 256 * x) % 2 ^ 8) &&& ((m + 256 * y) % 2 ^ 8) := Nat.and_mod_two_pow
  have hdiv : ((a + 256 * x) &&& (m + 256 * y)) / 2 ^ 8 =
      ((a + 256 * x) / 2 ^ 8) &&& ((m + 256 * y) / 2 ^ 8) := Nat.and_div_two_pow
  have ea : (a + 256 * x) % 2 ^ 8 = a := by
    simp only [Nat.reducePow]
    omega
  have em : (m + 256 * y) % 2 ^ 8 = m := by
    simp only [Nat.reducePow]
    omega
  have ex : (a + 256 * x) / 2 ^ 8 = x := by
    simp only [Nat.reducePow]
    omega
  have ey : (m + 256 * y) / 2 ^ 8 = y := by
    simp only [Nat.reducePow]
    omega
  rw [ea, em] at hmod
  rw [ex, ey] at hdiv
  simp only [Nat.reducePow] at hmod hdiv
  omega

private theorem pdAndWord (a0 a1 a2 a3 a4 a5 a6 a7 m0 m1 m2 m3 m4 m5 m6 m7 : Nat)
    (ha0 : a0 < 256) (ha1 : a1 < 256) (ha2 : a2 < 256) (ha3 : a3 < 256)
    (ha4 : a4 < 256) (ha5 : a5 < 256) (ha6 : a6 < 256)
    (hm0 : m0 < 256) (hm1 : m1 < 256) (hm2 : m2 < 256) (hm3 : m3 < 256)
    (hm4 : m4 < 256) (hm5 : m5 < 256) (hm6 : m6 < 256) :
    pdWord a0 a1 a2 a3 a4 a5 a6 a7 &&& pdWord m0 m1 m2 m3 m4 m5 m6 m7 =
      pdWord (a0 &&& m0) (a1 &&& m1) (a2 &&& m2) (a3 &&& m3)
        (a4 &&& m4) (a5 &&& m5) (a6 &&& m6) (a7 &&& m7) := by
  unfold pdWord
  rw [pdAndLane a0 _ m0 _ ha0 hm0, pdAndLane a1 _ m1 _ ha1 hm1,
    pdAndLane a2 _ m2 _ ha2 hm2, pdAndLane a3 _ m3 _ ha3 hm3,
    pdAndLane a4 _ m4 _ ha4 hm4, pdAndLane a5 _ m5 _ ha5 hm5,
    pdAndLane a6 _ m6 _ ha6 hm6]

private theorem pdAndFF (a : Nat) (h : a < 256) : a &&& 255 = a := by
  have e : a &&& 2 ^ 8 - 1 = a % 2 ^ 8 := Nat.and_two_pow_sub_one_eq_mod a 8
  simp only [Nat.reducePow, Nat.reduceSub] at e
  omega

private theorem pdHighNibble (a : Nat) (h : 48 ≤ a ∧ a ≤ 63) : a &&& 240 = 48 := by
  have split16 : a = 48 ∨ a = 49 ∨ a = 50 ∨ a = 51 ∨ a = 52 ∨ a = 53 ∨ a = 54 ∨ a = 55 ∨
      a = 56 ∨ a = 57 ∨ a = 58 ∨ a = 59 ∨ a = 60 ∨ a = 61 ∨ a = 62 ∨ a = 63 := by omega
  rcases split16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem pdHighNibbleInv (a : Nat) (h : a &&& 240 = 48) (ha : a < 256) :
    48 ≤ a ∧ a ≤ 63 := by
  have hd : (a &&& 240) / 2 ^ 4 = a / 2 ^ 4 &&& 240 / 2 ^ 4 := Nat.and_div_two_pow
  have hm : a / 2 ^ 4 &&& 2 ^ 4 - 1 = a / 2 ^ 4 % 2 ^ 4 :=
    Nat.and_two_pow_sub_one_eq_mod _ 4
  rw [h] at hd
  simp only [Nat.reducePow, Nat.reduceDiv, Nat.reduceSub] at hd hm
  omega

private theorem pdHighMod (s : Nat) : (s &&& 240) % 16 = 0 := by
  have h : (s &&& 240) % 2 ^ 4 = (s % 2 ^ 4) &&& (240 % 2 ^ 4) := Nat.and_mod_two_pow
  simp only [Nat.reducePow, Nat.reduceMod, Nat.and_zero] at h
  exact h

private theorem pdHighLe (s : Nat) : s &&& 240 ≤ 240 := Nat.and_le_right

private theorem pdHighLt (s : Nat) : s &&& 240 < 256 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem pdMaskHigh (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : 48 ≤ b0 ∧ b0 ≤ 63) (h1 : 48 ≤ b1 ∧ b1 ≤ 63) (h2 : 48 ≤ b2 ∧ b2 ≤ 63)
    (h3 : 48 ≤ b3 ∧ b3 ≤ 63) (h4 : 48 ≤ b4 ∧ b4 ≤ 63) (h5 : 48 ≤ b5 ∧ b5 ≤ 63)
    (h6 : 48 ≤ b6 ∧ b6 ≤ 63) (h7 : 48 ≤ b7 ∧ b7 ≤ 63) :
    pdWord b0 b1 b2 b3 b4 b5 b6 b7 &&& 0xf0f0f0f0f0f0f0f0 = 0x3030303030303030 := by
  have mask : (0xf0f0f0f0f0f0f0f0 : Nat) = pdWord 240 240 240 240 240 240 240 240 := by
    decide
  have out : (0x3030303030303030 : Nat) = pdWord 48 48 48 48 48 48 48 48 := by decide
  rw [mask, out,
    pdAndWord b0 b1 b2 b3 b4 b5 b6 b7 240 240 240 240 240 240 240 240
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    pdHighNibble b0 h0, pdHighNibble b1 h1, pdHighNibble b2 h2, pdHighNibble b3 h3,
    pdHighNibble b4 h4, pdHighNibble b5 h5, pdHighNibble b6 h6, pdHighNibble b7 h7]

private theorem pdMaskLow (e0 e1 e2 e3 e4 e5 e6 e7 : Nat)
    (h0 : e0 < 256) (h1 : e1 < 256) (h2 : e2 < 256) (h3 : e3 < 256)
    (h4 : e4 < 256) (h5 : e5 < 256) (h6 : e6 < 256) :
    pdWord e0 e1 e2 e3 e4 e5 e6 e7 &&& 0x000000ff000000ff =
      pdWord e0 0 0 0 e4 0 0 0 := by
  have mask : (0x000000ff000000ff : Nat) = pdWord 255 0 0 0 255 0 0 0 := by decide
  rw [mask,
    pdAndWord e0 e1 e2 e3 e4 e5 e6 e7 255 0 0 0 255 0 0 0 h0 h1 h2 h3 h4 h5 h6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [Nat.and_zero, pdAndFF e0 h0, pdAndFF e4 h4]

/-! ### `isdigits8` accepts exactly eight ASCII digits -/

private theorem pdIsdigits8Accepts (w : JInt .u64) (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : 48 ≤ b0 ∧ b0 ≤ 57) (h1 : 48 ≤ b1 ∧ b1 ≤ 57) (h2 : 48 ≤ b2 ∧ b2 ≤ 57)
    (h3 : 48 ≤ b3 ∧ b3 ≤ 57) (h4 : 48 ≤ b4 ∧ b4 ≤ 57) (h5 : 48 ≤ b5 ∧ b5 ≤ 57)
    (h6 : 48 ≤ b6 ∧ b6 ≤ 57) (h7 : 48 ≤ b7 ∧ b7 ≤ 57)
    (hw : w.val.toNat = pdWord b0 b1 b2 b3 b4 b5 b6 b7) :
    IntParse.isdigits8 w = true := by
  have maskNat : (JInt.lit .u64 0xf0f0f0f0f0f0f0f0).val.toNat = 0xf0f0f0f0f0f0f0f0 := by
    decide
  have sixNat : (JInt.lit .u64 0x0606060606060606).val.toNat = 0x0606060606060606 := by
    decide
  have outNat : (JInt.lit .u64 0x3030303030303030).val.toNat = 0x3030303030303030 := by
    decide
  have first : band w (JInt.lit .u64 0xf0f0f0f0f0f0f0f0) =
      JInt.lit .u64 0x3030303030303030 := by
    apply pdU64Ext
    rw [pdBandNat, hw, maskNat, outNat]
    exact pdMaskHigh b0 b1 b2 b3 b4 b5 b6 b7 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have sum : (w + JInt.lit .u64 0x0606060606060606).val.toNat =
      pdWord (b0 + 6) (b1 + 6) (b2 + 6) (b3 + 6) (b4 + 6) (b5 + 6) (b6 + 6) (b7 + 6) := by
    rw [pdAddNat, hw, sixNat]
    unfold pdWord
    simp only [Nat.reducePow]
    omega
  have second : band (w + JInt.lit .u64 0x0606060606060606)
      (JInt.lit .u64 0xf0f0f0f0f0f0f0f0) = JInt.lit .u64 0x3030303030303030 := by
    apply pdU64Ext
    rw [pdBandNat, sum, maskNat, outNat]
    exact pdMaskHigh (b0 + 6) (b1 + 6) (b2 + 6) (b3 + 6) (b4 + 6) (b5 + 6) (b6 + 6) (b7 + 6)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have word : bor (band w (JInt.lit .u64 0xf0f0f0f0f0f0f0f0))
      (shr (band (w + JInt.lit .u64 0x0606060606060606)
        (JInt.lit .u64 0xf0f0f0f0f0f0f0f0)) 4) = JInt.lit .u64 0x3333333333333333 := by
    calc bor (band w (JInt.lit .u64 0xf0f0f0f0f0f0f0f0))
          (shr (band (w + JInt.lit .u64 0x0606060606060606)
            (JInt.lit .u64 0xf0f0f0f0f0f0f0f0)) 4)
        = bor (JInt.lit .u64 0x3030303030303030)
            (shr (JInt.lit .u64 0x3030303030303030) 4) := by
          rw [first, second]
      _ = JInt.lit .u64 0x3333333333333333 := by
          apply pdU64Ext
          decide
  have value : (bor (band w (JInt.lit .u64 0xf0f0f0f0f0f0f0f0))
      (shr (band (w + JInt.lit .u64 0x0606060606060606)
        (JInt.lit .u64 0xf0f0f0f0f0f0f0f0)) 4)).val = 0x3333333333333333 :=
    (congrArg (fun x : JInt .u64 => x.val) word).trans (by decide)
  simpa only [IntParse.isdigits8, beq_iff_eq] using value

/-! ### `digits8` computes the radix-10 value -/

private theorem pdCombine (e0 e2 e4 e6 : Nat)
    (h0 : e0 ≤ 99) (h2 : e2 ≤ 99) (h4 : e4 ≤ 99) (h6 : e6 ≤ 99) :
    ((e0 + 4294967296 * e4) * 4294967296000100 % 18446744073709551616 +
      (e2 + 4294967296 * e6) * 42949672960001 % 18446744073709551616) %
        18446744073709551616 / 4294967296 =
      1000000 * e0 + 10000 * e2 + 100 * e4 + e6 := by
  have first : (e0 + 4294967296 * e4) * 4294967296000100 % 18446744073709551616 =
      100 * e0 + 4294967296 * (1000000 * e0 + 100 * e4) := by
    have split : (e0 + 4294967296 * e4) * 4294967296000100 =
        (100 * e0 + 4294967296 * (1000000 * e0 + 100 * e4)) +
          18446744073709551616 * (1000000 * e4) := by omega
    rw [split, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have second : (e2 + 4294967296 * e6) * 42949672960001 % 18446744073709551616 =
      e2 + 4294967296 * (10000 * e2 + e6) := by
    have split : (e2 + 4294967296 * e6) * 42949672960001 =
        (e2 + 4294967296 * (10000 * e2 + e6)) +
          18446744073709551616 * (10000 * e6) := by omega
    rw [split, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have total : (100 * e0 + 4294967296 * (1000000 * e0 + 100 * e4)) +
      (e2 + 4294967296 * (10000 * e2 + e6)) =
      (100 * e0 + e2) +
        4294967296 * (1000000 * e0 + 10000 * e2 + 100 * e4 + e6) := by omega
  have small : (100 * e0 + e2) +
      4294967296 * (1000000 * e0 + 10000 * e2 + 100 * e4 + e6) <
        18446744073709551616 := by omega
  have low : 100 * e0 + e2 < 4294967296 := by omega
  rw [first, second, total, Nat.mod_eq_of_lt small,
    Nat.add_mul_div_left _ _ (by decide : 0 < 4294967296),
    Nat.div_eq_of_lt low, Nat.zero_add]

/-- `w*10 + (w >> 8)`: adjacent digit pairs land in the even lanes. -/
private theorem pdStep2 (x : JInt .u64) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat)
    (h0 : d0 ≤ 9) (h1 : d1 ≤ 9) (h2 : d2 ≤ 9) (h3 : d3 ≤ 9)
    (h4 : d4 ≤ 9) (h5 : d5 ≤ 9) (h6 : d6 ≤ 9) (h7 : d7 ≤ 9)
    (hx : x.val.toNat = pdWord d0 d1 d2 d3 d4 d5 d6 d7) :
    (x * JInt.lit .u64 10 + shr x 8).val.toNat =
      pdWord (10 * d0 + d1) (10 * d1 + d2) (10 * d2 + d3) (10 * d3 + d4)
        (10 * d4 + d5) (10 * d5 + d6) (10 * d6 + d7) (10 * d7) := by
  have c10 : (JInt.lit .u64 10).val.toNat = 10 := by decide
  have e1 : pdWord d0 d1 d2 d3 d4 d5 d6 d7 * 10 =
      pdWord (10 * d0) (10 * d1) (10 * d2) (10 * d3) (10 * d4) (10 * d5) (10 * d6)
        (10 * d7) := by
    unfold pdWord
    omega
  have l1 : pdWord (10 * d0) (10 * d1) (10 * d2) (10 * d3) (10 * d4) (10 * d5) (10 * d6)
      (10 * d7) < 2 ^ 64 := by
    unfold pdWord
    simp only [Nat.reducePow]
    omega
  have e2 : pdWord d0 d1 d2 d3 d4 d5 d6 d7 / 2 ^ 8 = pdWord d1 d2 d3 d4 d5 d6 d7 0 := by
    unfold pdWord
    simp only [Nat.reducePow]
    omega
  have e3 : pdWord (10 * d0) (10 * d1) (10 * d2) (10 * d3) (10 * d4) (10 * d5) (10 * d6)
      (10 * d7) + pdWord d1 d2 d3 d4 d5 d6 d7 0 =
      pdWord (10 * d0 + d1) (10 * d1 + d2) (10 * d2 + d3) (10 * d3 + d4)
        (10 * d4 + d5) (10 * d5 + d6) (10 * d6 + d7) (10 * d7) := by
    unfold pdWord
    omega
  have l3 : pdWord (10 * d0 + d1) (10 * d1 + d2) (10 * d2 + d3) (10 * d3 + d4)
      (10 * d4 + d5) (10 * d5 + d6) (10 * d6 + d7) (10 * d7) < 2 ^ 64 := by
    unfold pdWord
    simp only [Nat.reducePow]
    omega
  rw [pdAddNat, pdMulNat, pdShrNat, hx, c10, e1, Nat.mod_eq_of_lt l1, e2, e3,
    Nat.mod_eq_of_lt l3]

/-- The two mask-multiply steps and the final shift of `digits8`. -/
private theorem pdTail (x : JInt .u64) (e0 e1 e2 e3 e4 e5 e6 e7 : Nat)
    (h0 : e0 ≤ 99) (h1 : e1 ≤ 99) (h2 : e2 ≤ 99) (h3 : e3 ≤ 99)
    (h4 : e4 ≤ 99) (h5 : e5 ≤ 99) (h6 : e6 ≤ 99) (h7 : e7 ≤ 99)
    (hx : x.val.toNat = pdWord e0 e1 e2 e3 e4 e5 e6 e7) :
    (shr (band x (JInt.lit .u64 0x000000ff000000ff) * JInt.lit .u64 0x000f424000000064 +
      band (shr x 16) (JInt.lit .u64 0x000000ff000000ff) *
        JInt.lit .u64 0x0000271000000001) 32).val.toNat =
      1000000 * e0 + 10000 * e2 + 100 * e4 + e6 := by
  have cm : (JInt.lit .u64 0x000000ff000000ff).val.toNat = 0x000000ff000000ff := by decide
  have ck1 : (JInt.lit .u64 0x000f424000000064).val.toNat = 4294967296000100 := by decide
  have ck2 : (JInt.lit .u64 0x0000271000000001).val.toNat = 42949672960001 := by decide
  have low : (band x (JInt.lit .u64 0x000000ff000000ff)).val.toNat =
      e0 + 4294967296 * e4 := by
    rw [pdBandNat, hx, cm,
      pdMaskLow e0 e1 e2 e3 e4 e5 e6 e7 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]
    unfold pdWord
    omega
  have shifted : pdWord e0 e1 e2 e3 e4 e5 e6 e7 / 2 ^ 16 =
      pdWord e2 e3 e4 e5 e6 e7 0 0 := by
    unfold pdWord
    simp only [Nat.reducePow]
    omega
  have high : (band (shr x 16) (JInt.lit .u64 0x000000ff000000ff)).val.toNat =
      e2 + 4294967296 * e6 := by
    rw [pdBandNat, pdShrNat, hx, shifted, cm,
      pdMaskLow e2 e3 e4 e5 e6 e7 0 0 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]
    unfold pdWord
    omega
  rw [pdShrNat, pdAddNat, pdMulNat, pdMulNat, low, high, ck1, ck2]
  simp only [Nat.reducePow]
  exact pdCombine e0 e2 e4 e6 h0 h2 h4 h6

private theorem pdDigits8Value (w : JInt .u64) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat)
    (h0 : d0 ≤ 9) (h1 : d1 ≤ 9) (h2 : d2 ≤ 9) (h3 : d3 ≤ 9)
    (h4 : d4 ≤ 9) (h5 : d5 ≤ 9) (h6 : d6 ≤ 9) (h7 : d7 ≤ 9)
    (hw : w.val.toNat = pdWord (d0 + 48) (d1 + 48) (d2 + 48) (d3 + 48)
      (d4 + 48) (d5 + 48) (d6 + 48) (d7 + 48)) :
    (IntParse.digits8 w).val.toNat =
      10000000 * d0 + 1000000 * d1 + 100000 * d2 + 10000 * d3 +
        1000 * d4 + 100 * d5 + 10 * d6 + d7 := by
  have c30 : (JInt.lit .u64 0x3030303030303030).val.toNat = 0x3030303030303030 := by
    decide
  have below : (JInt.lit .u64 0x3030303030303030).val.toNat ≤ w.val.toNat := by
    rw [hw, c30]
    unfold pdWord
    omega
  have s1 : (w - JInt.lit .u64 0x3030303030303030).val.toNat =
      pdWord d0 d1 d2 d3 d4 d5 d6 d7 := by
    rw [pdSubNat w _ below, hw, c30]
    unfold pdWord
    omega
  have s2 := pdStep2 (w - JInt.lit .u64 0x3030303030303030)
    d0 d1 d2 d3 d4 d5 d6 d7 h0 h1 h2 h3 h4 h5 h6 h7 s1
  have tail := pdTail
    ((w - JInt.lit .u64 0x3030303030303030) * JInt.lit .u64 10 +
      shr (w - JInt.lit .u64 0x3030303030303030) 8)
    (10 * d0 + d1) (10 * d1 + d2) (10 * d2 + d3) (10 * d3 + d4)
    (10 * d4 + d5) (10 * d5 + d6) (10 * d6 + d7) (10 * d7)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    s2
  exact tail.trans (by omega)

/-! ### Buffer-level statements -/

private theorem pdCuNBound (buf : IntParse.Bytes) (j : Int) : IntParse.cuN buf j < 256 := by
  have h := (IntParse.cu buf j).property
  change 0 ≤ (IntParse.cu buf j).val ∧ (IntParse.cu buf j).val ≤ 255 at h
  change (IntParse.cu buf j).val.toNat < 256
  omega

private theorem pdLoad8Nat (buf : IntParse.Bytes) (i : Int) :
    (IntParse.load8 buf i).val.toNat =
      pdWord (IntParse.cuN buf (i + ((0 : Nat) : Int)))
        (IntParse.cuN buf (i + ((1 : Nat) : Int)))
        (IntParse.cuN buf (i + ((2 : Nat) : Int)))
        (IntParse.cuN buf (i + ((3 : Nat) : Int)))
        (IntParse.cuN buf (i + ((4 : Nat) : Int)))
        (IntParse.cuN buf (i + ((5 : Nat) : Int)))
        (IntParse.cuN buf (i + ((6 : Nat) : Int)))
        (IntParse.cuN buf (i + ((7 : Nat) : Int))) := by
  have folded : (List.range 8).foldr
      (fun (j : Nat) (acc : Nat) => acc * 256 + IntParse.cuN buf (i + j)) 0 =
      ((((((((0 * 256 + IntParse.cuN buf (i + ((7 : Nat) : Int))) * 256 +
        IntParse.cuN buf (i + ((6 : Nat) : Int))) * 256 +
        IntParse.cuN buf (i + ((5 : Nat) : Int))) * 256 +
        IntParse.cuN buf (i + ((4 : Nat) : Int))) * 256 +
        IntParse.cuN buf (i + ((3 : Nat) : Int))) * 256 +
        IntParse.cuN buf (i + ((2 : Nat) : Int))) * 256 +
        IntParse.cuN buf (i + ((1 : Nat) : Int))) * 256 +
        IntParse.cuN buf (i + ((0 : Nat) : Int))) := by
    rfl
  have h0 := pdCuNBound buf (i + ((0 : Nat) : Int))
  have h1 := pdCuNBound buf (i + ((1 : Nat) : Int))
  have h2 := pdCuNBound buf (i + ((2 : Nat) : Int))
  have h3 := pdCuNBound buf (i + ((3 : Nat) : Int))
  have h4 := pdCuNBound buf (i + ((4 : Nat) : Int))
  have h5 := pdCuNBound buf (i + ((5 : Nat) : Int))
  have h6 := pdCuNBound buf (i + ((6 : Nat) : Int))
  have h7 := pdCuNBound buf (i + ((7 : Nat) : Int))
  unfold IntParse.load8
  rw [folded, u64WrapNat]
  unfold pdWord
  simp only [Nat.reducePow]
  omega

/-- Ordinary left-to-right radix-10 fold of the eight bytes `i .. i+7` (1-based). -/
private def packedDecimalValue (buf : IntParse.Bytes) (i : Int) : Nat :=
  (List.range 8).foldl
    (fun (acc : Nat) (k : Nat) => acc * 10 + (IntParse.cuN buf (i + (k : Int)) - 48)) 0

private theorem pdFoldEq (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) :
    ((((((((0 * 10 + d0) * 10 + d1) * 10 + d2) * 10 + d3) * 10 + d4) * 10 + d5) * 10 +
      d6) * 10 + d7) =
      10000000 * d0 + 1000000 * d1 + 100000 * d2 + 10000 * d3 +
        1000 * d4 + 100 * d5 + 10 * d6 + d7 := by
  omega

private theorem packedDecimalValueUnfold (buf : IntParse.Bytes) (i : Int) :
    packedDecimalValue buf i =
      ((((((((0 * 10 + (IntParse.cuN buf (i + ((0 : Nat) : Int)) - 48)) * 10 +
        (IntParse.cuN buf (i + ((1 : Nat) : Int)) - 48)) * 10 +
        (IntParse.cuN buf (i + ((2 : Nat) : Int)) - 48)) * 10 +
        (IntParse.cuN buf (i + ((3 : Nat) : Int)) - 48)) * 10 +
        (IntParse.cuN buf (i + ((4 : Nat) : Int)) - 48)) * 10 +
        (IntParse.cuN buf (i + ((5 : Nat) : Int)) - 48)) * 10 +
        (IntParse.cuN buf (i + ((6 : Nat) : Int)) - 48)) * 10 +
        (IntParse.cuN buf (i + ((7 : Nat) : Int)) - 48)) := by
  rfl

/-- Eight ASCII digits are accepted by the packed classifier. -/
private theorem packedDecimalAcceptsDigits (buf : IntParse.Bytes) (i : Int)
    (digits : ∀ k : Nat, k < 8 →
      48 ≤ IntParse.cuN buf (i + (k : Int)) ∧ IntParse.cuN buf (i + (k : Int)) ≤ 57) :
    IntParse.isdigits8 (IntParse.load8 buf i) = true :=
  pdIsdigits8Accepts (IntParse.load8 buf i) _ _ _ _ _ _ _ _
    (digits 0 (by decide)) (digits 1 (by decide)) (digits 2 (by decide))
    (digits 3 (by decide)) (digits 4 (by decide)) (digits 5 (by decide))
    (digits 6 (by decide)) (digits 7 (by decide)) (pdLoad8Nat buf i)

/-- On eight ASCII digits `digits8 (load8 buf i)` is their radix-10 value. -/
private theorem packedDecimalDigitsValue (buf : IntParse.Bytes) (i : Int)
    (digits : ∀ k : Nat, k < 8 →
      48 ≤ IntParse.cuN buf (i + (k : Int)) ∧ IntParse.cuN buf (i + (k : Int)) ≤ 57) :
    (IntParse.digits8 (IntParse.load8 buf i)).val.toNat = packedDecimalValue buf i := by
  have g0 := digits 0 (by decide)
  have g1 := digits 1 (by decide)
  have g2 := digits 2 (by decide)
  have g3 := digits 3 (by decide)
  have g4 := digits 4 (by decide)
  have g5 := digits 5 (by decide)
  have g6 := digits 6 (by decide)
  have g7 := digits 7 (by decide)
  have word : (IntParse.load8 buf i).val.toNat =
      pdWord (IntParse.cuN buf (i + ((0 : Nat) : Int)) - 48 + 48)
        (IntParse.cuN buf (i + ((1 : Nat) : Int)) - 48 + 48)
        (IntParse.cuN buf (i + ((2 : Nat) : Int)) - 48 + 48)
        (IntParse.cuN buf (i + ((3 : Nat) : Int)) - 48 + 48)
        (IntParse.cuN buf (i + ((4 : Nat) : Int)) - 48 + 48)
        (IntParse.cuN buf (i + ((5 : Nat) : Int)) - 48 + 48)
        (IntParse.cuN buf (i + ((6 : Nat) : Int)) - 48 + 48)
        (IntParse.cuN buf (i + ((7 : Nat) : Int)) - 48 + 48) := by
    rw [Nat.sub_add_cancel g0.1, Nat.sub_add_cancel g1.1, Nat.sub_add_cancel g2.1,
      Nat.sub_add_cancel g3.1, Nat.sub_add_cancel g4.1, Nat.sub_add_cancel g5.1,
      Nat.sub_add_cancel g6.1, Nat.sub_add_cancel g7.1]
    exact pdLoad8Nat buf i
  have value := pdDigits8Value (IntParse.load8 buf i)
    (IntParse.cuN buf (i + ((0 : Nat) : Int)) - 48)
    (IntParse.cuN buf (i + ((1 : Nat) : Int)) - 48)
    (IntParse.cuN buf (i + ((2 : Nat) : Int)) - 48)
    (IntParse.cuN buf (i + ((3 : Nat) : Int)) - 48)
    (IntParse.cuN buf (i + ((4 : Nat) : Int)) - 48)
    (IntParse.cuN buf (i + ((5 : Nat) : Int)) - 48)
    (IntParse.cuN buf (i + ((6 : Nat) : Int)) - 48)
    (IntParse.cuN buf (i + ((7 : Nat) : Int)) - 48)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    word
  rw [packedDecimalValueUnfold, value]
  exact (pdFoldEq _ _ _ _ _ _ _ _).symm

private theorem packedDecimalDigitsVal (buf : IntParse.Bytes) (i : Int)
    (digits : ∀ k : Nat, k < 8 →
      48 ≤ IntParse.cuN buf (i + (k : Int)) ∧ IntParse.cuN buf (i + (k : Int)) ≤ 57) :
    (IntParse.digits8 (IntParse.load8 buf i)).val = (packedDecimalValue buf i : Int) := by
  have nat := packedDecimalDigitsValue buf i digits
  have nonneg : 0 ≤ (IntParse.digits8 (IntParse.load8 buf i)).val :=
    (IntParse.digits8 (IntParse.load8 buf i)).property.1
  omega

private theorem packedDecimalValueLt (buf : IntParse.Bytes) (i : Int)
    (digits : ∀ k : Nat, k < 8 →
      48 ≤ IntParse.cuN buf (i + (k : Int)) ∧ IntParse.cuN buf (i + (k : Int)) ≤ 57) :
    packedDecimalValue buf i < 100000000 := by
  have g0 := digits 0 (by decide)
  have g1 := digits 1 (by decide)
  have g2 := digits 2 (by decide)
  have g3 := digits 3 (by decide)
  have g4 := digits 4 (by decide)
  have g5 := digits 5 (by decide)
  have g6 := digits 6 (by decide)
  have g7 := digits 7 (by decide)
  rw [packedDecimalValueUnfold]
  omega

/-! ### `dec8Loop` on digit blocks -/

/-- One accepted block of `dec8Loop`. -/
private theorem dec8LoopDigitsStep {u : IntTy} (buf : IntParse.Bytes) (k : Int)
    (fuel : Nat) (n : JInt u) (i : Int) (inside : k - i ≥ 7)
    (digits : ∀ r : Nat, r < 8 →
      48 ≤ IntParse.cuN buf (i + (r : Int)) ∧ IntParse.cuN buf (i + (r : Int)) ≤ 57) :
    IntParse.dec8Loop buf k (fuel + 1) (n, i) =
      IntParse.dec8Loop buf k fuel
        (n * JInt.lit u 100000000 + JInt.wrap u (packedDecimalValue buf i : Int), i + 8) := by
  have accepted := packedDecimalAcceptsDigits buf i digits
  have value := packedDecimalDigitsVal buf i digits
  have remEq : JInt.rem u (IntParse.digits8 (IntParse.load8 buf i)) =
      JInt.wrap u (packedDecimalValue buf i : Int) := by
    change JInt.wrap u (IntParse.digits8 (IntParse.load8 buf i)).val = _
    rw [value]
  simp only [IntParse.dec8Loop, if_pos inside, accepted, Bool.not_true,
    Bool.false_eq_true, ite_false, remEq]

/-- The accumulator after `m` eight-digit blocks starting at `i`. -/
private def packedDecimalBlocks {u : IntTy} (buf : IntParse.Bytes) :
    Nat → JInt u → Int → JInt u
  | 0, n, _ => n
  | m + 1, n, i =>
    packedDecimalBlocks buf m
      (n * JInt.lit u 100000000 + JInt.wrap u (packedDecimalValue buf i : Int)) (i + 8)

/-- `dec8Loop` over a digit segment: it consumes exactly the `m` whole blocks that
fit before `k`, and accumulates them by radix-`10^8` folding. -/
private theorem dec8LoopDigitBlocks {u : IntTy} (buf : IntParse.Bytes) (k : Int) (m : Nat) :
    ∀ (fuel : Nat) (n : JInt u) (i stop : Int),
      m < fuel →
      (∀ r : Int, i ≤ r → r < i + 8 * (m : Int) →
        48 ≤ IntParse.cuN buf r ∧ IntParse.cuN buf r ≤ 57) →
      i + 8 * (m : Int) ≤ k + 1 →
      k + 1 < i + 8 * (m : Int) + 8 →
      stop = i + 8 * (m : Int) →
      IntParse.dec8Loop buf k fuel (n, i) =
        some (packedDecimalBlocks buf m n i, stop) := by
  induction m with
  | zero =>
    intro fuel n i stop enough digits lower upper hstop
    cases fuel with
    | zero => omega
    | succ fuel =>
      have outside : ¬ k - i ≥ 7 := by omega
      have same : stop = i := by omega
      subst same
      simp only [IntParse.dec8Loop, if_neg outside, packedDecimalBlocks]
  | succ m ih =>
    intro fuel n i stop enough digits lower upper hstop
    cases fuel with
    | zero => omega
    | succ fuel =>
      have inside : k - i ≥ 7 := by omega
      have block : ∀ r : Nat, r < 8 →
          48 ≤ IntParse.cuN buf (i + (r : Int)) ∧ IntParse.cuN buf (i + (r : Int)) ≤ 57 :=
        fun r hr => digits (i + (r : Int)) (by omega) (by omega)
      have step := dec8LoopDigitsStep buf k fuel n i inside block
      have rest := ih fuel
        (n * JInt.lit u 100000000 + JInt.wrap u (packedDecimalValue buf i : Int))
        (i + 8) stop (by omega)
        (fun r lo hi => digits r (by omega) (by omega))
        (by omega) (by omega) (by omega)
      exact step.trans rest

/-! ### Converse: an accepted word consists of eight ASCII digits

This section is independent of everything after `pdIsdigits8Accepts`; it can be
dropped without affecting the theorems above. -/

private theorem pdClassifierSplit (W S : Nat)
    (h : (W &&& 0xf0f0f0f0f0f0f0f0) ||| ((S &&& 0xf0f0f0f0f0f0f0f0) / 2 ^ 4) =
      0x3333333333333333) :
    W &&& 0xf0f0f0f0f0f0f0f0 = 0x3030303030303030 ∧
      (S &&& 0xf0f0f0f0f0f0f0f0) / 2 ^ 4 = 0x0303030303030303 := by
  have fdiv : (0xf0f0f0f0f0f0f0f0 : Nat) / 2 ^ 4 = 0x0f0f0f0f0f0f0f0f := by decide
  have c0 : (0x0f0f0f0f0f0f0f0f : Nat) &&& 0xf0f0f0f0f0f0f0f0 = 0 := by decide
  have c1 : (0x3333333333333333 : Nat) &&& 0xf0f0f0f0f0f0f0f0 = 0x3030303030303030 := by
    decide
  have c2 : (0xf0f0f0f0f0f0f0f0 : Nat) &&& 0x0f0f0f0f0f0f0f0f = 0 := by decide
  have c3 : (0x3333333333333333 : Nat) &&& 0x0f0f0f0f0f0f0f0f = 0x0303030303030303 := by
    decide
  have zform : (S &&& 0xf0f0f0f0f0f0f0f0) / 2 ^ 4 =
      S / 2 ^ 4 &&& 0xf0f0f0f0f0f0f0f0 / 2 ^ 4 := Nat.and_div_two_pow
  rw [fdiv] at zform
  have hF : ((W &&& 0xf0f0f0f0f0f0f0f0) ||| ((S &&& 0xf0f0f0f0f0f0f0f0) / 2 ^ 4)) &&&
      0xf0f0f0f0f0f0f0f0 = 0x3333333333333333 &&& 0xf0f0f0f0f0f0f0f0 :=
    congrArg (fun n : Nat => n &&& 0xf0f0f0f0f0f0f0f0) h
  rw [Nat.and_or_distrib_right, Nat.and_assoc, Nat.and_self, zform, Nat.and_assoc, c0,
    Nat.and_zero, Nat.or_zero, c1] at hF
  have hL : ((W &&& 0xf0f0f0f0f0f0f0f0) ||| ((S &&& 0xf0f0f0f0f0f0f0f0) / 2 ^ 4)) &&&
      0x0f0f0f0f0f0f0f0f = 0x3333333333333333 &&& 0x0f0f0f0f0f0f0f0f :=
    congrArg (fun n : Nat => n &&& 0x0f0f0f0f0f0f0f0f) h
  rw [Nat.and_or_distrib_right, Nat.and_assoc, c2, Nat.and_zero, Nat.zero_or, zform,
    Nat.and_assoc, Nat.and_self, c3] at hL
  exact ⟨hF, zform.trans hL⟩

set_option maxHeartbeats 2000000 in
private theorem pdIsdigits8Sound (w : JInt .u64) (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (l0 : b0 < 256) (l1 : b1 < 256) (l2 : b2 < 256) (l3 : b3 < 256)
    (l4 : b4 < 256) (l5 : b5 < 256) (l6 : b6 < 256) (l7 : b7 < 256)
    (hw : w.val.toNat = pdWord b0 b1 b2 b3 b4 b5 b6 b7)
    (accepted : IntParse.isdigits8 w = true) :
    (48 ≤ b0 ∧ b0 ≤ 57) ∧ (48 ≤ b1 ∧ b1 ≤ 57) ∧ (48 ≤ b2 ∧ b2 ≤ 57) ∧
      (48 ≤ b3 ∧ b3 ≤ 57) ∧ (48 ≤ b4 ∧ b4 ≤ 57) ∧ (48 ≤ b5 ∧ b5 ≤ 57) ∧
      (48 ≤ b6 ∧ b6 ≤ 57) ∧ (48 ≤ b7 ∧ b7 ≤ 57) := by
  have maskNat : (JInt.lit .u64 0xf0f0f0f0f0f0f0f0).val.toNat = 0xf0f0f0f0f0f0f0f0 := by
    decide
  have sixNat : (JInt.lit .u64 0x0606060606060606).val.toNat = 0x0606060606060606 := by
    decide
  have c33 : (0x3333333333333333 : Int).toNat = 0x3333333333333333 := by decide
  have word : (bor (band w (JInt.lit .u64 0xf0f0f0f0f0f0f0f0))
      (shr (band (w + JInt.lit .u64 0x0606060606060606)
        (JInt.lit .u64 0xf0f0f0f0f0f0f0f0)) 4)).val = 0x3333333333333333 := by
    simpa only [IntParse.isdigits8, beq_iff_eq] using accepted
  have h := congrArg Int.toNat word
  rw [pdOrNat, pdBandNat, pdShrNat, pdBandNat, pdAddNat, maskNat, sixNat, c33, hw] at h
  obtain ⟨hi, lo⟩ := pdClassifierSplit _ _ h
  have mask : (0xf0f0f0f0f0f0f0f0 : Nat) = pdWord 240 240 240 240 240 240 240 240 := by
    decide
  have out : (0x3030303030303030 : Nat) = pdWord 48 48 48 48 48 48 48 48 := by decide
  rw [mask, out,
    pdAndWord b0 b1 b2 b3 b4 b5 b6 b7 240 240 240 240 240 240 240 240
      l0 l1 l2 l3 l4 l5 l6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)] at hi
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩ := pdWordInj
    (b0 &&& 240) (b1 &&& 240) (b2 &&& 240) (b3 &&& 240)
    (b4 &&& 240) (b5 &&& 240) (b6 &&& 240) (b7 &&& 240)
    48 48 48 48 48 48 48 48
    (pdHighLt b0) (pdHighLt b1) (pdHighLt b2) (pdHighLt b3)
    (pdHighLt b4) (pdHighLt b5) (pdHighLt b6) (pdHighLt b7)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hi
  have r0 := pdHighNibbleInv b0 q0 l0
  have r1 := pdHighNibbleInv b1 q1 l1
  have r2 := pdHighNibbleInv b2 q2 l2
  have r3 := pdHighNibbleInv b3 q3 l3
  have r4 := pdHighNibbleInv b4 q4 l4
  have r5 := pdHighNibbleInv b5 q5 l5
  have r6 := pdHighNibbleInv b6 q6 l6
  have r7 := pdHighNibbleInv b7 q7 l7
  have sum : (pdWord b0 b1 b2 b3 b4 b5 b6 b7 + 0x0606060606060606) % 2 ^ 64 =
      pdWord (b0 + 6) (b1 + 6) (b2 + 6) (b3 + 6) (b4 + 6) (b5 + 6) (b6 + 6) (b7 + 6) := by
    unfold pdWord
    simp only [Nat.reducePow]
    omega
  rw [sum, mask,
    pdAndWord (b0 + 6) (b1 + 6) (b2 + 6) (b3 + 6) (b4 + 6) (b5 + 6) (b6 + 6) (b7 + 6)
      240 240 240 240 240 240 240 240
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)] at lo
  have m0 := pdHighMod (b0 + 6)
  have m1 := pdHighMod (b1 + 6)
  have m2 := pdHighMod (b2 + 6)
  have m3 := pdHighMod (b3 + 6)
  have m4 := pdHighMod (b4 + 6)
  have m5 := pdHighMod (b5 + 6)
  have m6 := pdHighMod (b6 + 6)
  have m7 := pdHighMod (b7 + 6)
  have n0 := pdHighLe (b0 + 6)
  have n1 := pdHighLe (b1 + 6)
  have n2 := pdHighLe (b2 + 6)
  have n3 := pdHighLe (b3 + 6)
  have n4 := pdHighLe (b4 + 6)
  have n5 := pdHighLe (b5 + 6)
  have n6 := pdHighLe (b6 + 6)
  have n7 := pdHighLe (b7 + 6)
  unfold pdWord at lo
  simp only [Nat.reducePow] at lo
  have t0 : (b0 + 6) &&& 240 = 48 := by omega
  have t1 : (b1 + 6) &&& 240 = 48 := by omega
  have t2 : (b2 + 6) &&& 240 = 48 := by omega
  have t3 : (b3 + 6) &&& 240 = 48 := by omega
  have t4 : (b4 + 6) &&& 240 = 48 := by omega
  have t5 : (b5 + 6) &&& 240 = 48 := by omega
  have t6 : (b6 + 6) &&& 240 = 48 := by omega
  have t7 : (b7 + 6) &&& 240 = 48 := by omega
  have u0 := pdHighNibbleInv (b0 + 6) t0 (by omega)
  have u1 := pdHighNibbleInv (b1 + 6) t1 (by omega)
  have u2 := pdHighNibbleInv (b2 + 6) t2 (by omega)
  have u3 := pdHighNibbleInv (b3 + 6) t3 (by omega)
  have u4 := pdHighNibbleInv (b4 + 6) t4 (by omega)
  have u5 := pdHighNibbleInv (b5 + 6) t5 (by omega)
  have u6 := pdHighNibbleInv (b6 + 6) t6 (by omega)
  have u7 := pdHighNibbleInv (b7 + 6) t7 (by omega)
  exact ⟨⟨r0.1, by omega⟩, ⟨r1.1, by omega⟩, ⟨r2.1, by omega⟩, ⟨r3.1, by omega⟩,
    ⟨r4.1, by omega⟩, ⟨r5.1, by omega⟩, ⟨r6.1, by omega⟩, ⟨r7.1, by omega⟩⟩

/-- A word accepted by the packed classifier consists of eight ASCII digits. -/
theorem packedDecimalAcceptedDigits (buf : IntParse.Bytes) (i : Int)
    (accepted : IntParse.isdigits8 (IntParse.load8 buf i) = true) :
    ∀ k : Nat, k < 8 →
      48 ≤ IntParse.cuN buf (i + (k : Int)) ∧ IntParse.cuN buf (i + (k : Int)) ≤ 57 := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩ := pdIsdigits8Sound (IntParse.load8 buf i)
    (IntParse.cuN buf (i + ((0 : Nat) : Int))) (IntParse.cuN buf (i + ((1 : Nat) : Int)))
    (IntParse.cuN buf (i + ((2 : Nat) : Int))) (IntParse.cuN buf (i + ((3 : Nat) : Int)))
    (IntParse.cuN buf (i + ((4 : Nat) : Int))) (IntParse.cuN buf (i + ((5 : Nat) : Int)))
    (IntParse.cuN buf (i + ((6 : Nat) : Int))) (IntParse.cuN buf (i + ((7 : Nat) : Int)))
    (pdCuNBound buf _) (pdCuNBound buf _) (pdCuNBound buf _) (pdCuNBound buf _)
    (pdCuNBound buf _) (pdCuNBound buf _) (pdCuNBound buf _) (pdCuNBound buf _)
    (pdLoad8Nat buf i) accepted
  intro k hk
  rcases eightPositions k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact f0
  · exact f1
  · exact f2
  · exact f3
  · exact f4
  · exact f5
  · exact f6
  · exact f7

/-- The packed classifier is exactly "eight ASCII digits". -/
private theorem packedDecimalClassifier (buf : IntParse.Bytes) (i : Int) :
    IntParse.isdigits8 (IntParse.load8 buf i) = true ↔
      ∀ k : Nat, k < 8 →
        48 ≤ IntParse.cuN buf (i + (k : Int)) ∧ IntParse.cuN buf (i + (k : Int)) ≤ 57 :=
  ⟨packedDecimalAcceptedDigits buf i, packedDecimalAcceptsDigits buf i⟩

end JuliaLean.Proofs.Search.parse

namespace JuliaLean.Proofs.Search.parse

open JuliaLean JuliaLean.ParsePrint

/-! ### Packed hexadecimal words, `base/parsers/ints.jl:40-59`

`ishexdigits8` accepts a word exactly when each of its eight bytes is an ASCII
hexadecimal digit of either case, and `hexdigits8` then returns the radix-16
value of those digits, lowest byte most significant. The word is handled as
eight byte lanes, `Base64Uuid.lk 8`, with the lane lemmas of `HexProofs`. -/

/-- `0-9`, `A-F` or `a-f`. -/
private def hexByteValid (c : Nat) : Prop :=
  (48 ≤ c ∧ c ≤ 57) ∨ (65 ≤ c ∧ c ≤ 70) ∨ (97 ≤ c ∧ c ≤ 102)

/-- The value of a hexadecimal digit byte. -/
private def hexByteValue (c : Nat) : Nat :=
  if c ≤ 57 then c - 48 else if c ≤ 70 then c - 55 else c - 87

private theorem hexByteValue_lt (c : Nat) (h : hexByteValid c) : hexByteValue c < 16 := by
  unfold hexByteValid at h
  unfold hexByteValue
  repeat' split
  all_goals omega

/-! #### One lane -/

/-- The uppercase hexadecimal digit of `d < 16`. -/
private def hexUpper (d : Nat) : Nat := if d < 10 then 48 + d else 55 + d

/-- What `ishexdigits8` and the first step of `hexdigits8` need from a lane `c`
holding a digit of value `d`. -/
private def HexLaneFacts (c d : Nat) : Prop :=
  c < 2 ^ 8 ∧ c &&& 128 = 0 ∧ c &&& 64 = 64 * Base64Uuid.hexL d ∧
  Base64Uuid.hexL d * 9 < 2 ^ 8 ∧
  c &&& 15 < 2 ^ 8 ∧ (c &&& 15) + Base64Uuid.hexL d * 9 = d ∧
  c + 80 < 2 ^ 8 ∧ c + 70 < 2 ^ 8 ∧ (c ||| 32) + 31 < 2 ^ 8 ∧ (c ||| 32) + 25 < 2 ^ 8 ∧
  c ||| 32 < 2 ^ 8 ∧
  Base64Uuid.binLane 80 70 c ||| Base64Uuid.binLane 31 25 (c ||| 32) = 128

open JuliaLean.Base64Uuid in
private theorem hexUpperFacts : ∀ d, d < 16 →
    hexUpper d < 2 ^ 8 ∧ hexUpper d &&& 128 = 0 ∧ hexUpper d &&& 64 = 64 * hexL d ∧
    hexL d * 9 < 2 ^ 8 ∧
    hexUpper d &&& 15 < 2 ^ 8 ∧ (hexUpper d &&& 15) + hexL d * 9 = d ∧
    hexUpper d + 80 < 2 ^ 8 ∧ hexUpper d + 70 < 2 ^ 8 ∧ (hexUpper d ||| 32) + 31 < 2 ^ 8 ∧
    (hexUpper d ||| 32) + 25 < 2 ^ 8 ∧
    hexUpper d ||| 32 < 2 ^ 8 ∧
    binLane 80 70 (hexUpper d) ||| binLane 31 25 (hexUpper d ||| 32) = 128 := by
  decide

open JuliaLean.Base64Uuid in
private theorem hexLaneFacts (c : Nat) (h : hexByteValid c) :
    HexLaneFacts c (hexByteValue c) := by
  unfold hexByteValid at h
  rcases h with h | h | h
  · have ev : hexByteValue c = c - 48 := by
      unfold hexByteValue
      exact if_pos h.2
    have ec : hexc (c - 48) = c := by
      unfold hexc
      rw [if_pos (show c - 48 < 10 by omega)]
      omega
    have facts := hex_facts (c - 48) (by omega)
    rw [ec] at facts
    rw [ev]
    exact facts
  · have ev : hexByteValue c = c - 55 := by
      unfold hexByteValue
      rw [if_neg (show ¬ c ≤ 57 by omega), if_pos h.2]
    have ec : hexUpper (c - 55) = c := by
      unfold hexUpper
      rw [if_neg (show ¬ c - 55 < 10 by omega)]
      omega
    have facts := hexUpperFacts (c - 55) (by omega)
    rw [ec] at facts
    rw [ev]
    exact facts
  · have ev : hexByteValue c = c - 87 := by
      unfold hexByteValue
      rw [if_neg (show ¬ c ≤ 57 by omega), if_neg (show ¬ c ≤ 70 by omega)]
    have ec : hexc (c - 87) = c := by
      unfold hexc
      rw [if_neg (show ¬ c - 87 < 10 by omega)]
      omega
    have facts := hex_facts (c - 87) (by omega)
    rw [ec] at facts
    rw [ev]
    exact facts

private theorem byteHighClear (c : Nat) (hc : c < 256) (h : c &&& 128 = 0) : c < 128 := by
  have t : (c &&& 128).testBit 7 = false := by
    rw [h]
    exact Nat.zero_testBit 7
  rw [Nat.testBit_and, show (128 : Nat).testBit 7 = true by decide, Bool.and_true,
    Nat.testBit_eq_decide_div_mod_eq] at t
  have odd := of_decide_eq_false t
  simp only [Nat.reducePow] at odd
  omega

set_option maxRecDepth 8000 in
open JuliaLean.Base64Uuid in
private theorem hexValidOfLane : ∀ c, c < 128 →
    binLane 80 70 c ||| binLane 31 25 (c ||| 32) = 128 →
    (48 ≤ c ∧ c ≤ 57) ∨ (65 ≤ c ∧ c ≤ 70) ∨ (97 ≤ c ∧ c ≤ 102) := by
  decide

/-! #### Eight lanes -/

open JuliaLean.Base64Uuid in
private theorem ishexdigits8_lanes (D : List Nat) (h8 : D.length = 8) (F V : Nat → Nat)
    (hf : ∀ x ∈ D, HexLaneFacts (F x) (V x)) (w : JInt .u64)
    (hw : vn w = lk 8 (D.map F)) : IntParse.ishexdigits8 w = true := by
  have h80 : vn (JInt.lit .u64 0x8080808080808080) = lk 8 (D.map fun _ => 128) :=
    lit_rep D h8 128 _ (by decide)
  have h20 : vn (JInt.lit .u64 0x2020202020202020) = lk 8 (D.map fun _ => 32) :=
    lit_rep D h8 32 _ (by decide)
  have hhex : ∀ x ∈ D, F x < 2 ^ 8 := fun x hx => (hf x hx).1
  have hand : vn (band w (JInt.lit .u64 0x8080808080808080)) = 0 := by
    rw [vn_band uns_u64, hw, h80, lk_map_land 8 F (fun _ => 128) D hhex (fun _ _ => by decide),
      lk_map_congr 8 (fun x => F x &&& 128) (fun _ => 0) D (fun x hx => (hf x hx).2.1)]
    exact rep_eq D h8 0 0 (by decide)
  have hw2 : vn (bor w (JInt.lit .u64 0x2020202020202020)) =
      lk 8 (D.map fun x => F x ||| 32) := by
    rw [vn_bor uns_u64, hw, h20, lk_map_lor 8 F (fun _ => 32) D hhex (fun _ _ => by decide)]
  have b1 := bytesin_lk D h8 F w hw (IntParse.byte 48) (IntParse.byte 57) 80 70
    (by decide) (by decide)
    (fun x hx => (hf x hx).2.2.2.2.2.2.1) (fun x hx => (hf x hx).2.2.2.2.2.2.2.1)
  have b2 := bytesin_lk D h8 (fun x => F x ||| 32) _ hw2 (IntParse.byte 97) (IntParse.byte 102)
    31 25 (by decide) (by decide)
    (fun x hx => (hf x hx).2.2.2.2.2.2.2.2.1) (fun x hx => (hf x hx).2.2.2.2.2.2.2.2.2.1)
  have hor : vn (bor (IntParse.bytesin w (IntParse.byte 48) (IntParse.byte 57))
      (IntParse.bytesin (bor w (JInt.lit .u64 0x2020202020202020))
        (IntParse.byte 97) (IntParse.byte 102))) = 0x8080808080808080 := by
    rw [vn_bor uns_u64, b1, b2,
      lk_map_lor 8 (fun x => binLane 80 70 (F x)) (fun x => binLane 31 25 (F x ||| 32))
        D (fun _ _ => bin_lt _ _ _) (fun _ _ => bin_lt _ _ _),
      lk_map_congr 8 (fun x => binLane 80 70 (F x) ||| binLane 31 25 (F x ||| 32))
        (fun _ => 128) D (fun x hx => (hf x hx).2.2.2.2.2.2.2.2.2.2.2)]
    exact rep_eq D h8 128 _ (by decide)
  simp only [IntParse.ishexdigits8, val_eq_vn uns_u64, hand, hor]
  all_goals decide

open JuliaLean.Base64Uuid in
private theorem hexdigits8_step1_lanes (D : List Nat) (h8 : D.length = 8) (F V : Nat → Nat)
    (hf : ∀ x ∈ D, HexLaneFacts (F x) (V x)) (hV : ∀ x ∈ D, V x < 16) (w : JInt .u64)
    (hw : vn w = lk 8 (D.map F)) :
    vn (band w (JInt.lit .u64 0x0f0f0f0f0f0f0f0f) +
      band (shr w 6) (JInt.lit .u64 0x0101010101010101) * JInt.lit .u64 9) =
      lk 8 (D.map V) := by
  have hhex : ∀ x ∈ D, F x < 2 ^ 8 := fun x hx => (hf x hx).1
  have h0f : vn (JInt.lit .u64 0x0f0f0f0f0f0f0f0f) = lk 8 (D.map fun _ => 15) :=
    lit_rep D h8 15 _ (by decide)
  have h01 : vn (JInt.lit .u64 0x0101010101010101) = lk 8 (D.map fun _ => 1) :=
    lit_rep D h8 1 _ (by decide)
  have h40 : lk 8 (D.map fun _ => 1) * 2 ^ 6 = lk 8 (D.map fun _ => 64) := by
    rw [lk_map_const, lk_map_const, h8]; decide
  have hL : vn (band (shr w 6) (JInt.lit .u64 0x0101010101010101)) =
      lk 8 (D.map fun x => hexL (V x)) := by
    rw [vn_band uns_u64, vn_shr uns_u64, h01, shr_and, h40, hw,
      lk_map_land 8 F (fun _ => 64) D hhex (fun _ _ => by decide),
      lk_map_congr 8 (fun x => F x &&& 64) (fun x => 64 * hexL (V x)) D
        (fun x hx => (hf x hx).2.2.1),
      ← lk_map_mul 8 64 (fun x => hexL (V x)) D]
    exact Nat.mul_div_cancel_left _ (by decide)
  have h9 : vn (JInt.lit .u64 9) = 9 := by decide
  have hlt : lk 8 (D.map V) < 2 ^ IntTy.u64.bits :=
    lt64 D h8 V (fun x hx => by have := hV x hx; omega)
  rw [vn_add uns_u64, vn_mul uns_u64, hL, h9, vn_band uns_u64, hw, h0f,
    lk_map_land 8 F (fun _ => 15) D hhex (fun _ _ => by decide),
    Nat.mul_comm (lk 8 (D.map fun x => hexL (V x))) 9,
    lk_map_mul 8 9 (fun x => hexL (V x)) D,
    Nat.mod_eq_of_lt (lt64 D h8 (fun x => 9 * hexL (V x))
      (fun x hx => by rw [Nat.mul_comm]; exact (hf x hx).2.2.2.1)),
    lk_map_add,
    lk_map_congr 8 (fun x => (F x &&& 15) + 9 * hexL (V x)) V D
      (fun x hx => by rw [Nat.mul_comm 9]; exact (hf x hx).2.2.2.2.2.1),
    Nat.mod_eq_of_lt hlt]

/-- Eight hexadecimal digit bytes, the first in the lowest lane, pass
`ishexdigits8` and convert to their value, first digit most significant. -/
private theorem hexWordLanes (w : JInt .u64) (c0 c1 c2 c3 c4 c5 c6 c7 : Nat)
    (h0 : hexByteValid c0) (h1 : hexByteValid c1) (h2 : hexByteValid c2)
    (h3 : hexByteValid c3) (h4 : hexByteValid c4) (h5 : hexByteValid c5)
    (h6 : hexByteValid c6) (h7 : hexByteValid c7)
    (hw : Base64Uuid.vn w = Base64Uuid.lk 8 [c0, c1, c2, c3, c4, c5, c6, c7]) :
    IntParse.ishexdigits8 w = true ∧
      (IntParse.hexdigits8 w).val.toNat =
        ((((((hexByteValue c0 * 16 + hexByteValue c1) * 16 + hexByteValue c2) * 16 +
          hexByteValue c3) * 16 + hexByteValue c4) * 16 + hexByteValue c5) * 16 +
          hexByteValue c6) * 16 + hexByteValue c7 := by
  have hval : ∀ x ∈ [c0, c1, c2, c3, c4, c5, c6, c7], hexByteValid x := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hD : ∀ x ∈ [c0, c1, c2, c3, c4, c5, c6, c7], HexLaneFacts x (hexByteValue x) :=
    fun x hx => hexLaneFacts x (hval x hx)
  have hV : ∀ x ∈ [c0, c1, c2, c3, c4, c5, c6, c7], hexByteValue x < 16 :=
    fun x hx => hexByteValue_lt x (hval x hx)
  have v0 := hexByteValue_lt _ h0
  have v1 := hexByteValue_lt _ h1
  have v2 := hexByteValue_lt _ h2
  have v3 := hexByteValue_lt _ h3
  have v4 := hexByteValue_lt _ h4
  have v5 := hexByteValue_lt _ h5
  have v6 := hexByteValue_lt _ h6
  have v7 := hexByteValue_lt _ h7
  refine ⟨ishexdigits8_lanes [c0, c1, c2, c3, c4, c5, c6, c7] rfl (fun x => x) hexByteValue
    hD w hw, ?_⟩
  have s1 := hexdigits8_step1_lanes [c0, c1, c2, c3, c4, c5, c6, c7] rfl (fun x => x)
    hexByteValue hD hV w hw
  have s2 := Base64Uuid.hexdigits8_step2 _ (hexByteValue c0) (hexByteValue c1)
    (hexByteValue c2) (hexByteValue c3) (hexByteValue c4) (hexByteValue c5)
    (hexByteValue c6) (hexByteValue c7) v0 v1 v2 v3 v4 v5 v6 v7 s1
  have s3 := Base64Uuid.hexdigits8_step3 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) s2
  have s4 := Base64Uuid.hexdigits8_step4 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) s3
  change Base64Uuid.vn (IntParse.hexdigits8 w) = _
  rw [show Base64Uuid.vn (IntParse.hexdigits8 w) =
    Base64Uuid.lk 8 [_, _, _, _, 0, 0, 0, 0] from s4]
  simp only [Base64Uuid.lk]
  omega

open JuliaLean.Base64Uuid in
/-- A word that passes `ishexdigits8` has a hexadecimal digit in every lane. -/
private theorem hexLanesOfAccept (w : JInt .u64) (c0 c1 c2 c3 c4 c5 c6 c7 : Nat)
    (b0 : c0 < 256) (b1 : c1 < 256) (b2 : c2 < 256) (b3 : c3 < 256)
    (b4 : c4 < 256) (b5 : c5 < 256) (b6 : c6 < 256) (b7 : c7 < 256)
    (hw : vn w = lk 8 ([c0, c1, c2, c3, c4, c5, c6, c7].map fun x => x))
    (acc : IntParse.ishexdigits8 w = true) :
    ∀ x ∈ [c0, c1, c2, c3, c4, c5, c6, c7], hexByteValid x := by
  have hlt : ∀ x ∈ [c0, c1, c2, c3, c4, c5, c6, c7], x < 256 := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have h80 : vn (JInt.lit .u64 0x8080808080808080) =
      lk 8 ([c0, c1, c2, c3, c4, c5, c6, c7].map fun _ => 128) :=
    lit_rep _ rfl 128 _ (by decide)
  have h20 : vn (JInt.lit .u64 0x2020202020202020) =
      lk 8 ([c0, c1, c2, c3, c4, c5, c6, c7].map fun _ => 32) :=
    lit_rep _ rfl 32 _ (by decide)
  simp only [IntParse.ishexdigits8, Bool.and_eq_true, beq_iff_eq] at acc
  obtain ⟨acc1, acc2⟩ := acc
  have hand : lk 8 ([c0, c1, c2, c3, c4, c5, c6, c7].map fun x => x &&& 128) = 0 := by
    have e := vn_band uns_u64 w (JInt.lit .u64 0x8080808080808080)
    rw [hw, h80, lk_map_land 8 (fun x => x) (fun _ => 128) _ hlt (fun _ _ => by decide)] at e
    exact e.symm.trans (congrArg Int.toNat acc1)
  have hz : ∀ x ∈ [c0, c1, c2, c3, c4, c5, c6, c7], x &&& 128 = 0 := by
    simp only [List.map_cons, List.map_nil, lk, Nat.reducePow] at hand
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hsmall : ∀ x ∈ [c0, c1, c2, c3, c4, c5, c6, c7], x < 128 :=
    fun x hx => byteHighClear x (hlt x hx) (hz x hx)
  have hor32 : ∀ x ∈ [c0, c1, c2, c3, c4, c5, c6, c7], x ||| 32 < 128 :=
    fun x hx => Nat.or_lt_two_pow (n := 7) (hsmall x hx) (by decide)
  have hw2 : vn (bor w (JInt.lit .u64 0x2020202020202020)) =
      lk 8 ([c0, c1, c2, c3, c4, c5, c6, c7].map fun x => x ||| 32) := by
    rw [vn_bor uns_u64, hw, h20, lk_map_lor 8 (fun x => x) (fun _ => 32) _ hlt
      (fun _ _ => by decide)]
  have k1 := bytesin_lk [c0, c1, c2, c3, c4, c5, c6, c7] rfl (fun x => x) w hw
    (IntParse.byte 48) (IntParse.byte 57) 80 70 (by decide) (by decide)
    (fun x hx => by have := hsmall x hx; omega) (fun x hx => by have := hsmall x hx; omega)
  have k2 := bytesin_lk [c0, c1, c2, c3, c4, c5, c6, c7] rfl (fun x => x ||| 32) _ hw2
    (IntParse.byte 97) (IntParse.byte 102) 31 25 (by decide) (by decide)
    (fun x hx => by have := hor32 x hx; omega) (fun x hx => by have := hor32 x hx; omega)
  have hor : lk 8 ([c0, c1, c2, c3, c4, c5, c6, c7].map
      fun x => binLane 80 70 x ||| binLane 31 25 (x ||| 32)) = 0x8080808080808080 := by
    have e := vn_bor uns_u64 (IntParse.bytesin w (IntParse.byte 48) (IntParse.byte 57))
      (IntParse.bytesin (bor w (JInt.lit .u64 0x2020202020202020))
        (IntParse.byte 97) (IntParse.byte 102))
    rw [k1, k2, lk_map_lor 8 (fun x => binLane 80 70 x) (fun x => binLane 31 25 (x ||| 32))
      _ (fun _ _ => bin_lt _ _ _) (fun _ _ => bin_lt _ _ _)] at e
    exact e.symm.trans (congrArg Int.toNat acc2)
  have hg : ∀ x ∈ [c0, c1, c2, c3, c4, c5, c6, c7],
      binLane 80 70 x ||| binLane 31 25 (x ||| 32) = 128 := by
    have q : ∀ x, binLane 80 70 x ||| binLane 31 25 (x ||| 32) < 256 :=
      fun x => Nat.or_lt_two_pow (n := 8) (bin_lt _ _ _) (bin_lt _ _ _)
    have q0 := q c0
    have q1 := q c1
    have q2 := q c2
    have q3 := q c3
    have q4 := q c4
    have q5 := q c5
    have q6 := q c6
    have q7 := q c7
    simp only [List.map_cons, List.map_nil, lk, Nat.reducePow] at hor
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  exact fun x hx => hexValidOfLane x (hsmall x hx) (hg x hx)

/-! #### `load8` -/

private theorem cuNBound (buf : IntParse.Bytes) (j : Int) : IntParse.cuN buf j < 256 := by
  have h := (IntParse.cu buf j).property
  change 0 ≤ (IntParse.cu buf j).val ∧ (IntParse.cu buf j).val ≤ 255 at h
  change (IntParse.cu buf j).val.toNat < 256
  omega

private theorem load8Lanes (buf : IntParse.Bytes) (i : Int) :
    Base64Uuid.vn (IntParse.load8 buf i) =
      Base64Uuid.lk 8 [IntParse.cuN buf (i + (0 : Nat)), IntParse.cuN buf (i + (1 : Nat)),
        IntParse.cuN buf (i + (2 : Nat)), IntParse.cuN buf (i + (3 : Nat)),
        IntParse.cuN buf (i + (4 : Nat)), IntParse.cuN buf (i + (5 : Nat)),
        IntParse.cuN buf (i + (6 : Nat)), IntParse.cuN buf (i + (7 : Nat))] := by
  let word : Nat := ((((((((0 * 256 + IntParse.cuN buf (i + (7 : Nat))) * 256 +
    IntParse.cuN buf (i + (6 : Nat))) * 256 + IntParse.cuN buf (i + (5 : Nat))) * 256 +
    IntParse.cuN buf (i + (4 : Nat))) * 256 + IntParse.cuN buf (i + (3 : Nat))) * 256 +
    IntParse.cuN buf (i + (2 : Nat))) * 256 + IntParse.cuN buf (i + (1 : Nat))) * 256 +
    IntParse.cuN buf (i + (0 : Nat)))
  have folded : (List.range 8).foldr
      (fun (j : Nat) (acc : Nat) => acc * 256 + IntParse.cuN buf (i + j)) 0 = word := by
    rfl
  have h0 := cuNBound buf (i + (0 : Nat))
  have h1 := cuNBound buf (i + (1 : Nat))
  have h2 := cuNBound buf (i + (2 : Nat))
  have h3 := cuNBound buf (i + (3 : Nat))
  have h4 := cuNBound buf (i + (4 : Nat))
  have h5 := cuNBound buf (i + (5 : Nat))
  have h6 := cuNBound buf (i + (6 : Nat))
  have h7 := cuNBound buf (i + (7 : Nat))
  have wordBound : word < 2 ^ 64 := by
    dsimp only [word]
    simp only [Nat.reducePow]
    omega
  change (IntParse.load8 buf i).val.toNat = _
  unfold IntParse.load8
  rw [folded, u64WrapNat, Nat.mod_eq_of_lt wordBound]
  dsimp only [word]
  simp only [Base64Uuid.lk, Nat.reducePow]
  omega

private theorem packedHexLanes (buf : IntParse.Bytes) (i : Int) :
    IntParse.ishexdigits8 (IntParse.load8 buf i) = true ↔
      ∀ k : Nat, k < 8 → hexByteValid (IntParse.cuN buf (i + k)) := by
  have hw := load8Lanes buf i
  constructor
  · intro acc k hk
    have all := hexLanesOfAccept (IntParse.load8 buf i) _ _ _ _ _ _ _ _
      (cuNBound buf _) (cuNBound buf _) (cuNBound buf _) (cuNBound buf _)
      (cuNBound buf _) (cuNBound buf _) (cuNBound buf _) (cuNBound buf _) hw acc
    rcases eightPositions k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact all _ (by simp)
  · intro h
    exact (hexWordLanes (IntParse.load8 buf i) _ _ _ _ _ _ _ _
      (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide))
      (h 4 (by decide)) (h 5 (by decide)) (h 6 (by decide)) (h 7 (by decide)) hw).1

private theorem packedHexLaneValue (buf : IntParse.Bytes) (i : Int)
    (ok : ∀ k : Nat, k < 8 → hexByteValid (IntParse.cuN buf (i + k))) :
    (IntParse.hexdigits8 (IntParse.load8 buf i)).val.toNat =
      ((((((hexByteValue (IntParse.cuN buf (i + (0 : Nat))) * 16 +
        hexByteValue (IntParse.cuN buf (i + (1 : Nat)))) * 16 +
        hexByteValue (IntParse.cuN buf (i + (2 : Nat)))) * 16 +
        hexByteValue (IntParse.cuN buf (i + (3 : Nat)))) * 16 +
        hexByteValue (IntParse.cuN buf (i + (4 : Nat)))) * 16 +
        hexByteValue (IntParse.cuN buf (i + (5 : Nat)))) * 16 +
        hexByteValue (IntParse.cuN buf (i + (6 : Nat)))) * 16 +
        hexByteValue (IntParse.cuN buf (i + (7 : Nat))) :=
  (hexWordLanes (IntParse.load8 buf i) _ _ _ _ _ _ _ _
    (ok 0 (by decide)) (ok 1 (by decide)) (ok 2 (by decide)) (ok 3 (by decide))
    (ok 4 (by decide)) (ok 5 (by decide)) (ok 6 (by decide)) (ok 7 (by decide))
    (load8Lanes buf i)).2

/-! #### Bytes as `digitvalue` -/

theorem u8WrapVal (x : Int) : (JInt.wrap .u8 x).val = x % 256 := by
  change x % (2 : Int) ^ 8 = x % 256
  simp only [Int.reducePow]

private theorem digitvalueHexVal (c : IntParse.Byte) :
    (IntParse.digitvalue c 16).val =
      if 48 ≤ c.val ∧ c.val ≤ 57 then c.val - 48
      else if 65 ≤ c.val ∧ c.val ≤ 90 then c.val - 55
      else if 97 ≤ c.val ∧ c.val ≤ 122 then c.val - 87
      else 255 := by
  have hc := c.property
  change 0 ≤ c.val ∧ c.val ≤ 255 at hc
  unfold IntParse.digitvalue
  by_cases h1 : 48 ≤ c.val ∧ c.val ≤ 57
  · simp only [if_pos h1]
    show (JInt.wrap .u8 (c.val - 48)).val = c.val - 48
    rw [u8WrapVal]
    omega
  · simp only [if_neg h1]
    by_cases h2 : 65 ≤ c.val ∧ c.val ≤ 90
    · simp only [if_pos h2]
      show (JInt.wrap .u8 ((JInt.wrap .u8 (c.val - 65)).val + 10)).val = c.val - 55
      rw [u8WrapVal, u8WrapVal]
      omega
    · simp only [if_neg h2]
      by_cases h3 : 97 ≤ c.val ∧ c.val ≤ 122
      · simp only [if_pos h3, if_pos (show (16 : Int) ≤ 36 by decide)]
        show (JInt.wrap .u8 ((JInt.wrap .u8 (c.val - 97)).val + 10)).val = c.val - 87
        rw [u8WrapVal, u8WrapVal]
        omega
      · simp only [if_neg h3]
        rfl

private theorem digitvalueHex_lt_iff (c : IntParse.Byte) :
    (IntParse.digitvalue c 16).val < 16 ↔ hexByteValid c.val.toNat := by
  have hc := c.property
  change 0 ≤ c.val ∧ c.val ≤ 255 at hc
  rw [digitvalueHexVal]
  unfold hexByteValid
  repeat' split
  all_goals first | omega | (constructor <;> intro _ <;> omega)

private theorem digitvalueHex_eq (c : IntParse.Byte) (h : hexByteValid c.val.toNat) :
    (IntParse.digitvalue c 16).val = ((hexByteValue c.val.toNat : Nat) : Int) := by
  have hc := c.property
  change 0 ≤ c.val ∧ c.val ≤ 255 at hc
  unfold hexByteValid at h
  rw [digitvalueHexVal]
  unfold hexByteValue
  repeat' split
  all_goals omega

private theorem representsHexDigit (c : IntParse.Byte) (d : Nat)
    (h : Numerals.RepresentsDigit 16 c d) :
    hexByteValid c.val.toNat ∧ hexByteValue c.val.toNat = d := by
  have hc := c.property
  change 0 ≤ c.val ∧ c.val ≤ 255 at hc
  unfold Numerals.RepresentsDigit at h
  unfold hexByteValid hexByteValue
  refine ⟨by omega, ?_⟩
  repeat' split
  all_goals omega

/-- `ishexdigits8` accepts the word at `i` exactly when each of its eight bytes
is a radix-16 digit of either case. -/
theorem packedHexAccept_iff (buf : IntParse.Bytes) (i : Int) :
    IntParse.ishexdigits8 (IntParse.load8 buf i) = true ↔
      ∀ k : Nat, k < 8 →
        (IntParse.digitvalue (IntParse.cu buf (i + k)) 16).val < 16 := by
  rw [packedHexLanes]
  constructor
  · intro h k hk
    exact (digitvalueHex_lt_iff (IntParse.cu buf (i + k))).mpr (h k hk)
  · intro h k hk
    exact (digitvalueHex_lt_iff (IntParse.cu buf (i + k))).mp (h k hk)

/-- On eight radix-16 digits `hexdigits8` returns their positional value, the
byte at `i` most significant. -/
private theorem packedHexValue (buf : IntParse.Bytes) (i : Int)
    (h : ∀ k : Nat, k < 8 →
      (IntParse.digitvalue (IntParse.cu buf (i + k)) 16).val < 16) :
    (IntParse.hexdigits8 (IntParse.load8 buf i)).val =
      ((((((
        (IntParse.digitvalue (IntParse.cu buf (i + (0 : Nat))) 16).val * 16 +
        (IntParse.digitvalue (IntParse.cu buf (i + (1 : Nat))) 16).val) * 16 +
        (IntParse.digitvalue (IntParse.cu buf (i + (2 : Nat))) 16).val) * 16 +
        (IntParse.digitvalue (IntParse.cu buf (i + (3 : Nat))) 16).val) * 16 +
        (IntParse.digitvalue (IntParse.cu buf (i + (4 : Nat))) 16).val) * 16 +
        (IntParse.digitvalue (IntParse.cu buf (i + (5 : Nat))) 16).val) * 16 +
        (IntParse.digitvalue (IntParse.cu buf (i + (6 : Nat))) 16).val) * 16 +
        (IntParse.digitvalue (IntParse.cu buf (i + (7 : Nat))) 16).val := by
  have valid : ∀ k : Nat, k < 8 → hexByteValid (IntParse.cuN buf (i + k)) :=
    fun k hk => (digitvalueHex_lt_iff (IntParse.cu buf (i + k))).mp (h k hk)
  have hv := packedHexLaneValue buf i valid
  have d : ∀ k : Nat, k < 8 →
      (IntParse.digitvalue (IntParse.cu buf (i + k)) 16).val =
        ((hexByteValue (IntParse.cuN buf (i + k)) : Nat) : Int) :=
    fun k hk => digitvalueHex_eq (IntParse.cu buf (i + k)) (valid k hk)
  have nn : 0 ≤ (IntParse.hexdigits8 (IntParse.load8 buf i)).val :=
    (IntParse.hexdigits8 (IntParse.load8 buf i)).property.1
  have d0 := d 0 (by decide)
  have d1 := d 1 (by decide)
  have d2 := d 2 (by decide)
  have d3 := d 3 (by decide)
  have d4 := d 4 (by decide)
  have d5 := d 5 (by decide)
  have d6 := d 6 (by decide)
  have d7 := d 7 (by decide)
  omega

/-- Eight bytes that represent the radix-16 digits `d 0, ..., d 7`, in either
letter case, pass `ishexdigits8` and convert to their positional value. -/
private theorem packedHexRepresents (buf : IntParse.Bytes) (i : Int) (d : Nat → Nat)
    (h : ∀ k : Nat, k < 8 →
      Numerals.RepresentsDigit 16 (IntParse.cu buf (i + k)) (d k)) :
    IntParse.ishexdigits8 (IntParse.load8 buf i) = true ∧
      (IntParse.hexdigits8 (IntParse.load8 buf i)).val =
        Numerals.positionalValue 16 [d 0, d 1, d 2, d 3, d 4, d 5, d 6, d 7] := by
  have r : ∀ k : Nat, k < 8 →
      hexByteValid (IntParse.cuN buf (i + k)) ∧
        hexByteValue (IntParse.cuN buf (i + k)) = d k :=
    fun k hk => representsHexDigit (IntParse.cu buf (i + k)) (d k) (h k hk)
  have valid : ∀ k : Nat, k < 8 → hexByteValid (IntParse.cuN buf (i + k)) :=
    fun k hk => (r k hk).1
  refine ⟨(packedHexLanes buf i).mpr valid, ?_⟩
  have hv := packedHexLaneValue buf i valid
  have nn : 0 ≤ (IntParse.hexdigits8 (IntParse.load8 buf i)).val :=
    (IntParse.hexdigits8 (IntParse.load8 buf i)).property.1
  have e0 := (r 0 (by decide)).2
  have e1 := (r 1 (by decide)).2
  have e2 := (r 2 (by decide)).2
  have e3 := (r 3 (by decide)).2
  have e4 := (r 4 (by decide)).2
  have e5 := (r 5 (by decide)).2
  have e6 := (r 6 (by decide)).2
  have e7 := (r 7 (by decide)).2
  simp only [Numerals.positionalValue, List.foldl_cons, List.foldl_nil, Int.ofNat_eq_coe]
  omega

end JuliaLean.Proofs.Search.parse

namespace JuliaLean.Proofs.Search.parse

open JuliaLean JuliaLean.ParsePrint

/-! ### Radix 16 through `hex8Loop` and `hex1Loop`, `base/parsers/ints.jl:120-135`

The two packed-word facts enter as the hypotheses `PackedHexAccept` and
`PackedHexValue`; `parseintHex` discharges them with `packedHexAccept_iff`
and `packedHexValue`. -/

private def PackedHexAccept : Prop :=
  ∀ (buf : IntParse.Bytes) (i : Int),
    (∀ k : Nat, k < 8 → (IntParse.digitvalue (IntParse.cu buf (i + k)) 16).val < 16) →
    IntParse.ishexdigits8 (IntParse.load8 buf i) = true

private def PackedHexValue : Prop :=
  ∀ (buf : IntParse.Bytes) (i : Int),
    (∀ k : Nat, k < 8 → (IntParse.digitvalue (IntParse.cu buf (i + k)) 16).val < 16) →
    (IntParse.hexdigits8 (IntParse.load8 buf i)).val =
      ((((((
        (IntParse.digitvalue (IntParse.cu buf (i + (0 : Nat))) 16).val * 16 +
        (IntParse.digitvalue (IntParse.cu buf (i + (1 : Nat))) 16).val) * 16 +
        (IntParse.digitvalue (IntParse.cu buf (i + (2 : Nat))) 16).val) * 16 +
        (IntParse.digitvalue (IntParse.cu buf (i + (3 : Nat))) 16).val) * 16 +
        (IntParse.digitvalue (IntParse.cu buf (i + (4 : Nat))) 16).val) * 16 +
        (IntParse.digitvalue (IntParse.cu buf (i + (5 : Nat))) 16).val) * 16 +
        (IntParse.digitvalue (IntParse.cu buf (i + (6 : Nat))) 16).val) * 16 +
        (IntParse.digitvalue (IntParse.cu buf (i + (7 : Nat))) 16).val

private theorem natShiftOr (b a c : Nat) (hc : c < 2 ^ b) :
    a * 2 ^ b ||| c = a * 2 ^ b + c := by
  rw [Nat.mul_comm a]
  exact (Nat.two_pow_add_eq_or_of_lt hc a).symm

/-- `(n << b) | v` is `n * 2^b + v` when `v < 2^b` and the sum fits. -/
private theorem shiftOrExact {u t' : IntTy} (hu : u = .u64 ∨ u = .u128) (n : JInt u)
    (v : JInt t') (b m : Nat) (hm : m = 2 ^ b) (hv0 : 0 ≤ v.val) (hlt : v.val < (m : Int))
    (hfit : n.val * (m : Int) + v.val ≤ u.max) :
    bor (shl n b) (JInt.rem u v) = JInt.wrap u (n.val * (m : Int) + v.val) := by
  have hn0 := IntegerArithmetic.unsigned_value_nonnegative hu n
  have hp : 0 ≤ n.val * (m : Int) := Int.mul_nonneg hn0 (Int.natCast_nonneg m)
  have hcast : ((n.val.toNat * 2 ^ b : Nat) : Int) = n.val * (m : Int) := by
    rw [← hm, Int.natCast_mul, Int.toNat_of_nonneg hn0]
  have hwrap := IntegerArithmetic.unsigned_wrap_value hu ((n.val.toNat * 2 ^ b : Nat) : Int)
    (Int.natCast_nonneg _)
    (by rw [hcast]; exact Int.le_trans (Int.le_add_of_nonneg_right hv0) hfit)
  have hshl : (shl n b).val.toNat = n.val.toNat * 2 ^ b := by
    change (JInt.wrap u ((n.val.toNat * 2 ^ b : Nat) : Int)).val.toNat = _
    rw [hwrap]
    exact Int.toNat_natCast _
  have hrem : (JInt.rem u v).val = v.val :=
    IntegerArithmetic.unsigned_wrap_value hu _ hv0
      (Int.le_trans (Int.le_add_of_nonneg_left hp) hfit)
  have hc : v.val.toNat < 2 ^ b := by
    rw [← hm]
    omega
  change JInt.wrap u ((((shl n b).val.toNat ||| (JInt.rem u v).val.toNat : Nat)) : Int) = _
  rw [hshl, hrem, natShiftOr b _ _ hc, Int.natCast_add, hcast, Int.toNat_of_nonneg hv0]

open IntegerArithmetic IntegerCheckedLoop in
private theorem hex1LoopExact {u : IntTy} (hu : u = .u64 ∨ u = .u128) (s : IntParse.Bytes) :
    ∀ (digits : List Int) (i k : Int) (fuel : Nat) (n : JInt u),
      k + 1 = i + (digits.length : Int) → digits.length ≤ fuel →
      (∀ d ∈ digits, 0 ≤ d ∧ d < 16) → DigitsAt s 16 i digits →
      digits.foldl (fun value digit => value * 16 + digit) n.val ≤ u.max →
      IntParse.hex1Loop s k fuel (n, i) =
        some (JInt.wrap u
          (digits.foldl (fun value digit => value * 16 + digit) n.val), k + 1) := by
  intro digits
  induction digits with
  | nil =>
    intro i k fuel n hspan hfuel hds hread hfit
    have hi : ¬ i ≤ k := by simp only [List.length_nil] at hspan; omega
    have he : i = k + 1 := by simp only [List.length_nil] at hspan; omega
    cases fuel with
    | zero => simp [IntParse.hex1Loop, he, wrap_existing_value]
    | succ fuel =>
      simp only [IntParse.hex1Loop, hi, ite_false, List.foldl_nil, wrap_existing_value]
      simp only [he]
  | cons d ds ih =>
    intro i k fuel n hspan hfuel hds hread hfit
    have hd : 0 ≤ d ∧ d < 16 := hds d (by simp)
    have htail : ∀ x ∈ ds, 0 ≤ x ∧ x < 16 := fun x hx => hds x (by simp [hx])
    have hread0 : (IntParse.digitvalue (IntParse.cu s i) 16).val = d := hread.1
    have hi : i ≤ k := by simp only [List.length_cons, Int.natCast_add] at hspan; omega
    have hn0 := unsigned_value_nonnegative hu n
    have hstep0 : 0 ≤ n.val * 16 + d := by omega
    have hstepLe := digit_fold_ge_start 16 (by decide) ds
      (fun x hx => (htail x hx).1) (n.val * 16 + d) hstep0
    change ds.foldl (fun value digit => value * 16 + digit) (n.val * 16 + d) ≤ u.max at hfit
    have hstepFit : n.val * 16 + d ≤ u.max := Int.le_trans hstepLe hfit
    have hor : bor (shl n 4) (JInt.rem u (IntParse.digitvalue (IntParse.cu s i) 16)) =
        JInt.wrap u (n.val * 16 + d) := by
      have h := shiftOrExact hu n (IntParse.digitvalue (IntParse.cu s i) 16) 4 16 (by decide)
        (by rw [hread0]; exact hd.1) (by rw [hread0]; exact hd.2)
        (by rw [hread0]; exact hstepFit)
      rw [hread0] at h
      exact h
    have hstepVal := unsigned_wrap_value hu (n.val * 16 + d) hstep0 hstepFit
    cases fuel with
    | zero => simp only [List.length_cons] at hfuel; omega
    | succ fuel =>
      have hnot : ¬ (IntParse.digitvalue (IntParse.cu s i) 16).val ≥ 16 := by
        rw [hread0]
        omega
      simp only [IntParse.hex1Loop, if_pos hi, if_neg hnot, hor]
      have hresult := ih (i + 1) k fuel (JInt.wrap u (n.val * 16 + d))
        (by simp only [List.length_cons, Int.natCast_add] at hspan; omega)
        (by simp only [List.length_cons] at hfuel; omega)
        htail hread.2 (by rw [hstepVal]; exact hfit)
      simpa only [List.foldl_cons, hstepVal] using hresult

private theorem listEightSplit {α : Type} (l : List α) (h : 8 ≤ l.length) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 rest, l = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest := by
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    | (simp only [List.length_cons, List.length_nil] at h; omega)

open IntegerArithmetic IntegerCheckedLoop in
/-- The packed loop followed by the scalar loop accumulates any span of
radix-16 digits whose value fits the accumulator. -/
private theorem hexLoopsExact (packedAccept : PackedHexAccept) (packedValue : PackedHexValue)
    {u : IntTy} (hu : u = .u64 ∨ u = .u128) (s : IntParse.Bytes) (k : Int) (fuel1 : Nat) :
    ∀ (fuel : Nat) (digits : List Int) (i : Int) (n : JInt u),
      k + 1 = i + (digits.length : Int) → digits.length ≤ fuel → digits.length ≤ fuel1 →
      (∀ d ∈ digits, 0 ≤ d ∧ d < 16) → DigitsAt s 16 i digits →
      digits.foldl (fun value digit => value * 16 + digit) n.val ≤ u.max →
      ∃ st, IntParse.hex8Loop s k fuel (n, i) = some st ∧
        IntParse.hex1Loop s k fuel1 st =
          some (JInt.wrap u
            (digits.foldl (fun value digit => value * 16 + digit) n.val), k + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro digits i n hspan _ hfuel1 hds hread hfit
    exact ⟨(n, i), by simp [IntParse.hex8Loop],
      hex1LoopExact hu s digits i k fuel1 n hspan hfuel1 hds hread hfit⟩
  | succ fuel ih =>
    intro digits i n hspan hfuel hfuel1 hds hread hfit
    by_cases h7 : k - i ≥ 7
    · have hlen : 8 ≤ digits.length := by omega
      obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, rest, rfl⟩ := listEightSplit digits hlen
      have hd0 := hds d0 (by simp)
      have hd1 := hds d1 (by simp)
      have hd2 := hds d2 (by simp)
      have hd3 := hds d3 (by simp)
      have hd4 := hds d4 (by simp)
      have hd5 := hds d5 (by simp)
      have hd6 := hds d6 (by simp)
      have hd7 := hds d7 (by simp)
      have g0 : (IntParse.digitvalue (IntParse.cu s (i + ((0 : Nat) : Int))) 16).val = d0 := by
        rw [show i + ((0 : Nat) : Int) = i by omega]
        exact hread.1
      have g1 : (IntParse.digitvalue (IntParse.cu s (i + ((1 : Nat) : Int))) 16).val = d1 := by
        rw [show i + ((1 : Nat) : Int) = i + 1 by omega]
        exact hread.2.1
      have g2 : (IntParse.digitvalue (IntParse.cu s (i + ((2 : Nat) : Int))) 16).val = d2 := by
        rw [show i + ((2 : Nat) : Int) = i + 1 + 1 by omega]
        exact hread.2.2.1
      have g3 : (IntParse.digitvalue (IntParse.cu s (i + ((3 : Nat) : Int))) 16).val = d3 := by
        rw [show i + ((3 : Nat) : Int) = i + 1 + 1 + 1 by omega]
        exact hread.2.2.2.1
      have g4 : (IntParse.digitvalue (IntParse.cu s (i + ((4 : Nat) : Int))) 16).val = d4 := by
        rw [show i + ((4 : Nat) : Int) = i + 1 + 1 + 1 + 1 by omega]
        exact hread.2.2.2.2.1
      have g5 : (IntParse.digitvalue (IntParse.cu s (i + ((5 : Nat) : Int))) 16).val = d5 := by
        rw [show i + ((5 : Nat) : Int) = i + 1 + 1 + 1 + 1 + 1 by omega]
        exact hread.2.2.2.2.2.1
      have g6 : (IntParse.digitvalue (IntParse.cu s (i + ((6 : Nat) : Int))) 16).val = d6 := by
        rw [show i + ((6 : Nat) : Int) = i + 1 + 1 + 1 + 1 + 1 + 1 by omega]
        exact hread.2.2.2.2.2.2.1
      have g7 : (IntParse.digitvalue (IntParse.cu s (i + ((7 : Nat) : Int))) 16).val = d7 := by
        rw [show i + ((7 : Nat) : Int) = i + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
        exact hread.2.2.2.2.2.2.2.1
      have hreadRest : DigitsAt s 16 (i + 8) rest := by
        have h := hread.2.2.2.2.2.2.2.2
        rw [show i + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = i + 8 by omega] at h
        exact h
      have hacc : ∀ p : Nat, p < 8 →
          (IntParse.digitvalue (IntParse.cu s (i + p)) 16).val < 16 := by
        intro p hp
        rcases eightPositions p hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Int.lt_of_le_of_lt (Int.le_of_eq g0) hd0.2
        · exact Int.lt_of_le_of_lt (Int.le_of_eq g1) hd1.2
        · exact Int.lt_of_le_of_lt (Int.le_of_eq g2) hd2.2
        · exact Int.lt_of_le_of_lt (Int.le_of_eq g3) hd3.2
        · exact Int.lt_of_le_of_lt (Int.le_of_eq g4) hd4.2
        · exact Int.lt_of_le_of_lt (Int.le_of_eq g5) hd5.2
        · exact Int.lt_of_le_of_lt (Int.le_of_eq g6) hd6.2
        · exact Int.lt_of_le_of_lt (Int.le_of_eq g7) hd7.2
      have hok := packedAccept s i hacc
      have hvalue := packedValue s i hacc
      have hn0 := unsigned_value_nonnegative hu n
      change rest.foldl (fun value digit => value * 16 + digit)
        ((((((((n.val * 16 + d0) * 16 + d1) * 16 + d2) * 16 + d3) * 16 + d4) * 16 + d5) * 16 +
          d6) * 16 + d7) ≤ u.max at hfit
      have hA0 : 0 ≤ (((((((n.val * 16 + d0) * 16 + d1) * 16 + d2) * 16 + d3) * 16 + d4) * 16 +
          d5) * 16 + d6) * 16 + d7 := by omega
      have hAfit := Int.le_trans
        (digit_fold_ge_start 16 (by decide) rest (fun x hx => (hds x (by simp [hx])).1) _ hA0)
        hfit
      have hor : bor (shl n 32) (JInt.rem u (IntParse.hexdigits8 (IntParse.load8 s i))) =
          JInt.wrap u ((((((((n.val * 16 + d0) * 16 + d1) * 16 + d2) * 16 + d3) * 16 + d4) * 16 +
            d5) * 16 + d6) * 16 + d7) := by
        have h := shiftOrExact hu n (IntParse.hexdigits8 (IntParse.load8 s i)) 32 4294967296
          (by decide) (by omega) (by omega) (by omega)
        rw [show n.val * ((4294967296 : Nat) : Int) +
            (IntParse.hexdigits8 (IntParse.load8 s i)).val =
          (((((((n.val * 16 + d0) * 16 + d1) * 16 + d2) * 16 + d3) * 16 + d4) * 16 + d5) * 16 +
            d6) * 16 + d7 by omega] at h
        exact h
      have hAval := unsigned_wrap_value hu _ hA0 hAfit
      obtain ⟨st, a, b⟩ := ih rest (i + 8)
        (JInt.wrap u ((((((((n.val * 16 + d0) * 16 + d1) * 16 + d2) * 16 + d3) * 16 + d4) * 16 +
          d5) * 16 + d6) * 16 + d7))
        (by simp only [List.length_cons, Int.natCast_add] at hspan; omega)
        (by simp only [List.length_cons] at hfuel; omega)
        (by simp only [List.length_cons] at hfuel1; omega)
        (fun x hx => hds x (by simp [hx])) hreadRest (by rw [hAval]; exact hfit)
      rw [hAval] at b
      refine ⟨st, ?_, b⟩
      simpa only [IntParse.hex8Loop, if_pos h7, hok, Bool.not_true, Bool.false_eq_true,
        ite_false, hor] using a
    · exact ⟨(n, i), by simp only [IntParse.hex8Loop, if_neg h7],
        hex1LoopExact hu s digits i k fuel1 n hspan hfuel1 hds hread hfit⟩

/-- The number of leading hexadecimal digits that cannot overflow `U`. -/
private def hexSafeDigits (u : IntTy) : Nat := if u = .u64 then 16 else 32

private theorem hexLimit {u : IntTy} (hu : u = .u64 ∨ u = .u128) :
    (if u == .u64 then (15 : Int) else 31) + 1 = (hexSafeDigits u : Int) := by
  rcases hu with rfl | rfl <;> decide

private theorem hexLimitFits {u : IntTy} (hu : u = .u64 ∨ u = .u128) :
    (16 : Int) ^ hexSafeDigits u ≤ u.max + 1 := by
  rcases hu with rfl | rfl <;> decide

private theorem hexSpanNext {u : IntTy} (hu : u = .u64 ∨ u = .u128) (i j : Int) (len : Nat)
    (hspan : j + 1 = i + (len : Int)) :
    min j (i + (if u == .u64 then 15 else 31)) + 1 =
      i + ((min len (hexSafeDigits u) : Nat) : Int) := by
  have hl := hexLimit hu
  generalize (if u == IntTy.u64 then (15 : Int) else 31) = A at hl ⊢
  by_cases h : len ≤ hexSafeDigits u
  · rw [Int.min_eq_left (by omega), Nat.min_eq_left h]
    exact hspan
  · rw [Int.min_eq_right (by omega), Nat.min_eq_right (by omega)]
    omega

open IntegerCheckedLoop in
private theorem digitsAt_take_digits (s : IntParse.Bytes) (base : Int) :
    ∀ (count : Nat) (i : Int) (digits : List Int),
      DigitsAt s base i digits → DigitsAt s base i (digits.take count) := by
  intro count
  induction count with
  | zero => intro i digits h; trivial
  | succ n ih =>
    intro i digits h
    cases digits with
    | nil => trivial
    | cons d ds => exact ⟨h.1, ih (i + 1) ds h.2⟩

open IntegerArithmetic IntegerCheckedLoop IntegerPrefixBounds in
/-- The radix-16 unchecked prefix: both loops together consume
`min digits.length (if u = .u64 then 16 else 32)` digits exactly. -/
private theorem hexPrefixRun (packedAccept : PackedHexAccept) (packedValue : PackedHexValue)
    {u : IntTy} (hu : u = .u64 ∨ u = .u128) (s : IntParse.Bytes) (i j : Int)
    (digits : List Int) (hspan : j + 1 = i + (digits.length : Int))
    (hfuel : digits.length ≤ s.length + 1)
    (hdigits : ∀ d ∈ digits, 0 ≤ d ∧ d < 16) (hread : DigitsAt s 16 i digits) :
    ∃ (count : Nat) (st : JInt u × Int), count = min digits.length (hexSafeDigits u) ∧
      (digits.take count).foldl (fun n d => n * 16 + d) 0 ≤ u.max ∧
      IntParse.hex8Loop s (min j (i + (if u == .u64 then 15 else 31))) (s.length + 1)
        (JInt.lit u 0, i) = some st ∧
      IntParse.hex1Loop s (min j (i + (if u == .u64 then 15 else 31))) (s.length + 1) st =
        some (JInt.wrap u ((digits.take count).foldl (fun n d => n * 16 + d) 0),
          i + (count : Int)) := by
  obtain ⟨count, hcdef⟩ : ∃ c, c = min digits.length (hexSafeDigits u) := ⟨_, rfl⟩
  have hcount : count ≤ digits.length := by rw [hcdef]; exact Nat.min_le_left ..
  have hcountL : count ≤ hexSafeDigits u := by rw [hcdef]; exact Nat.min_le_right ..
  have hlength : (digits.take count).length = count := List.length_take_of_le hcount
  have hnext : min j (i + (if u == .u64 then 15 else 31)) + 1 = i + (count : Int) := by
    rw [hcdef]
    exact hexSpanNext hu i j digits.length hspan
  have hpre : ∀ d ∈ digits.take count, 0 ≤ d ∧ d < 16 :=
    fun d hd => hdigits d (List.mem_of_mem_take hd)
  have hfold := digit_fold_lt_power 16 (by decide) (digits.take count) hpre 0 (by decide)
  simp only [Int.zero_add, Int.one_mul] at hfold
  have hpower : (16 : Int) ^ (digits.take count).length ≤ 16 ^ hexSafeDigits u := by
    by_cases he : (digits.take count).length = hexSafeDigits u
    · rw [he]
      exact Int.le_refl _
    · exact Int.le_of_lt (Int.pow_lt_pow_of_lt (by decide) (by rw [hlength] at he ⊢; omega))
  have hfit : (digits.take count).foldl (fun n d => n * 16 + d) 0 ≤ u.max := by
    have bound := Int.lt_of_lt_of_le hfold (Int.le_trans hpower (hexLimitFits hu))
    omega
  have hzero : (JInt.lit u 0).val = 0 :=
    unsigned_wrap_value hu 0 (by decide) (unsigned_max_nonnegative hu)
  obtain ⟨st, h8, h1⟩ := hexLoopsExact packedAccept packedValue hu s
    (min j (i + (if u == .u64 then 15 else 31))) (s.length + 1) (s.length + 1)
    (digits.take count) i (JInt.lit u 0) (by rw [hlength]; exact hnext)
    (by rw [hlength]; omega) (by rw [hlength]; omega) hpre
    (digitsAt_take_digits s 16 count i digits hread) (by rw [hzero]; exact hfit)
  rw [hzero, hnext] at h1
  exact ⟨count, st, hcdef, hfit, h8, h1⟩

set_option maxRecDepth 2000 in
open IntegerArithmetic IntegerCheckedLoop in
/-- Radix-16 exactness of `Parsers.parseint`, given the two packed-word facts. -/
private theorem parseintHexOfPacked (packedAccept : PackedHexAccept)
    (packedValue : PackedHexValue) (t : IntTy) (s : IntParse.Bytes)
    (i j : Int) (neg : Bool) (digits : List Int)
    (hsign : neg = true → t.signed = true) (hne : digits ≠ [])
    (hspan : j + 1 = i + (digits.length : Int))
    (hfuel : digits.length ≤ s.length + 1)
    (hdigits : ∀ d ∈ digits, 0 ≤ d ∧ d < 16)
    (hread : DigitsAt s 16 i digits) :
    let magnitude := digits.foldl (fun n d => n * 16 + d) 0
    let value := if neg then -magnitude else magnitude
    IntParse.parseint t s i j 16 neg =
      .ok (if t.min ≤ value ∧ value ≤ t.max then .val (JInt.lit t value) else .overflow) := by
  have hu : IntParse.uTy t = .u64 ∨ IntParse.uTy t = .u128 := by
    unfold IntParse.uTy
    split <;> simp
  have hz : 0 ≤ (IntParse.uTy t).max := unsigned_max_nonnegative hu
  by_cases hsmall : t.bits < 32
  · apply parseintOfPrefix t s i j 16 neg digits 0 (by decide) (by decide) hsign hne hspan
      hfuel hdigits hread (by omega) (by simpa using hz)
    simp [IntParse.safePrefix, show ((16 : Int) == 10) = false by decide, hsmall, JInt.lit]
  · obtain ⟨count, st, hcdef, hfit, h8, h1⟩ :=
      hexPrefixRun packedAccept packedValue hu s i j digits hspan hfuel hdigits hread
    have hcount : count ≤ digits.length := by rw [hcdef]; exact Nat.min_le_left ..
    exact parseintOfPrefix t s i j 16 neg digits count (by decide) (by decide) hsign hne hspan
      hfuel hdigits hread hcount hfit (by
        simpa only [IntParse.safePrefix, show (16 == (10 : Int)) = false by decide,
          Bool.false_eq_true, ite_false, hsmall, beq_self_eq_true, ite_true, h8] using h1)

open IntegerCheckedLoop in
/-- Radix-16 exactness of `Parsers.parseint` for every digit span of either
letter case. -/
private theorem parseintHex (t : IntTy) (s : IntParse.Bytes)
    (i j : Int) (neg : Bool) (digits : List Int)
    (hsign : neg = true → t.signed = true) (hne : digits ≠ [])
    (hspan : j + 1 = i + (digits.length : Int))
    (hfuel : digits.length ≤ s.length + 1)
    (hdigits : ∀ d ∈ digits, 0 ≤ d ∧ d < 16)
    (hread : DigitsAt s 16 i digits) :
    let magnitude := digits.foldl (fun n d => n * 16 + d) 0
    let value := if neg then -magnitude else magnitude
    IntParse.parseint t s i j 16 neg =
      .ok (if t.min ≤ value ∧ value ≤ t.max then .val (JInt.lit t value) else .overflow) :=
  parseintHexOfPacked (fun buf i h => (packedHexAccept_iff buf i).mpr h)
    (fun buf i h => packedHexValue buf i h) t s i j neg digits hsign hne hspan hfuel hdigits hread

end JuliaLean.Proofs.Search.parse

namespace JuliaLean.Proofs.Search.parse

open JuliaLean JuliaLean.ParsePrint
open IntegerArithmetic IntegerCheckedLoop IntegerPrefixBounds

/-! ### Digits and bytes -/

private theorem decimalDigit10Ascii (c : IntParse.Byte)
    (h : (IntParse.digitvalue c 10).val < 10) : 48 ≤ c.val ∧ c.val ≤ 57 := by
  have range := c.property
  change 0 ≤ c.val ∧ c.val ≤ 255 at range
  by_cases d : 48 ≤ c.val ∧ c.val ≤ 57
  · exact d
  · by_cases up : 65 ≤ c.val ∧ c.val ≤ 90
    · have v := Digits.upper_digit_value c 10 up
      omega
    · by_cases lo : 97 ≤ c.val ∧ c.val ≤ 122
      · have v := Digits.lower_digit_value_small c 10 lo (by decide)
        omega
      · have v : IntParse.digitvalue c 10 = IntParse.byte 255 := by
          simp only [IntParse.digitvalue, if_neg d, if_neg up, if_neg lo]
        rw [v] at h
        have big : (IntParse.byte 255).val = 255 := by decide
        omega

private theorem decimalAsciiAt (s : IntParse.Bytes) (ds : List Int) :
    ∀ (i : Int), DigitsAt s 10 i ds → (∀ d ∈ ds, 0 ≤ d ∧ d < 10) →
      ∀ p : Int, i ≤ p → p < i + (ds.length : Int) →
        48 ≤ (IntParse.cu s p).val ∧ (IntParse.cu s p).val ≤ 57 := by
  induction ds with
  | nil =>
    intro i hread hd p lo hi
    simp only [List.length_nil] at hi
    omega
  | cons d ds ih =>
    intro i hread hd p lo hi
    simp only [List.length_cons] at hi
    by_cases here : p = i
    · have h1 : (IntParse.digitvalue (IntParse.cu s i) 10).val = d := hread.1
      have h2 := (hd d (by simp)).2
      rw [here]
      exact decimalDigit10Ascii _ (by omega)
    · exact ih (i + 1) hread.2 (fun x hx => hd x (by simp [hx])) p (by omega) (by omega)

private theorem decimalDigitsAt_take (s : IntParse.Bytes) (base i : Int)
    (digits : List Int) (h : DigitsAt s base i digits) (n : Nat) :
    DigitsAt s base i (digits.take n) := by
  induction n generalizing i digits with
  | zero => trivial
  | succ n ih =>
    cases digits with
    | nil => trivial
    | cons d ds => exact ⟨h.1, ih (i + 1) ds h.2⟩

private theorem decimalList8 (ds : List Int) (h : 8 ≤ ds.length) :
    ∃ d0 d1 d2 d3 d4 d5 d6 d7 rest,
      ds = d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: rest := by
  rcases ds with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ | ⟨d5, _ | ⟨d6, _ |
    ⟨d7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    | (simp only [List.length_cons, List.length_nil] at h; omega)
    | (simp only [List.length_cons, List.length_nil] at h)

/-! ### Small tails (at most seven digits) -/

private theorem decimalFoldSplitSmall (B : List Int) (a : Int) (h : B.length ≤ 7) :
    B.foldl (fun (n : Int) (d : Int) => n * 10 + d) a =
      a * 10 ^ B.length + B.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0 := by
  rcases B with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ |
    ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | (simp only [List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil,
        Nat.reduceAdd, Int.reducePow]; omega)
    | (simp only [List.length_cons] at h; omega)

private theorem decimalPowSmall (c : Nat) (h : c ≤ 7) : (10 : Int) ^ c ≤ 10000000 := by
  have split : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem decimalPowVal {u : IntTy} (hu : u = .u64 ∨ u = .u128) (c : Nat) (h : c ≤ 7) :
    (JInt.rem u (JInt.wrap .u64 ((JInt.lit .u64 1).val * 10 ^ c))).val = 10 ^ c := by
  have split : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (rcases hu with rfl | rfl <;> decide)

/-! ### Unsigned multiply-add without wrap -/

private theorem decimalAccumVal {u : IntTy} (hu : u = .u64 ∨ u = .u128)
    (n q x : JInt u) (Q P : Int) (hq : q.val = Q) (hx : x.val = P)
    (hQ : 0 ≤ Q) (hP : 0 ≤ P) (hfit : n.val * Q + P ≤ u.max) :
    (n * q + x).val = n.val * Q + P := by
  have hmin := unsigned_min_zero hu
  have hn0 := unsigned_value_nonnegative hu n
  have hprod : 0 ≤ n.val * Q := Int.mul_nonneg hn0 hQ
  have hm : (n * q).val = n.val * Q := by
    change wrapInt u (n.val * q.val) = _
    rw [hq]
    exact wrapInt_of_inRange u _ ⟨by omega, by omega⟩
  change wrapInt u ((n * q).val + x.val) = _
  rw [hm, hx]
  exact wrapInt_of_inRange u _ ⟨by omega, hfit⟩

/-! ### One eight-digit chunk, then the single induction on consumed chunks -/

private theorem decimalBlockValue (s : IntParse.Bytes) (i : Int)
    (d0 d1 d2 d3 d4 d5 d6 d7 : Int) (rest : List Int)
    (hread : DigitsAt s 10 i (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: rest))
    (h0 : 0 ≤ d0 ∧ d0 < 10) (h1 : 0 ≤ d1 ∧ d1 < 10) (h2 : 0 ≤ d2 ∧ d2 < 10)
    (h3 : 0 ≤ d3 ∧ d3 < 10) (h4 : 0 ≤ d4 ∧ d4 < 10) (h5 : 0 ≤ d5 ∧ d5 < 10)
    (h6 : 0 ≤ d6 ∧ d6 < 10) (h7 : 0 ≤ d7 ∧ d7 < 10) :
    (packedDecimalValue s i : Int) =
      10000000 * d0 + 1000000 * d1 + 100000 * d2 + 10000 * d3 +
        1000 * d4 + 100 * d5 + 10 * d6 + d7 := by
  have r0 : (IntParse.digitvalue (IntParse.cu s i) 10).val = d0 := hread.1
  have r1 : (IntParse.digitvalue (IntParse.cu s (i + 1)) 10).val = d1 := hread.2.1
  have r2 : (IntParse.digitvalue (IntParse.cu s (i + 1 + 1)) 10).val = d2 := hread.2.2.1
  have r3 : (IntParse.digitvalue (IntParse.cu s (i + 1 + 1 + 1)) 10).val = d3 :=
    hread.2.2.2.1
  have r4 : (IntParse.digitvalue (IntParse.cu s (i + 1 + 1 + 1 + 1)) 10).val = d4 :=
    hread.2.2.2.2.1
  have r5 : (IntParse.digitvalue (IntParse.cu s (i + 1 + 1 + 1 + 1 + 1)) 10).val = d5 :=
    hread.2.2.2.2.2.1
  have r6 : (IntParse.digitvalue (IntParse.cu s (i + 1 + 1 + 1 + 1 + 1 + 1)) 10).val = d6 :=
    hread.2.2.2.2.2.2.1
  have r7 : (IntParse.digitvalue
      (IntParse.cu s (i + 1 + 1 + 1 + 1 + 1 + 1 + 1)) 10).val = d7 :=
    hread.2.2.2.2.2.2.2.1
  have a0 := decimalDigit10Ascii (IntParse.cu s i) (by omega)
  have a1 := decimalDigit10Ascii (IntParse.cu s (i + 1)) (by omega)
  have a2 := decimalDigit10Ascii (IntParse.cu s (i + 1 + 1)) (by omega)
  have a3 := decimalDigit10Ascii (IntParse.cu s (i + 1 + 1 + 1)) (by omega)
  have a4 := decimalDigit10Ascii (IntParse.cu s (i + 1 + 1 + 1 + 1)) (by omega)
  have a5 := decimalDigit10Ascii (IntParse.cu s (i + 1 + 1 + 1 + 1 + 1)) (by omega)
  have a6 := decimalDigit10Ascii (IntParse.cu s (i + 1 + 1 + 1 + 1 + 1 + 1)) (by omega)
  have a7 := decimalDigit10Ascii (IntParse.cu s (i + 1 + 1 + 1 + 1 + 1 + 1 + 1)) (by omega)
  have v0 := Digits.decimal_digit_value (IntParse.cu s i) 10 a0
  have v1 := Digits.decimal_digit_value (IntParse.cu s (i + 1)) 10 a1
  have v2 := Digits.decimal_digit_value (IntParse.cu s (i + 1 + 1)) 10 a2
  have v3 := Digits.decimal_digit_value (IntParse.cu s (i + 1 + 1 + 1)) 10 a3
  have v4 := Digits.decimal_digit_value (IntParse.cu s (i + 1 + 1 + 1 + 1)) 10 a4
  have v5 := Digits.decimal_digit_value (IntParse.cu s (i + 1 + 1 + 1 + 1 + 1)) 10 a5
  have v6 := Digits.decimal_digit_value (IntParse.cu s (i + 1 + 1 + 1 + 1 + 1 + 1)) 10 a6
  have v7 := Digits.decimal_digit_value
    (IntParse.cu s (i + 1 + 1 + 1 + 1 + 1 + 1 + 1)) 10 a7
  have e0 : IntParse.cuN s (i + ((0 : Nat) : Int)) = (IntParse.cu s i).val.toNat :=
    congrArg (fun p => (IntParse.cu s p).val.toNat) (by omega : i + ((0 : Nat) : Int) = i)
  have e1 : IntParse.cuN s (i + ((1 : Nat) : Int)) = (IntParse.cu s (i + 1)).val.toNat :=
    congrArg (fun p => (IntParse.cu s p).val.toNat)
      (by omega : i + ((1 : Nat) : Int) = i + 1)
  have e2 : IntParse.cuN s (i + ((2 : Nat) : Int)) =
      (IntParse.cu s (i + 1 + 1)).val.toNat :=
    congrArg (fun p => (IntParse.cu s p).val.toNat)
      (by omega : i + ((2 : Nat) : Int) = i + 1 + 1)
  have e3 : IntParse.cuN s (i + ((3 : Nat) : Int)) =
      (IntParse.cu s (i + 1 + 1 + 1)).val.toNat :=
    congrArg (fun p => (IntParse.cu s p).val.toNat)
      (by omega : i + ((3 : Nat) : Int) = i + 1 + 1 + 1)
  have e4 : IntParse.cuN s (i + ((4 : Nat) : Int)) =
      (IntParse.cu s (i + 1 + 1 + 1 + 1)).val.toNat :=
    congrArg (fun p => (IntParse.cu s p).val.toNat)
      (by omega : i + ((4 : Nat) : Int) = i + 1 + 1 + 1 + 1)
  have e5 : IntParse.cuN s (i + ((5 : Nat) : Int)) =
      (IntParse.cu s (i + 1 + 1 + 1 + 1 + 1)).val.toNat :=
    congrArg (fun p => (IntParse.cu s p).val.toNat)
      (by omega : i + ((5 : Nat) : Int) = i + 1 + 1 + 1 + 1 + 1)
  have e6 : IntParse.cuN s (i + ((6 : Nat) : Int)) =
      (IntParse.cu s (i + 1 + 1 + 1 + 1 + 1 + 1)).val.toNat :=
    congrArg (fun p => (IntParse.cu s p).val.toNat)
      (by omega : i + ((6 : Nat) : Int) = i + 1 + 1 + 1 + 1 + 1 + 1)
  have e7 : IntParse.cuN s (i + ((7 : Nat) : Int)) =
      (IntParse.cu s (i + 1 + 1 + 1 + 1 + 1 + 1 + 1)).val.toNat :=
    congrArg (fun p => (IntParse.cu s p).val.toNat)
      (by omega : i + ((7 : Nat) : Int) = i + 1 + 1 + 1 + 1 + 1 + 1 + 1)
  rw [packedDecimalValueUnfold, e0, e1, e2, e3, e4, e5, e6, e7]
  omega

/-- The accumulator after `m` whole chunks is the ordinary radix-10 fold of the
`8 * m` digits they cover, for every unsigned start value that does not overflow. -/
private theorem decimalBlocksExact {u : IntTy} (hu : u = .u64 ∨ u = .u128)
    (s : IntParse.Bytes) (m : Nat) :
    ∀ (ds : List Int) (i : Int) (n : JInt u),
      ds.length = 8 * m →
      (∀ d ∈ ds, 0 ≤ d ∧ d < 10) →
      DigitsAt s 10 i ds →
      ds.foldl (fun (n : Int) (d : Int) => n * 10 + d) n.val ≤ u.max →
      packedDecimalBlocks s m n i =
        JInt.wrap u (ds.foldl (fun (n : Int) (d : Int) => n * 10 + d) n.val) := by
  induction m with
  | zero =>
    intro ds i n hlen hd hread hfit
    cases ds with
    | nil => exact (wrap_existing_value n).symm
    | cons d ds =>
      simp only [List.length_cons] at hlen
      omega
  | succ m ih =>
    intro ds i n hlen hd hread hfit
    obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, rest, rfl⟩ := decimalList8 ds (by omega)
    have h0 := hd d0 (by simp)
    have h1 := hd d1 (by simp)
    have h2 := hd d2 (by simp)
    have h3 := hd d3 (by simp)
    have h4 := hd d4 (by simp)
    have h5 := hd d5 (by simp)
    have h6 := hd d6 (by simp)
    have h7 := hd d7 (by simp)
    have hrestDigits : ∀ d ∈ rest, 0 ≤ d ∧ d < 10 := fun d hm => hd d (by simp [hm])
    have value := decimalBlockValue s i d0 d1 d2 d3 d4 d5 d6 d7 rest hread
      h0 h1 h2 h3 h4 h5 h6 h7
    have foldEq : (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: rest).foldl
        (fun (n : Int) (d : Int) => n * 10 + d) n.val =
        rest.foldl (fun (n : Int) (d : Int) => n * 10 + d)
          (n.val * 100000000 + (packedDecimalValue s i : Int)) := by
      simp only [List.foldl_cons]
      exact congrArg
        (fun a => rest.foldl (fun (n : Int) (d : Int) => n * 10 + d) a) (by omega)
    rw [foldEq] at hfit ⊢
    have hn0 := unsigned_value_nonnegative hu n
    have hstart : 0 ≤ n.val * 100000000 + (packedDecimalValue s i : Int) := by omega
    have hge := digit_fold_ge_start 10 (by decide) rest
      (fun d hm => (hrestDigits d hm).1) _ hstart
    have hlit : (JInt.lit u 100000000).val = 100000000 := by
      rcases hu with rfl | rfl <;> decide
    have hpv : (JInt.wrap u (packedDecimalValue s i : Int)).val =
        (packedDecimalValue s i : Int) :=
      unsigned_wrap_value hu _ (by omega) (by omega)
    have hval := decimalAccumVal hu n (JInt.lit u 100000000)
      (JInt.wrap u (packedDecimalValue s i : Int)) 100000000
      (packedDecimalValue s i : Int) hlit hpv (by decide) (by omega) (by omega)
    have h8 : DigitsAt s 10 (i + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) rest :=
      hread.2.2.2.2.2.2.2.2
    have e8 : i + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = i + 8 := by omega
    rw [e8] at h8
    have step := ih rest (i + 8)
      (n * JInt.lit u 100000000 + JInt.wrap u (packedDecimalValue s i : Int))
      (by simp only [List.length_cons] at hlen; omega) hrestDigits h8
      (by rw [hval]; exact hfit)
    rw [hval] at step
    exact step

/-! ### The power-of-ten accumulator of `decTPLoop` -/

private theorem decimalTPPower (s : IntParse.Bytes) (k : Int) :
    ∀ (fuel : Nat) (tt p : JInt .u64) (q : Int) (t' p' : JInt .u64) (i' : Int),
      IntParse.decTPLoop s k fuel (tt, p, q) = some (t', p', i') →
      ∃ c : Nat, i' = q + (c : Int) ∧ p' = JInt.wrap .u64 (p.val * 10 ^ c) := by
  intro fuel
  induction fuel with
  | zero =>
    intro tt p q t' p' i' run
    simp only [IntParse.decTPLoop, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨_, rfl, rfl⟩ := run
    have e : p.val * (10 : Int) ^ (0 : Nat) = p.val := by simp
    exact ⟨0, by omega,
      (wrap_existing_value p).symm.trans (congrArg (JInt.wrap .u64) e.symm)⟩
  | succ fuel ih =>
    intro tt p q t' p' i' run
    by_cases inside : q ≤ k
    · by_cases bad : (IntParse.cu s q - IntParse.byte 48).val > 9
      · simp [IntParse.decTPLoop, inside, bad] at run
      · simp only [IntParse.decTPLoop, if_pos inside, if_neg bad] at run
        obtain ⟨c, hc1, hc2⟩ := ih _ _ _ _ _ _ run
        refine ⟨c + 1, by omega, ?_⟩
        have hten : (JInt.lit .u64 10).val = 10 := by decide
        have hm : (p * JInt.lit .u64 10).val = p.val * 10 % (2 : Int) ^ 64 :=
          congrArg (fun z : Int => p.val * z % (2 : Int) ^ 64) hten
        rw [hc2]
        apply Subtype.ext
        change (p * JInt.lit .u64 10).val * 10 ^ c % (2 : Int) ^ 64 =
          p.val * 10 ^ (c + 1) % (2 : Int) ^ 64
        rw [hm, Int.mul_emod (p.val * 10 % (2 : Int) ^ 64) (10 ^ c) ((2 : Int) ^ 64),
          Int.emod_emod, ← Int.mul_emod]
        exact congrArg (fun x : Int => x % (2 : Int) ^ 64)
          (calc
            p.val * 10 * 10 ^ c = p.val * (10 * 10 ^ c) := Int.mul_assoc ..
            _ = p.val * 10 ^ (c + 1) := congrArg (p.val * ·) (Int.pow_succ' ..).symm)
    · simp only [IntParse.decTPLoop, if_neg inside, Option.some.injEq,
        Prod.mk.injEq] at run
      obtain ⟨_, rfl, rfl⟩ := run
      have e : p.val * (10 : Int) ^ (0 : Nat) = p.val := by simp
      exact ⟨0, by omega,
        (wrap_existing_value p).symm.trans (congrArg (JInt.wrap .u64) e.symm)⟩

/-! ### `safePrefix` in base 10 -/

/-- `A` is the part consumed by `dec8Loop` (`m` whole chunks), `B` the at most seven
digits left for `dec1Loop` (64-bit accumulator) or `decTPLoop` (128-bit). -/
private theorem decimalSafePrefix (t : IntTy) (s : IntParse.Bytes) (i j : Int)
    (m : Nat) (A B : List Int)
    (hAlen : A.length = 8 * m) (hBlen : B.length ≤ 7)
    (hAd : ∀ d ∈ A, 0 ≤ d ∧ d < 10) (hBd : ∀ d ∈ B, 0 ≤ d ∧ d < 10)
    (hAread : DigitsAt s 10 i A)
    (hBread : DigitsAt s 10 (i + ((8 * m : Nat) : Int)) B)
    (hk : min j (i + (if IntParse.uTy t == .u64 then 18 else 37)) + 1 =
      i + ((8 * m : Nat) : Int) + (B.length : Int))
    (hfuel : 8 * m + B.length ≤ s.length + 1)
    (hfit : B.foldl (fun (n : Int) (d : Int) => n * 10 + d)
      (A.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0) ≤ (IntParse.uTy t).max) :
    IntParse.safePrefix t s i j 10 =
      some (JInt.wrap (IntParse.uTy t)
        (B.foldl (fun (n : Int) (d : Int) => n * 10 + d)
          (A.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0)),
        i + ((8 * m : Nat) : Int) + (B.length : Int)) := by
  have hu : IntParse.uTy t = .u64 ∨ IntParse.uTy t = .u128 := by
    unfold IntParse.uTy
    split <;> simp
  let k := min j (i + (if IntParse.uTy t == .u64 then 18 else 37))
  have hk' : k + 1 = i + ((8 * m : Nat) : Int) + (B.length : Int) := hk
  have hA0 : 0 ≤ A.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0 :=
    nonnegative_digit_fold 10 (by decide) A (fun d h => (hAd d h).1) 0 (by decide)
  have hAle : A.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0 ≤
      B.foldl (fun (n : Int) (d : Int) => n * 10 + d)
        (A.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0) :=
    digit_fold_ge_start 10 (by decide) B (fun d h => (hBd d h).1) _ hA0
  have hAfit := Int.le_trans hAle hfit
  have hzero : (JInt.lit (IntParse.uTy t) 0).val = 0 :=
    unsigned_wrap_value hu 0 (by decide) (unsigned_max_nonnegative hu)
  have hN8 : (JInt.wrap (IntParse.uTy t)
      (A.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0)).val =
      A.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0 :=
    unsigned_wrap_value hu _ hA0 hAfit
  have asciiA := decimalAsciiAt s A i hAread hAd
  have asciiB := decimalAsciiAt s B (i + ((8 * m : Nat) : Int)) hBread hBd
  have blocks := decimalBlocksExact hu s m A i (JInt.lit (IntParse.uTy t) 0) hAlen hAd
    hAread (by rw [hzero]; exact hAfit)
  rw [hzero] at blocks
  have dec8 := dec8LoopDigitBlocks s k m (s.length + 1) (JInt.lit (IntParse.uTy t) 0) i
    (i + ((8 * m : Nat) : Int)) (by omega)
    (fun r lo hi => by
      have a := asciiA r lo (by omega)
      change 48 ≤ (IntParse.cu s r).val.toNat ∧ (IntParse.cu s r).val.toNat ≤ 57
      omega)
    (by omega) (by omega) (by omega)
  rw [blocks] at dec8
  have asciiTail : ∀ p : Int, i + ((8 * m : Nat) : Int) ≤ p → p ≤ k →
      48 ≤ (IntParse.cu s p).val ∧ (IntParse.cu s p).val ≤ 57 :=
    fun p lo hi => asciiB p lo (by omega)
  rcases hu with h64 | h128
  · have hb : (IntParse.uTy t == IntTy.u64) = true := beq_iff_eq.mpr h64
    have tail := DecimalLoop.dec1LoopExact (Or.inl h64) s B (i + ((8 * m : Nat) : Int)) k
      (s.length + 1)
      (JInt.wrap (IntParse.uTy t) (A.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0))
      hk' (by omega) hBd hBread asciiTail (by rw [hN8]; exact hfit)
    rw [hN8] at tail
    dsimp only [IntParse.safePrefix]
    rw [if_pos (by decide : (10 == (10 : Int)) = true), dec8]
    try dsimp only
    rw [if_pos hb, tail, hk']
  · have hb : ¬ (IntParse.uTy t == IntTy.u64) = true :=
      fun h => absurd (h128.symm.trans (beq_iff_eq.mp h)) (by decide)
    have hu' : IntParse.uTy t = .u64 ∨ IntParse.uTy t = .u128 := Or.inr h128
    have hz64 : (JInt.lit .u64 0).val = 0 := by decide
    have hB0 : 0 ≤ B.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0 :=
      nonnegative_digit_fold 10 (by decide) B (fun d h => (hBd d h).1) 0 (by decide)
    have hBlt := digit_fold_lt_power 10 (by decide) B hBd 0 (by decide)
    have hpowLe := decimalPowSmall B.length hBlen
    have hpow0 : (0 : Int) ≤ 10 ^ B.length := Int.pow_nonneg (by decide)
    have hBsmall : B.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0 ≤ 9999999 := by
      omega
    have h64max : (9999999 : Int) ≤ IntTy.u64.max := by decide
    have mag := DecimalLoop.decTPLoop_magnitudeExact s B (i + ((8 * m : Nat) : Int)) k
      (s.length + 1) (JInt.lit .u64 0) (JInt.lit .u64 1) hk' (by omega) hBd hBread
      asciiTail (by rw [hz64]; omega)
    rw [hz64] at mag
    have tp : IntParse.decTPLoop s k (s.length + 1)
        (JInt.lit .u64 0, JInt.lit .u64 1, i + ((8 * m : Nat) : Int)) =
        some (JInt.wrap .u64 (B.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0),
          JInt.wrap .u64 ((JInt.lit .u64 1).val * 10 ^ B.length), k + 1) := by
      cases hrun : IntParse.decTPLoop s k (s.length + 1)
          (JInt.lit .u64 0, JInt.lit .u64 1, i + ((8 * m : Nat) : Int)) with
      | none =>
        rw [hrun] at mag
        simp at mag
      | some out =>
        obtain ⟨tv, pv, nx⟩ := out
        rw [hrun] at mag
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at mag
        obtain ⟨c, hc1, hc2⟩ := decimalTPPower s k (s.length + 1) _ _ _ tv pv nx hrun
        have hnx := mag.2
        have hc : c = B.length := by omega
        rw [mag.1, hc2, hnx, hc]
    have split2 := decimalFoldSplitSmall B
      (A.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0) hBlen
    have hprod : 0 ≤ A.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0 * 10 ^ B.length :=
      Int.mul_nonneg hA0 hpow0
    have total : A.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0 * 10 ^ B.length +
        B.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0 ≤ (IntParse.uTy t).max := by
      rw [← split2]
      exact hfit
    have hpowVal := decimalPowVal hu' B.length hBlen
    have htVal : (JInt.rem (IntParse.uTy t)
        (JInt.wrap .u64 (B.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0))).val =
        B.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0 := by
      change (JInt.wrap (IntParse.uTy t)
        (JInt.wrap .u64 (B.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0)).val).val = _
      rw [unsigned_wrap_value (Or.inl rfl) _ hB0 (by omega)]
      exact unsigned_wrap_value hu' _ hB0 (by omega)
    have accum := decimalAccumVal hu'
      (JInt.wrap (IntParse.uTy t) (A.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0))
      (JInt.rem (IntParse.uTy t) (JInt.wrap .u64 ((JInt.lit .u64 1).val * 10 ^ B.length)))
      (JInt.rem (IntParse.uTy t)
        (JInt.wrap .u64 (B.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0)))
      (10 ^ B.length) (B.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0)
      hpowVal htVal hpow0 hB0 (by rw [hN8]; exact total)
    have hall0 : 0 ≤ B.foldl (fun (n : Int) (d : Int) => n * 10 + d)
        (A.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0) := Int.le_trans hA0 hAle
    have target :
        JInt.wrap (IntParse.uTy t) (A.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0) *
            JInt.rem (IntParse.uTy t)
              (JInt.wrap .u64 ((JInt.lit .u64 1).val * 10 ^ B.length)) +
          JInt.rem (IntParse.uTy t)
            (JInt.wrap .u64 (B.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0)) =
        JInt.wrap (IntParse.uTy t)
          (B.foldl (fun (n : Int) (d : Int) => n * 10 + d)
            (A.foldl (fun (n : Int) (d : Int) => n * 10 + d) 0)) := by
      apply Subtype.ext
      rw [accum, hN8, unsigned_wrap_value hu' _ hall0 hfit, split2]
    dsimp only [IntParse.safePrefix]
    rw [if_pos (by decide : (10 == (10 : Int)) = true), dec8]
    try dsimp only
    rw [if_neg hb, tp]
    try dsimp only
    rw [target, hk']

/-! ### `parseint` in base 10 -/

set_option maxRecDepth 2000 in
private theorem parseintDecimal (t : IntTy) (s : IntParse.Bytes)
    (i j : Int) (neg : Bool) (digits : List Int)
    (hsign : neg = true → t.signed = true) (hne : digits ≠ [])
    (hspan : j + 1 = i + (digits.length : Int))
    (hfuel : digits.length ≤ s.length + 1)
    (hdigits : ∀ d ∈ digits, 0 ≤ d ∧ d < 10)
    (hread : DigitsAt s 10 i digits) :
    let magnitude := digits.foldl (fun n d => n * 10 + d) 0
    let value := if neg then -magnitude else magnitude
    IntParse.parseint t s i j 10 neg =
      .ok (if t.min ≤ value ∧ value ≤ t.max then .val (JInt.lit t value) else .overflow) := by
  have hu : IntParse.uTy t = .u64 ∨ IntParse.uTy t = .u128 := by
    unfold IntParse.uTy
    split <;> simp
  have hbud : ∃ L : Nat,
      (if IntParse.uTy t == IntTy.u64 then (18 : Int) else 37) = (L : Int) - 1 ∧
        (IntParse.safedigits (IntParse.uTy t) 10).toNat = L := by
    rcases hu with h | h <;> rw [h]
    · exact ⟨19, by decide, by decide⟩
    · exact ⟨38, by decide, by decide⟩
  obtain ⟨L, hL1, hL2⟩ := hbud
  obtain ⟨count, hcdef⟩ : ∃ c : Nat, c = min digits.length L := ⟨_, rfl⟩
  have hcount : count ≤ digits.length := by omega
  have hlength : (digits.take count).length = count := List.length_take_of_le hcount
  have hnext : min j (i + (if IntParse.uTy t == .u64 then (18 : Int) else 37)) + 1 =
      i + (count : Int) := by
    rw [hL1]
    omega
  have hpre : ∀ d ∈ digits.take count, 0 ≤ d ∧ d < 10 :=
    fun d hd => hdigits d (List.mem_of_mem_take hd)
  have hfit := safe_digit_prefix_fits hu 10 (by decide) (by decide) (digits.take count)
    hpre (by rw [hlength, hL2]; omega)
  have hreadPre := decimalDigitsAt_take s 10 i digits hread count
  have hAlen : ((digits.take count).take (8 * (count / 8))).length = 8 * (count / 8) :=
    List.length_take_of_le (by rw [hlength]; omega)
  have hBlen : ((digits.take count).drop (8 * (count / 8))).length =
      count - 8 * (count / 8) := by
    rw [List.length_drop, hlength]
  have hsplit : (digits.take count).foldl (fun n d => n * 10 + d) 0 =
      ((digits.take count).drop (8 * (count / 8))).foldl (fun n d => n * 10 + d)
        (((digits.take count).take (8 * (count / 8))).foldl (fun n d => n * 10 + d) 0) := by
    rw [← List.foldl_append, List.take_append_drop]
  have hprefix := decimalSafePrefix t s i j (count / 8)
    ((digits.take count).take (8 * (count / 8)))
    ((digits.take count).drop (8 * (count / 8)))
    hAlen (by omega)
    (fun d hd => hpre d (List.mem_of_mem_take hd))
    (fun d hd => hpre d (List.mem_of_mem_drop hd))
    (decimalDigitsAt_take s 10 i _ hreadPre _)
    (digitsAt_drop_digits s 10 i _ hreadPre _)
    (by rw [hnext]; omega) (by omega) (by rw [← hsplit]; exact hfit)
  have eidx : i + ((8 * (count / 8) : Nat) : Int) +
      (((digits.take count).drop (8 * (count / 8))).length : Int) = i + (count : Int) := by
    omega
  rw [eidx, ← hsplit] at hprefix
  exact parseintOfPrefix t s i j 10 neg digits count (by decide) (by decide) hsign hne
    hspan hfuel hdigits hread hcount hfit hprefix

end JuliaLean.Proofs.Search.parse

namespace JuliaLean.Proofs.Search.parse.Grammar

open JuliaLean JuliaLean.ParsePrint

theorem representedParseintContract_proven : RepresentedParseintContract := by
  intro t base neg bytes digits value hb0 hb1 hne hsign hrep hvalue
  let ds := digits.map Int.ofNat
  have hds : ds ≠ [] := fun h => hne (List.map_eq_nil_iff.mp h)
  have hlen : bytes.length = ds.length := by
    simpa [ds] using shape_represents_lengths base bytes digits hrep
  obtain ⟨hread, hbounds⟩ := shape_digitsAt base bytes digits hrep bytes 1 (by
    intro k _
    rw [show (1 : Int) + k - 1 = k by omega])
  have hspan : IntParse.ncu bytes + 1 = 1 + (ds.length : Int) := by
    simp [IntParse.ncu, hlen, Int.add_comm]
  have hfuel : ds.length ≤ bytes.length + 1 := by omega
  have hm : ds.foldl (fun n d => n * base + d) 0 = Numerals.positionalValue base digits := by
    simp [ds, List.foldl_map, Numerals.positionalValue]
  have hbackend : IntParse.parseint t bytes 1 (IntParse.ncu bytes) base neg =
      .ok (if t.min ≤ value ∧ value ≤ t.max then .val (JInt.lit t value) else .overflow) := by
    by_cases h10 : base = 10
    · subst base
      simpa only [hvalue, hm] using
        parseintDecimal t bytes 1 (IntParse.ncu bytes) neg ds hsign hds hspan hfuel hbounds hread
    · by_cases h16 : base = 16
      · subst base
        simpa only [hvalue, hm] using
          parseintHex t bytes 1 (IntParse.ncu bytes) neg ds hsign hds hspan hfuel hbounds hread
      · simpa only [hvalue, hm] using
          parseintScalar t bytes 1 (IntParse.ncu bytes) base neg ds hb0 hb1 h10 h16
            hsign hds hspan hfuel hbounds hread
  refine ⟨fun h => by simpa [h] using hbackend, fun h => ?_⟩
  have hout : ¬ (t.min ≤ value ∧ value ≤ t.max) := by omega
  simpa [hout] using hbackend

end JuliaLean.Proofs.Search.parse.Grammar
