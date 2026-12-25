import JuliaLean.Proofs.base.intfuncs.DecimalArithmetic
import JuliaLean.Proofs.base.intfuncs.BasePositiveNative

namespace JuliaLean.Proofs.base.intfuncs.holdRestated

open JuliaLean JuliaLean.base.intfuncs
open JuliaLean.Derived.Topic4.Group12

open HexFormatWork in
private theorem store_decimal_pair (b : Buffer) (pre tail : List Nat) (a c v : Nat) (i : Int)
    (hb : b.bytes = pre ++ a :: c :: tail) (hi : i = (pre.length : Int) + 2) :
    (store (store b i (v / 256 % 256)) (i - 1) (v % 256)).bytes =
      pre ++ (v % 256) :: (v / 256 % 256) :: tail := by
  have hd : i = ((pre ++ [a]).length : Int) + 1 := by
    simp only [hi, List.length_append, List.length_singleton, Int.natCast_add, Int.natCast_one]
    omega
  have hfirst : (store b i (v / 256 % 256)).bytes =
      pre ++ a :: (v / 256 % 256) :: tail := by
    rw [hd]
    simpa only [List.append_assoc, List.singleton_append] using
      store_at_append b (pre ++ [a]) c tail (v / 256 % 256)
        (by simpa only [List.append_assoc, List.singleton_append] using hb) (Nat.mod_lt _ (by decide))
  have hindex : i - 1 = (pre.length : Int) + 1 := by omega
  rw [hindex]
  exact store_at_append _ pre a _ _ hfirst (Nat.mod_lt _ (by decide))

private def decimalTailPair (s : Buffer × JInt .u64 × Int) : Jl (Buffer × JInt .u64 × Int) := do
  let (str, y, i) := s
  if i ≥ 2 then
    let d := JuliaLean.base.int.lit .u64 (y.val / 100)
    let r := (y.val % 100).toNat
    let v ← decimalPair r
    let str := readTable str (r + 1) 100
    pure (store (store str i (v / 256 % 256)) (i - 1) (v % 256), d, i - 2)
  else pure s

open FormatWork HexFormatWork in
private theorem decimalTail_written (fuel : Nat) (neg : Bool) (k : Nat) (x : JInt .u64)
    (buf : Buffer) (tail : List Nat) (hbuf : buf.bytes = List.replicate ((boolInt neg).toNat + k) 0 ++ tail)
    (hcount : x.val < (10 : Int) ^ k) (hbudget : k / 2 + 1 ≤ fuel) :
    ∃ out, (do
      let (b, y, i) ← repeatM fuel decimalTailPair (buf, x, boolInt neg + k)
      pure (minusSign neg (if i > boolInt neg then store b i (48 + (y.val % 10).toNat % 256) else b))) = .ok out ∧
      out.bytes = (if neg then [45] else []) ++ writtenDigits 10 false k x.val ++ tail := by
  induction fuel generalizing k x buf tail with
  | zero => omega
  | succ fuel ih =>
    have hx : 0 ≤ x.val := x.property.1
    have hn : 0 ≤ boolInt neg := by cases neg <;> decide
    have hs : boolInt neg ≤ 1 := by cases neg <;> decide
    by_cases hk : 2 ≤ k
    · let q := JuliaLean.base.int.lit .u64 (x.val / 100)
      have hq : q.val = x.val / 100 := by
        apply JuliaLean.Proofs.base.int.lit_of_fits
        exact ⟨Int.ediv_nonneg hx (by decide),
          Int.le_trans (Int.ediv_le_self _ hx) x.property.2⟩
      let r := (x.val % 100).toNat
      have hr : r < 100 := by dsimp only [r]; omega
      obtain ⟨v, hv, hhi, hlo⟩ := append_decimal_pair r hr
      let pre := List.replicate ((boolInt neg).toNat + (k - 2)) 0
      let i := boolInt neg + (k : Int)
      let b := readTable buf (r + 1) 100
      let after := store (store b i (v / 256 % 256)) (i - 1) (v % 256)
      have hb : b.bytes = pre ++ 0 :: 0 :: tail := by
        change buf.bytes = _
        rw [hbuf, show (boolInt neg).toNat + k = (boolInt neg).toNat + (k - 2) + 2 by omega,
          ← List.replicate_append_replicate]
        simp only [pre, List.append_assoc]
        rfl
      have hib : i = (pre.length : Int) + 2 := by
        simp only [i, pre, List.length_replicate, Int.natCast_add, Int.toNat_of_nonneg hn]
        omega
      have hafter := store_decimal_pair b pre tail 0 0 v i hb hib
      have hsmall : q.val < (10 : Int) ^ (k - 2) := by
        rw [hq, Int.ediv_lt_iff_lt_mul (by decide : (0 : Int) < 100),
          ← show (10 : Int) ^ 2 = 100 from rfl, ← Int.pow_add, Nat.sub_add_cancel hk]
        exact hcount
      obtain ⟨out, hrun, hstr⟩ := ih (k - 2) q after
        ((v % 256) :: (v / 256 % 256) :: tail) hafter hsmall (by omega)
      have step : decimalTailPair (buf, x, i) = .ok (after, q, boolInt neg + ((k - 2 : Nat) : Int)) := by
        unfold decimalTailPair
        dsimp only
        rw [if_pos (show 2 ≤ i by dsimp only [i]; omega)]
        simp only [hv, Bind.bind, Except.bind, Pure.pure, Except.pure, after, b, r, q, i]
        have hi : boolInt neg + (k : Int) - 2 = boolInt neg + ((k - 2 : Nat) : Int) := by
          rw [Int.ofNat_sub hk]
          omega
        rw [hi]
      refine ⟨out, ?_, ?_⟩
      · rw [decimalRepeatSucc, step]
        exact hrun
      · rw [hstr, ← show k - 2 + 2 = k by omega, written_decimal_pair _ _ r rfl, hq, hhi, hlo]
        simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
        rw [Nat.add_sub_cancel]
    · have hcase : k = 0 ∨ k = 1 := by omega
      rcases hcase with rfl | rfl
      · have hstep : decimalTailPair (buf, x, boolInt neg + (0 : Nat)) =
            .ok (buf, x, boolInt neg + (0 : Nat)) := by
          unfold decimalTailPair
          dsimp only
          simp only [if_neg (by omega : ¬2 ≤ boolInt neg + (0 : Nat)), Pure.pure, Except.pure]
        rw [decimalRepeatFixed _ _ hstep]
        refine ⟨minusSign neg buf, ?_, ?_⟩
        · simp only [Bind.bind, Except.bind, Int.natCast_zero, Int.add_zero,
            Int.lt_irrefl, ite_false, Pure.pure, Except.pure]
        · have hb : buf.bytes = List.replicate (boolInt neg).toNat 0 ++ tail := by
            simpa only [Nat.add_zero] using hbuf
          simpa only [writtenDigits, List.append_nil] using NativeFormatWork.minusSign_prefix neg buf tail hb
      · let ch := 48 + (x.val % 10).toNat
        have hch : ch < 256 := by dsimp only [ch]; omega
        have hh : (x.val % 10).toNat < 10 := by omega
        cases neg with
        | false =>
          have hstep : decimalTailPair (buf, x, 1) = .ok (buf, x, 1) := rfl
          simp only [boolInt, Bool.false_eq_true, ite_false, Int.zero_add, Int.natCast_one]
          rw [decimalRepeatFixed _ _ hstep]
          refine ⟨store buf 1 ch, ?_, ?_⟩
          · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, minusSign,
              Bool.false_eq_true, ite_false, show (1 : Int) > 0 by decide, ite_true,
              ch, Nat.mod_eq_of_lt (by omega : (x.val % 10).toNat < 256)]
          · have h := store_at_append buf [] 0 tail ch (by simpa [boolInt] using hbuf) hch
            simpa [writtenDigits, asciiDigit, hh, ch] using h
        | true =>
          let r := (x.val % 100).toNat
          have hz : x.val / 100 = 0 := by change x.val < 10 at hcount; omega
          have hr : r = (x.val % 10).toNat := by
            change x.val < 10 at hcount
            dsimp only [r]
            rw [Int.emod_eq_of_lt hx (by omega), Int.emod_eq_of_lt hx hcount]
          obtain ⟨v, hv, hhi, hlo⟩ := append_decimal_pair r (by omega)
          let b := readTable buf (r + 1) 100
          let after := store (store b 2 (v / 256 % 256)) 1 (v % 256)
          have hstep : decimalTailPair (buf, x, 2) =
              .ok (after, JuliaLean.base.int.lit .u64 0, 0) := by
            unfold decimalTailPair
            simp only [after, b, r, hv, hz, show (2 : Int) ≥ 2 by decide,
              ite_true, Bind.bind, Except.bind, Pure.pure, Except.pure]
            rfl
          have hfixed : decimalTailPair (after, JuliaLean.base.int.lit .u64 0, 0) =
              .ok (after, JuliaLean.base.int.lit .u64 0, 0) := rfl
          have hab : after.bytes = 48 :: ch :: tail := by
            have hb : b.bytes = [] ++ 0 :: 0 :: tail := by
              change buf.bytes = _
              simpa [boolInt] using hbuf
            have h := store_decimal_pair b [] tail 0 0 v 2 hb rfl
            unfold after
            rw [hhi, hlo, hr, Nat.div_eq_of_lt hh, Nat.mod_eq_of_lt hh] at h ⊢
            simpa only [asciiDigit, hh, show (0 : Nat) < 10 by decide, ite_true,
              Nat.add_zero, List.nil_append, ch, after, show (2 : Int) - 1 = 1 from rfl] using h
          simp only [boolInt, ite_true, show (1 : Int) + (1 : Nat) = 2 from rfl]
          rw [decimalRepeatSucc, hstep]
          simp only [Bind.bind, Except.bind]
          rw [decimalRepeatFixed _ _ hfixed]
          refine ⟨minusSign true after, ?_, ?_⟩
          · rfl
          · have h := store_at_append after [] 48 (ch :: tail) 45 hab (by decide)
            simpa [minusSign, writtenDigits, asciiDigit, hh, ch] using h

private def decimalChunkPair (i : Int) (s : Buffer × Nat) (j : Nat) : Jl (Buffer × Nat) := do
  let r := s.2 % 100
  let v ← decimalPair r
  let b := readTable s.1 (r + 1) 100
  let p := i - 2 * (j : Int)
  pure (store (store b p (v / 256 % 256)) (p - 1) (v % 256), s.2 / 100)

open FormatWork HexFormatWork in
private theorem decimalChunkPairs_written (fuel : Nat) (i : Int) (pre : Nat) (j r : Nat)
    (buf : Buffer) (tail : List Nat)
    (hi : i - 2 * (j : Int) = (pre : Int) + 2 * (fuel : Int))
    (hb : buf.bytes = List.replicate (pre + 2 * fuel) 0 ++ tail) :
    ∃ out, (List.range fuel).foldlM
      (fun s k => decimalChunkPair i s (j + k)) (buf, r) = .ok (out, r / (100 : Nat) ^ fuel) ∧
      out.bytes = List.replicate pre 0 ++ writtenDigits 10 false (2 * fuel) (r : Int) ++ tail := by
  induction fuel generalizing j r buf tail with
  | zero =>
    refine ⟨buf, by simp [Pure.pure, Except.pure], ?_⟩
    simpa only [Nat.mul_zero, Nat.add_zero, writtenDigits, List.append_nil] using hb
  | succ fuel ih =>
    let d := r % 100
    obtain ⟨v, hv, hhi, hlo⟩ := append_decimal_pair d (Nat.mod_lt _ (by decide))
    let p := i - 2 * (j : Int)
    let b := readTable buf (d + 1) 100
    let after := store (store b p (v / 256 % 256)) (p - 1) (v % 256)
    let zeros := List.replicate (pre + 2 * fuel) 0
    have hbp : b.bytes = zeros ++ 0 :: 0 :: tail := by
      change buf.bytes = _
      rw [hb, show pre + 2 * (fuel + 1) = (pre + 2 * fuel) + 2 by omega, ← List.replicate_append_replicate]
      simp only [zeros, List.append_assoc]
      rfl
    have hp : p = (zeros.length : Int) + 2 := by
      simp only [zeros, List.length_replicate, Int.natCast_add, Int.natCast_mul]
      dsimp only [p] at *
      omega
    have hafter := store_decimal_pair b zeros tail 0 0 v p hbp hp
    obtain ⟨out, hout, hstr⟩ := ih (j + 1) (r / 100) after
      ((v % 256) :: (v / 256 % 256) :: tail) (by omega) hafter
    have hs : decimalChunkPair i (buf, r) j = .ok (after, r / 100) := by
      change (do
        let v ← decimalPair d
        pure (store (store b p (v / 256 % 256)) (p - 1) (v % 256), r / 100)) =
        Except.ok (after, r / 100)
      rw [hv]
      rfl
    refine ⟨out, ?_, ?_⟩
    · rw [List.range_succ_eq_map, List.foldlM_cons, Nat.add_zero, hs]
      simp only [List.foldlM_map, Bind.bind, Except.bind]
      have hn : r / 100 / 100 ^ fuel = r / 100 ^ (fuel + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      have hadd (k : Nat) : j + k.succ = j + 1 + k := by omega
      rw [← hn]
      have he : (fun (s : Buffer × Nat) (k : Nat) => decimalChunkPair i s (j + k.succ)) =
          (fun s k => decimalChunkPair i s (j + 1 + k)) := by
        funext s k
        rw [hadd]
      rw [he]
      exact hout
    · rw [hstr, show 2 * (fuel + 1) = 2 * fuel + 2 by omega, written_decimal_pair _ _ d (by
        dsimp only [d]; rw [Int.toNat_emod (Int.natCast_nonneg _) (by decide)]; rfl),
        Int.natCast_ediv, hhi, hlo]
      simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append,
        show ((100 : Nat) : Int) = 100 from rfl]

open FormatWork HexFormatWork in
private theorem decimalChunk_written (n : Nat) (r : Nat) (buf : Buffer) (tail : List Nat)
    (hr : r < 1000000000) (hb : buf.bytes = List.replicate (n + 9) 0 ++ tail) :
    ∃ out, (do
      let (b, v) ← (List.range 4).foldlM (decimalChunkPair (n + 9 : Nat)) (buf, r % 2 ^ 32)
      pure (store b ((n + 9 : Nat) - (8 : Int)) (48 + v % 256))) = .ok out ∧
      out.bytes = List.replicate n 0 ++ writtenDigits 10 false 9 (r : Int) ++ tail := by
  have hcast : ((n + 9 : Nat) : Int) - 8 = (n : Int) + 1 := by
    simp only [Int.natCast_add]
    omega
  obtain ⟨b, hrun, hbytes⟩ := decimalChunkPairs_written 4 (n + 9 : Nat) (n + 1) 0 r buf tail
    (by simp only [Int.natCast_add]; omega) (by simpa only [Nat.add_assoc] using hb)
  have hstep : (List.range 4).foldlM (decimalChunkPair (n + 9 : Nat)) (buf, r % 2 ^ 32) =
      .ok (b, r / (100 : Nat) ^ 4) := by
    rw [Nat.mod_eq_of_lt (show r < 2 ^ 32 by omega)]
    simpa only [Nat.zero_add] using hrun
  let z := r / (100 : Nat) ^ 4
  have hz : z < 10 := by dsimp only [z]; omega
  let ch := 48 + z
  refine ⟨store b ((n : Int) + 1) ch, ?_, ?_⟩
  · rw [hstep]
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hcast, ch,
      show r / (100 : Nat) ^ 4 % 256 = z from Nat.mod_eq_of_lt (show z < 256 by omega)]
  · have hw : b.bytes = List.replicate n 0 ++ 0 :: (writtenDigits 10 false 8 (r : Int) ++ tail) := by
      simpa only [List.replicate_succ', List.append_assoc, List.singleton_append,
        List.cons_append, List.nil_append, show 2 * 4 = (8 : Nat) from rfl] using hbytes
    have hs := store_at_append b (List.replicate n 0) 0 _ ch hw (by dsimp only [ch]; omega)
    rw [show 9 = 1 + 8 by decide, written_decimal_split]
    have hd : (r : Int) / (10 : Int) ^ 8 = (z : Int) := by
      dsimp only [z]
      rw [Int.natCast_ediv]
      rfl
    rw [hd]
    have hm : ((z : Int) % 10).toNat = z := by omega
    have hone : writtenDigits 10 false 1 (z : Int) = [ch] := by
      simp only [writtenDigits, List.nil_append, asciiDigit, hm, hz, ite_true, ch]
    rw [hone]
    simpa only [List.length_replicate, List.append_assoc, List.singleton_append, List.cons_append,
      List.nil_append] using hs

private def decimalWideStep {U : Type} (value : U → Int) (divrem : U → Nat → Jl (U × Nat))
    (s : Buffer × U × Int) : Jl (Buffer × U × Int) := do
  let (b, x, i) := s
  if i > 9 ∧ value x > IntTy.max .u64 then
    let (q, r) ← divrem x 1000000000
    let (b, z) ← (List.range 4).foldlM (decimalChunkPair i) (b, r % 2 ^ 32)
    pure (store b (i - 8) (48 + z % 256), q, i - 9)
  else pure s

private def decimalFinish (neg : Bool) (b : Buffer) (x : JInt .u64) (i : Int) : Jl Buffer := do
  let (b, y, i) ← repeatM (i.toNat / 2 + 1) decimalTailPair (b, x, i)
  pure (minusSign neg (if i > boolInt neg then store b i (48 + (y.val % 10).toNat % 256) else b))

open FormatWork in
private theorem decimalWritten {U : Type} (value : U → Int) (divrem : U → Nat → Jl (U × Nat))
    (toUInt : U → JInt .u64)
    (hdiv : ∀ x, 0 ≤ value x → ∃ q,
      divrem x 1000000000 = .ok (q, (value x % 1000000000).toNat) ∧ value q = value x / 1000000000)
    (hcast : ∀ x, 0 ≤ value x → value x ≤ IntTy.max .u64 → (toUInt x).val = value x)
    (neg : Bool) (fuel k : Nat) (x : U) (buf : Buffer) (tail : List Nat)
    (hb : buf.bytes = List.replicate ((boolInt neg).toNat + k) 0 ++ tail)
    (hx : 0 ≤ value x) (hsize : value x < (10 : Int) ^ k) (hf : k / 9 + 1 ≤ fuel) :
    ∃ out, (do
      let (b, y, i) ← repeatM fuel (decimalWideStep value divrem) (buf, x, boolInt neg + k)
      decimalFinish neg b (toUInt y) i) = .ok out ∧
      out.bytes = (if neg then [45] else []) ++ writtenDigits 10 false k (value x) ++ tail := by
  induction fuel generalizing k x buf tail with
  | zero => omega
  | succ fuel ih =>
    let i := boolInt neg + (k : Int)
    have hs : 0 ≤ boolInt neg ∧ boolInt neg ≤ 1 := by cases neg <;> decide
    have hsmall : k ≤ 9 → value x ≤ IntTy.max .u64 := by
      intro h
      have hpow := decimalPowMonotone h
      have huge : (10 : Int) ^ 9 ≤ IntTy.max .u64 := by decide
      omega
    by_cases h : i > 9 ∧ value x > IntTy.max .u64
    · have hk : 9 ≤ k := by by_cases hz : k ≤ 9 <;> have := hsmall <;> omega
      let pre := (boolInt neg).toNat + (k - 9)
      let r := (value x % 1000000000).toNat
      have hr : r < 1000000000 := by
        have := Int.emod_lt_of_pos (value x) (by decide : (0 : Int) < 1000000000)
        dsimp only [r]; omega
      obtain ⟨q, hd, hq⟩ := hdiv x hx
      have hspan : pre + 9 = (boolInt neg).toNat + k := by dsimp only [pre]; omega
      obtain ⟨after, hwrite, hbytes⟩ := decimalChunk_written pre r buf tail hr (by rwa [hspan])
      have hindex : ((pre + 9 : Nat) : Int) = i := by
        rw [hspan, Int.natCast_add, Int.toNat_of_nonneg hs.1]
      have hnext : i - 9 = boolInt neg + ((k - 9 : Nat) : Int) := by
        dsimp only [i]; rw [Int.ofNat_sub hk]; omega
      have hstep : decimalWideStep value divrem (buf, x, i) =
          .ok (after, q, boolInt neg + ((k - 9 : Nat) : Int)) := by
        unfold decimalWideStep
        dsimp only
        rw [if_pos h, hd]
        simp only [Bind.bind, Except.bind]
        rw [hindex] at hwrite
        generalize he : (List.range 4).foldlM (decimalChunkPair i) (buf, r % 2 ^ 32) = result at hwrite ⊢
        cases result with
        | error e => cases hwrite
        | ok payload =>
          have hb := Except.ok.inj hwrite
          rw [hnext]
          exact congrArg (fun b => Except.ok (b, q, boolInt neg + ((k - 9 : Nat) : Int))) hb
      have hq0 : 0 ≤ value q := hq.symm ▸ Int.ediv_nonneg hx (by decide)
      have hqsize : value q < (10 : Int) ^ (k - 9) := by
        rw [hq, Int.ediv_lt_iff_lt_mul (by decide : (0 : Int) < 1000000000),
          ← show (10 : Int) ^ 9 = 1000000000 from rfl, ← Int.pow_add, Nat.sub_add_cancel hk]
        exact hsize
      obtain ⟨out, hrun, hstr⟩ := ih (k - 9) q after (writtenDigits 10 false 9 (r : Int) ++ tail)
        (by simpa only [pre, List.append_assoc] using hbytes) hq0 hqsize (by omega)
      refine ⟨out, ?_, ?_⟩
      · change (do
          let (b, y, i) ← repeatM (fuel + 1) (decimalWideStep value divrem) (buf, x, i)
          decimalFinish neg b (toUInt y) i) = _
        rw [decimalRepeatSucc, hstep]
        exact hrun
      · rw [hstr, ← show k - 9 + 9 = k by omega, written_decimal_split, hq]
        have hr' : (r : Int) = value x % 1000000000 :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
        simp only [hr', show (1000000000 : Int) = 10 ^ 9 from rfl, written_decimal_mod, List.append_assoc]
        rw [Nat.add_sub_cancel]
    · have hfit : value x ≤ IntTy.max .u64 := by
        by_cases hk : k ≤ 9
        · exact hsmall hk
        · dsimp only [i] at h; omega
      have hstep : decimalWideStep value divrem (buf, x, i) = .ok (buf, x, i) := if_neg h
      rw [decimalRepeatFixed _ _ hstep]
      have hval := hcast x hx hfit
      have hnat : k ≤ i.toNat := by dsimp only [i]; omega
      obtain ⟨out, hrun, hstr⟩ := decimalTail_written (i.toNat / 2 + 1) neg k (toUInt x) buf tail
        hb (by rw [hval]; exact hsize) (by omega)
      exact ⟨out, hrun, by rwa [hval] at hstr⟩

open FormatWork in
theorem decimalNumeral_of_count {U : Type} (value : U → Int) (divrem : U → Nat → Jl (U × Nat))
    (digits : U → JInt64 → Jl JInt64) (toUInt : U → JInt .u64)
    (x : U) (pad count : JInt64) (neg : Bool)
    (hx : 0 ≤ value x) (hneg : neg = false ∨ 0 < value x)
    (hc : DigitCount (value x) 10 pad.val count.val)
    (hcap : count.val ≤ max pad.val 137438953408)
    (hcount : digits x pad = .ok count)
    (hdiv : ∀ x, 0 ≤ value x → ∃ q,
      divrem x 1000000000 = .ok (q, (value x % 1000000000).toNat) ∧ value q = value x / 1000000000)
    (hcast : ∀ x, 0 ≤ value x → value x ≤ IntTy.max .u64 → (toUInt x).val = value x) :
    FormattingWriterResult (dec value divrem digits toUInt x pad neg)
      (if neg then -value x else value x) 10 pad.val neg := by
  unfold FormattingWriterResult
  have hp : pad.val ≤ count.val := hc.2.1
  have hpad : pad.val ≤ 9223372036854775807 := pad.property.2
  have hct : 0 ≤ count.val := hc.1
  let n := boolInt neg + count.val
  by_cases h : neg = true ∧ pad.val = IntTy.max .i64
  · rw [if_pos h]
    have he : count.val = 9223372036854775807 := by
      have hlo := h.2
      change pad.val = 9223372036854775807 at hlo
      have hhi : count.val ≤ 9223372036854775807 := count.property.2
      omega
    have hw : wrapInt .i64 n = -9223372036854775808 := by dsimp only [n]; rw [h.1, he]; decide
    change wrapInt .i64 (boolInt neg + count.val) = _ at hw
    unfold dec
    simp only [hcount, Bind.bind, Except.bind, hw,
      newBuffer_negative (-9223372036854775808) (by decide), inexactError]
  · rw [if_neg h]
    have hs : 0 ≤ boolInt neg ∧ boolInt neg ≤ 1 := by cases neg <;> decide
    have hn : 0 ≤ n := by dsimp only [n]; omega
    have hi : n ≤ 9223372036854775807 := by
      cases hsign : neg
      · simp only [n, boolInt, hsign, Bool.false_eq_true, ite_false, Int.zero_add]
        exact count.property.2
      · have hpad' : pad.val < 9223372036854775807 := by
          have he : pad.val ≠ 9223372036854775807 := fun he => h ⟨hsign, he⟩
          omega
        simp only [n, boolInt, hsign, ite_true]
        omega
    have hw : wrapInt .i64 n = n := wrapInt_of_inRange _ _ ⟨by change -9223372036854775808 ≤ n; omega, hi⟩
    let b : Buffer := ⟨List.replicate n.toNat 0, [], []⟩
    have hb : newBuffer n = .ok b := newBuffer_nonnegative n hn (by change n ≤ 18446744073709551615; omega)
    let k := count.val.toNat
    have hindex : boolInt neg + (k : Int) = n := by
      dsimp only [k, n]
      rw [Int.toNat_of_nonneg hct]
    have hnsize : n.toNat = (boolInt neg).toNat + k := by dsimp only [k, n]; omega
    have hbuf : b.bytes = List.replicate ((boolInt neg).toNat + k) 0 ++ [] := by
      simp only [b, hnsize, List.append_nil]
    have hsize : value x < (10 : Int) ^ k := by
      by_cases hz : value x = 0
      · rw [hz]; exact Int.pow_pos (by decide)
      · have h := hc.2.2
        rw [if_pos (by decide : (0 : Int) < 10)] at h
        simpa only [k, Int.natAbs_of_nonneg hx] using (h.2 hz).2.1
    obtain ⟨out, hout, hstr⟩ := decimalWritten value divrem toUInt hdiv hcast neg
      (n.toNat / 9 + 1) k x b [] hbuf hx hsize (by omega)
    refine ⟨out, ?_, ?_⟩
    · unfold dec
      change wrapInt .i64 (boolInt neg + count.val) = n at hw
      simp only [hcount, Bind.bind, Except.bind, hw, hb]
      rw [hindex] at hout
      exact hout
    · rw [hstr, List.append_nil]
      exact writtenDigits_representation 10 (value x) pad.val count.val neg
        (by decide) (by decide) hx hneg hc

open JuliaLean.Proofs.base.int (lit_of_fits) in
open PositiveCountWork (native_of_positive_count pad_count) in
theorem nativeDecimal_positive {t : IntTy} (x : JInt t) (pad : JInt64) (neg : Bool)
    (ht : t.signed = false) (hneg : neg = false ∨ 0 < x.val) :
    FormattingWriterResult (formatDec digitCallees x pad neg)
      (if neg then -x.val else x.val) 10 pad.val neg := by
  have hx := JuliaLean.Proofs.base.int.nonneg_of_unsigned ht x
  obtain ⟨raw, hraw, hs⟩ := DefaultDecimalGeneric_proven.1 t x
  let B := JuliaLean.base.int.lit .i64 10
  change ndigitsPositiveBits x B = .ok raw at hraw
  obtain ⟨hrun, hc⟩ := native_of_positive_count digitCallees x B pad raw (by decide) hraw hs
  let count := JuliaLean.base.int.lit .i64 (max pad.val raw.val)
  have hv : count.val = max pad.val raw.val :=
    lit_of_fits ⟨Int.le_trans (by decide) (Int.le_trans hs.1 (Int.le_max_right _ _)),
      Int.max_le.mpr ⟨pad.property.2, raw.property.2⟩⟩
  have hc' : DigitCount x.val 10 pad.val count.val := by rw [hv]; exact hc
  have hcap : count.val ≤ max pad.val 137438953408 :=
    Int.le_trans (nativeCount_bound x 10 pad count (by decide) hc') (by omega)
  unfold formatDec
  apply decimalNumeral_of_count _ _ _ _ _ _ count neg hx hneg hc' hcap
  · simp only [hrun, B, Bind.bind, Except.bind, Pure.pure, Except.pure, count]
  · intro y _
    exact unsignedDivrem_eq y 1000000000 (by decide) ht
  · intro y hy hymax
    rw [JuliaLean.Proofs.base.int.remT_val]
    exact wrapInt_of_inRange _ _ ⟨hy, hymax⟩

open approvedLayer3.Concrete (bigDec bigDivrem bigNdigits bigZero bigPositive) in
open JuliaLean.Proofs.base.int (lit_of_fits) in
open PositiveCountWork (pad_count) in
theorem bigDecimal_positive (decimal : Int → Jl JInt64) (x : Int) (pad : JInt64) (neg : Bool)
    (hrep : BigIntRepresentable x) (hx : 0 ≤ x) (hneg : neg = false ∨ 0 < x) :
    FormattingWriterResult (bigDec decimal x pad neg) (if neg then -x else x) 10 pad.val neg := by
  obtain ⟨raw, hraw, hs⟩ := DefaultDecimalGeneric_proven.2 decimal x hrep
  change bigPositive decimal x 10 = .ok raw at hraw
  let count := JuliaLean.base.int.lit .i64 (max pad.val raw.val)
  have hv : count.val = max pad.val raw.val :=
    lit_of_fits ⟨Int.le_trans (by decide) (Int.le_trans hs.1 (Int.le_max_right _ _)),
      Int.max_le.mpr ⟨pad.property.2, raw.property.2⟩⟩
  have hc : DigitCount x 10 pad.val count.val := by
    rw [hv]
    exact pad_count (by decide) hs pad.val
  unfold bigDec
  apply decimalNumeral_of_count id _ _ _ _ _ count neg hx hneg hc
    (bigPositiveCount_bound x 10 pad count hrep (by decide) hx hc)
  · simp only [bigNdigits, ndigits, bigZero, ndigitsZero, id,
      show ¬ (10 : Int) < -1 by decide, show (10 : Int) > 1 by decide, ite_false, ite_true,
      hraw, Bind.bind, Except.bind, Pure.pure, Except.pure, count, Except.map] <;> rfl
  · intro y hy
    change 0 ≤ y at hy
    refine ⟨y / 1000000000, ?_, rfl⟩
    change (if (1000000000 : Int) = 0 then Except.error JlError.divideError else
      Except.ok (y.tdiv 1000000000, y.tmod 1000000000)).map
        (fun qr => (qr.1, qr.2.toNat)) = _
    simp only [show (1000000000 : Int) ≠ 0 by decide, ite_false, Except.map,
      Int.tdiv_eq_ediv_of_nonneg hy, Int.tmod_eq_emod_of_nonneg hy, id]
  · intro y hy hymax
    exact lit_of_fits ⟨hy, hymax⟩

end JuliaLean.Proofs.base.intfuncs.holdRestated
