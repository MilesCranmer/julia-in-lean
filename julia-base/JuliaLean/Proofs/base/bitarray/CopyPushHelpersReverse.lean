import JuliaLean.Proofs.base.bitarray.CopyProof
import JuliaLean.Proofs.base.bitarray.copyto_vcat

namespace JuliaLean.Proofs.base.bitarray.CopyPushHelpersReverse

open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.int
open _root_.JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4
open _root_.JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1
open _root_.JuliaLean.BitArrays.CopySpec (rtolBlock rtolWrite ltorFirst rtolBlock_spec rtolLoop_spec)

set_option maxRecDepth 8192

private abbrev Word := BitVec 64
private abbrev juliaWord (x : Word) : U64 := toJInt .u64 x

private abbrev pureWord (x : U64) : Word := fromJInt x

private theorem wordPattern (x : Word) : pattern (juliaWord x) = x.toNat :=
  pattern_toJInt .u64 x

private theorem wordBit (x : Word) (i : Nat) : packedBit (juliaWord x) i = x.getLsbD i :=
  packedBit_toJInt x i

private theorem unpack (x : Word) : fromJInt (juliaWord x) = x :=
  BitVec.eq_of_toNat_eq ((pattern_fromJInt _).symm.trans (wordPattern x))

private theorem andWord (x y : Word) : and_int (juliaWord x) (juliaWord y) = juliaWord (x &&& y) := by
  simp only [and_int, unpack, JuliaLean.C.jlAndInt] <;> rfl

private theorem orWord (x y : Word) : or_int (juliaWord x) (juliaWord y) = juliaWord (x ||| y) := by
  simp only [or_int, unpack, JuliaLean.C.jlOrInt] <;> rfl

private theorem notWord (x : Word) : not_int (juliaWord x) = juliaWord (~~~x) := by
  simp only [not_int, unpack, JuliaLean.C.jlNotInt] <;> rfl

private theorem maxWord : u64Max = juliaWord JuliaLean.BitArrays.msk64 := by decide

private theorem countPattern (k : Nat) (hk : k ≤ 64) : pattern (int k) = k := by
  have value := packedInt_val k (by omega)
  rw [pattern_of_nonneg _ (by rw [value]; omega), value, Int.toNat_natCast]

private theorem leftWord (x : Word) (k : Nat) (hk : k ≤ 64) :
    shl_int (juliaWord x) (int k) = juliaWord (x <<< k) := by
  apply Subtype.ext
  rw [val_eq_wrap_pattern (shl_int (juliaWord x) (int k)), val_eq_wrap_pattern (juliaWord (x <<< k)),
    pattern_shl_int, wordPattern, countPattern _ hk, wordPattern,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] <;> rfl

private theorem rightWord (x : Word) (k : Nat) (hk : k ≤ 64) :
    lshr_int (juliaWord x) (int k) = juliaWord (x >>> k) := by
  apply Subtype.ext
  rw [val_eq_wrap_pattern (lshr_int (juliaWord x) (int k)), val_eq_wrap_pattern (juliaWord (x >>> k)),
    pattern_lshr_int, wordPattern, countPattern _ hk, wordPattern,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem nativeSum (a b : Nat) : int a + int b = int (a + b : Nat) := by
  rw [packedInt_add, Int.natCast_add]

private theorem nativeDiff (a b : Nat) (hle : b ≤ a) : int a - int b = int (a - b : Nat) := by
  rw [dequeIntSub, Int.natCast_sub hle]

private theorem nativeLt (a b : Nat) (ha : a ≤ 9223372036854775807) (hb : b ≤ 9223372036854775807) :
    int a < int b ↔ a < b := by
  change (int a).val < (int b).val ↔ a < b
  rw [packedInt_val a ha, packedInt_val b hb, Int.ofNat_lt]

private theorem nativeZero (x : Nat) (h : x ≤ 9223372036854775807) :
    ((int x == int 0) = true) ↔ x = 0 := by
  rw [beq_iff_eq]
  constructor
  · intro he
    have value : (int x).val = (int 0).val := congrArg Subtype.val he
    rw [packedInt_val x h] at value
    change (x : Int) = 0 at value
    omega
  · intro he
    subst x
    rfl

private theorem gather (heap : List Word → State) (chunks : Nat) (ws : List Word)
    (first last lane : Nat) (mask : Word) (range : first ≤ last) (bound : last < ws.length)
    (fit : last + 1 ≤ 9223372036854775807) (small : lane < 64)
    (read : ∀ j, j < ws.length → (mutableGet chunks (int (j + 1 : Nat))).run (heap ws) =
      (.ok (juliaWord (ws.getD j 0)), heap ws)) :
    (glueSrcBitChunks chunks (int (first + 1 : Nat)) (int (last + 1 : Nat))
      (juliaWord mask) (int lane)).run (heap ws) =
      (.ok (juliaWord (JuliaLean.BitArrays.glue ws (first + 1) (last + 1) mask lane)), heap ws) := by
  have low := read first (by omega)
  have test : int (last + 1 : Nat) > int (first + 1 : Nat) ∧ int lane > int 0 ↔
      last + 1 > first + 1 ∧ lane > 0 := by
    change int (first + 1 : Nat) < int (last + 1 : Nat) ∧
      int (0 : Nat) < int lane ↔ first + 1 < last + 1 ∧ 0 < lane
    rw [nativeLt (first + 1) (last + 1) (by omega) fit, nativeLt 0 lane (by decide) (by omega)]
  have step : int (first + 1 : Nat) + int 1 = int (first + 1 + 1 : Nat) := nativeSum _ 1
  have rest : int 64 - int lane = int (64 - lane : Nat) := nativeDiff 64 lane (by omega)
  by_cases next : last + 1 > first + 1 ∧ lane > 0
  · have high := read (first + 1) (by omega)
    simp only [glueSrcBitChunks, JuliaLean.BitArrays.glue, JuliaLean.BitArrays.cget,
      Nat.add_sub_cancel, shape_run_bind, shape_run_pure, low, test, next, and_self, ite_true, step, high, rest,
      andWord, orWord, notWord, fun w => leftWord w (64 - lane) (by omega),
      fun w => rightWord w lane (by omega)] <;> rfl
  · simp only [glueSrcBitChunks, JuliaLean.BitArrays.glue, JuliaLean.BitArrays.cget,
      Nat.add_sub_cancel, shape_run_bind, shape_run_pure, low, test, next, ite_false,
      andWord, fun w => rightWord w lane (by omega)] <;> rfl

private theorem block_run (heap : List Word → State) (chunks : Nat) (ws : List Word)
    (d s n : Nat) (positive : 0 < n) (width : n ≤ 64)
    (dLimit : d + n ≤ 9223372036854775807) (sLimit : s + n ≤ 9223372036854775807)
    (dExtent : d + n ≤ 64 * ws.length) (sExtent : s + n ≤ 64 * ws.length)
    (read : ∀ us j, us.length = ws.length → j < ws.length →
      (mutableGet chunks (int (j + 1 : Nat))).run (heap us) = (.ok (juliaWord (us.getD j 0)), heap us))
    (write : ∀ us j w, us.length = ws.length → j < ws.length →
      (mutableSet chunks (juliaWord w) (int (j + 1 : Nat))).run (heap us) = (.ok (), heap (us.set j w))) :
    (frontCopyBlock chunks (int (d + 1 : Nat)) (int (s + 1 : Nat)) (int n)).run (heap ws) =
      (.ok (), heap (rtolBlock ws (d + 1) (s + 1) n)) := by
  let d0 := d / 64
  let d1 := (d + n - 1) / 64
  let s0 := s / 64
  let s1 := (s + n - 1) / 64
  let ld := d % 64
  let lde := (d + n - 1) % 64
  let ls := s % 64
  let lse := (s + n - 1) % 64
  have hd := scalar_chunks_nat d (by omega)
  have hs := scalar_chunks_nat s (by omega)
  have endD : int (d + 1 : Nat) + int n - int 1 = int ((d + n - 1) + 1 : Nat) := by
    rw [nativeSum, show int (d + 1 + n : Nat) - int 1 = int (d + 1 + n - 1 : Nat)
      from nativeDiff (d + 1 + n) 1 (by omega)]
    exact congrArg (fun k : Nat => int k) (by omega)
  have endS : int (s + 1 : Nat) + int n - int 1 = int ((s + n - 1) + 1 : Nat) := by
    rw [nativeSum, show int (s + 1 + n : Nat) - int 1 = int (s + 1 + n - 1 : Nat)
      from nativeDiff (s + 1 + n) 1 (by omega)]
    exact congrArg (fun k : Nat => int k) (by omega)
  have hde := scalar_chunks_nat (d + n - 1) (by omega)
  have hse := scalar_chunks_nat (s + n - 1) (by omega)
  change getChunksId (int (d + 1 : Nat)) = (int (d0 + 1 : Nat), int ld) at hd
  change getChunksId (int (s + 1 : Nat)) = (int (s0 + 1 : Nat), int ls) at hs
  change getChunksId (int ((d + n - 1) + 1 : Nat)) = (int (d1 + 1 : Nat), int lde) at hde
  change getChunksId (int ((s + n - 1) + 1 : Nat)) = (int (s1 + 1 : Nat), int lse) at hse
  have hdOrder : d0 ≤ d1 := by dsimp only [d0, d1]; omega
  have hsOrder : s0 ≤ s1 := by dsimp only [s0, s1]; omega
  have hdst : d1 < ws.length := by dsimp only [d1]; omega
  have hsrc : s1 < ws.length := by dsimp only [s1]; omega
  have hdLane : ld < 64 := Nat.mod_lt _ (by decide)
  have hsLane : ls < 64 := Nat.mod_lt _ (by decide)
  have hdEnd : lde + 1 ≤ 64 := by dsimp only [lde]; omega
  have hsEnd : lse + 1 ≤ 64 := by dsimp only [lse]; omega
  have testD : (int (d1 + 1 : Nat) - int (d0 + 1 : Nat) == int 0) = true ↔ d1 + 1 - (d0 + 1) = 0 := by
    rw [nativeDiff _ _ (by omega), nativeZero _ (by dsimp only [d1]; omega)]
  have testS : (int (s1 + 1 : Nat) - int (s0 + 1 : Nat) == int 0) = true ↔ s1 + 1 - (s0 + 1) = 0 := by
    rw [nativeDiff _ _ (by omega), nativeZero _ (by dsimp only [s1]; omega)]
  have testOther : (int (d1 + 1 : Nat) - int (d0 + 1 : Nat) != int 0) = true ↔
      ¬ d1 + 1 - (d0 + 1) = 0 := by
    rw [bne_iff_ne]
    exact not_congr (by simpa only [beq_iff_eq] using testD)
  have incD : int lde + int 1 = int (lde + 1 : Nat) := nativeSum lde 1
  have incS : int lse + int 1 = int (lse + 1 : Nat) := nativeSum lse 1
  have remD : int 64 - int ld = int (64 - ld : Nat) := nativeDiff 64 ld (by omega)
  let u := JuliaLean.BitArrays.msk64
  let lo := ~~~(u <<< ld)
  let hi := u <<< (lde + 1)
  let dm := if d1 + 1 - (d0 + 1) = 0 then lo ||| hi else lo
  let sm := if s1 + 1 - (s0 + 1) = 0 then (u <<< ls) &&& ~~~(u <<< (lse + 1)) else u <<< ls
  let aligned := JuliaLean.BitArrays.glue ws (s0 + 1) (s1 + 1) sm ls
  let copied := aligned &&& ~~~(u <<< n)
  let first := (ws.getD d0 0 &&& dm) ||| ((copied <<< ld) &&& ~~~dm)
  let mid := ws.set d0 first
  let last := (mid.getD d1 0 &&& hi) ||| ((copied >>> (64 - ld)) &&& ~~~hi)
  have hg := gather heap chunks ws s0 s1 ls sm hsOrder hsrc (by dsimp only [s1]; omega) hsLane
    (fun j hj => read ws j rfl hj)
  have rd := read ws d0 rfl (by omega)
  have wr := write ws d0 first rfl (by omega)
  have midLen : mid.length = ws.length := List.length_set
  have rdLast := read mid d1 midLen hdst
  have wrLast := write mid d1 last midLen hdst
  have pureShape : rtolBlock ws (d + 1) (s + 1) n =
      if d1 + 1 - (d0 + 1) = 0 then mid else mid.set d1 last := by
    unfold rtolBlock rtolWrite ltorFirst JuliaLean.BitArrays.cset JuliaLean.BitArrays.cget
    rw [show d + 1 - 1 = d by omega, show s + 1 - 1 = s by omega,
      show d + 1 + n - 1 - 1 = d + n - 1 by omega, show s + 1 + n - 1 - 1 = s + n - 1 by omega]
    simp only [d0, d1, s0, s1, ld, lde, ls, lse, u, lo, hi, dm, sm, aligned, copied,
      first, mid, last, Nat.add_sub_cancel]
    split <;> simp_all
  rw [pureShape]
  simp only [frontCopyBlock, hd, hde, hs, hse, endD, endS, maxWord, testD, testS, testOther,
    incD, incS, remD,
    fun w => leftWord w ld (by omega), fun w => leftWord w ls (by omega),
    fun w => leftWord w (lde + 1) hdEnd, fun w => leftWord w (lse + 1) hsEnd,
    fun w => leftWord w n width, fun w => rightWord w (64 - ld) (by omega), andWord, orWord, notWord]
  by_cases dSame : d1 + 1 - (d0 + 1) = 0 <;> by_cases sSame : s1 + 1 - (s0 + 1) = 0 <;>
    simp only [dSame, sSame, ite_true, ite_false, not_true_eq_false, not_false_eq_true] at hg wr rdLast wrLast ⊢ <;>
    simp only [dm, sm, lo, hi, aligned, copied, first, mid, last, dSame, sSame, ite_true, ite_false] at hg wr rdLast wrLast ⊢ <;>
    simp only [shape_run_bind, shape_run_pure, hg, rd, wr, rdLast, wrLast,
      andWord, orWord, notWord, fun w => leftWord w ld (by omega),
      fun w => rightWord w (64 - ld) (by omega), u]

private theorem loop_run (heap : List Word → State) (chunks : Nat) (old : List Word)
    (d s n : Nat) (order : s < d) (limit : d + n ≤ 9223372036854775807)
    (extent : d + n ≤ 64 * old.length)
    (read : ∀ us j, us.length = old.length → j < old.length →
      (mutableGet chunks (int (j + 1 : Nat))).run (heap us) = (.ok (juliaWord (us.getD j 0)), heap us))
    (write : ∀ us j w, us.length = old.length → j < old.length →
      (mutableSet chunks (juliaWord w) (int (j + 1 : Nat))).run (heap us) = (.ok (), heap (us.set j w))) :
    ∀ fuel left (ws : List Word), left ≤ fuel → left ≤ n → ws.length = old.length →
      (frontCopyLoop chunks (int (d + 1 : Nat)) (int (s + 1 : Nat))
        (frontCopyRegisters (int (d + 1 : Nat)) (int (s + 1 : Nat)) (int left))).run (heap ws) =
        (.ok (frontCopyRegisters (int (d + 1 : Nat)) (int (s + 1 : Nat)) (int 0)),
          heap (JuliaLean.BitArrays.rtolLoop (d + 1) (s + 1) fuel left ws)) := by
  let pd := int (d + 1 : Nat)
  let ps := int (s + 1 : Nat)
  have done (ws : List Word) :
      (frontCopyLoop chunks pd ps (frontCopyRegisters pd ps (int 0))).run (heap ws) =
        (.ok (frontCopyRegisters pd ps (int 0)), heap ws) :=
    frontCopyLoopDone chunks pd ps _ _ (by change ¬ int 0 > int 0; decide)
  intro fuel
  induction fuel with
  | zero =>
    intro left ws h _ _
    have hz : left = 0 := by omega
    subst left
    exact done ws
  | succ fuel ih =>
    intro left ws h hleft length
    rw [JuliaLean.BitArrays.CopySpec.rtolLoop_succ]
    by_cases zero : left = 0
    · subst left
      change (frontCopyLoop chunks pd ps (frontCopyRegisters pd ps (int 0))).run (heap ws) = _
      simpa only [ite_true] using done ws
    · rw [if_neg zero]
      let m := min left 64
      let rest := left - m
      have hm : 0 < m := by dsimp only [m]; omega
      have hm64 : m ≤ 64 := Nat.min_le_right _ _
      have total : rest + m = left := Nat.sub_add_cancel (Nat.min_le_left _ _)
      let out := rtolBlock ws (d + 1 + rest) (s + 1 + rest) m
      have shape := rtolBlock_spec ws (d + 1 + rest) (s + 1 + rest) m (by omega)
        (by omega) (by omega) hm64 (by omega)
      have resultLength : out.length = old.length := shape.1.trans length
      have step := block_run heap chunks ws (d + rest) (s + rest) m hm hm64
        (by omega) (by omega) (by omega) (by omega)
        (fun us j eq inside => read us j (eq.trans length) (by omega))
        (fun us j w eq inside => write us j w (eq.trans length) (by omega))
      have dst : pd + int rest = int (d + rest + 1 : Nat) := by
        rw [show pd = int (d + 1 : Nat) from rfl, nativeSum]
        exact congrArg (fun k : Nat => int k) (by omega)
      have src : ps + int rest = int (s + rest + 1 : Nat) := by
        rw [show ps = int (s + 1 : Nat) from rfl, nativeSum]
        exact congrArg (fun k : Nat => int k) (by omega)
      have execute : (frontCopyBlock chunks (pd + int rest) (ps + int rest) (int m)).run (heap ws) =
        (.ok (), heap out) := by
        rw [dst, src]
        simpa only [out, show d + 1 + rest = d + rest + 1 by omega,
          show s + 1 + rest = s + rest + 1 by omega] using step
      have sub : int left - int m = int rest := nativeDiff _ _ (Nat.min_le_left _ _)
      have positive : int left > int 0 := (nativeLt 0 left (by decide) (by omega)).mpr (by omega)
      have tail := ih rest out (by omega) (by omega) resultLength
      change (frontCopyLoop chunks pd ps (frontCopyRegisters pd ps (int left))).run (heap ws) = _
      rw [frontCopyRegistersNative pd ps left (by omega)]
      exact frontCopyLoopYield chunks pd ps
        (int left, int m, int rest, ps + int rest, pd + int rest)
        (frontCopyRegisters pd ps (int 0)) (heap ws) (heap out) _
        positive execute (by simpa only [sub] using tail)

private theorem rightwardDispatch (chunks : Nat) (pd ps count : I64)
    (direction : pd > ps) (positive : (count == int 0) = false) :
    copyChunks chunks pd chunks ps count = copyChunksRtol chunks pd ps count := by
  have order : True ∧ pd > ps := ⟨trivial, direction⟩
  simp only [copyChunks, positive, Bool.false_eq_true, ite_false, dif_pos order]

/-- A descending in-place copy observes the original source bits even when the
two bit intervals overlap. The reader and writer describe an arbitrary window. -/
theorem copyChunks_rightward_words (heap : List Word → State) (chunks : Nat) (old : List Word)
    (d s n : Nat) (order : s < d) (positive : 0 < n)
    (limit : d + n ≤ 9223372036854775807) (extent : d + n ≤ 64 * old.length)
    (read : ∀ us j, us.length = old.length → j < old.length →
      (mutableGet chunks (int (j + 1 : Nat))).run (heap us) = (.ok (juliaWord (us.getD j 0)), heap us))
    (write : ∀ us j w, us.length = old.length → j < old.length →
      (mutableSet chunks (juliaWord w) (int (j + 1 : Nat))).run (heap us) = (.ok (), heap (us.set j w))) :
    ∃ out : List Word, out.length = old.length ∧
      (copyChunks chunks (int (d + 1 : Nat)) chunks (int (s + 1 : Nat)) (int n)).run (heap old) =
        (.ok (), heap out) ∧
      ∀ i, JuliaLean.BitArrays.bitOf out i =
        if d ≤ i ∧ i < d + n then JuliaLean.BitArrays.bitOf old (s + (i - d))
        else JuliaLean.BitArrays.bitOf old i := by
  let pd := int (d + 1 : Nat)
  let ps := int (s + 1 : Nat)
  let out := JuliaLean.BitArrays.rtolLoop (d + 1) (s + 1) n n old
  have bits := rtolLoop_spec (d + 1) (s + 1) n old (by omega) (by omega)
    (by rw [Nat.add_sub_cancel]; exact extent)
    n n old (by omega) (by omega) rfl (by intro i; rw [if_neg (by omega)])
  have rightward : pd > ps := (nativeLt _ _ (by omega) (by omega)).mpr (by omega)
  have notLess : ¬ pd < ps := fun h => Int.lt_asymm h rightward
  have distinct : (pd == ps) = false := beq_eq_false_iff_ne.mpr (fun eq => by
    rw [eq] at rightward
    exact Int.lt_irrefl _ rightward)
  refine ⟨out, bits.1, ?_, ?_⟩
  · have execute := frontCopyRtolFromLoop chunks pd ps (int n) (heap old) (heap out)
      (frontCopyRegisters pd ps (int 0)) distinct notLess
      (loop_run heap chunks old d s n order limit extent read write n n old (by omega) (by omega) rfl)
    change (copyChunks chunks pd chunks ps (int n)).run (heap old) = _
    rw [rightwardDispatch chunks pd ps (int n) rightward (fillPositiveLength n positive (by omega))]
    exact execute
  · intro i
    simpa only [Nat.add_sub_cancel, Nat.add_comm (i - d) s, out] using bits.2 i

theorem copyChunks_rightward_packed (heap : List U64 → State) (chunks : Nat) (old : List U64)
    (d s n : Nat) (order : s < d) (positive : 0 < n)
    (limit : d + n ≤ 9223372036854775807) (extent : d + n ≤ 64 * old.length)
    (read : ∀ us j, us.length = old.length → j < old.length →
      (mutableGet chunks (int (j + 1 : Nat))).run (heap us) = (.ok (us.getD j (u64 0)), heap us))
    (write : ∀ us j w, us.length = old.length → j < old.length →
      (mutableSet chunks w (int (j + 1 : Nat))).run (heap us) = (.ok (), heap (us.set j w))) :
    ∃ out : List U64, out.length = old.length ∧
      (copyChunks chunks (int (d + 1 : Nat)) chunks (int (s + 1 : Nat)) (int n)).run (heap old) =
        (.ok (), heap out) ∧
      ∀ i, packedBit (out.getD (i / 64) (u64 0)) (i % 64) =
        if d ≤ i ∧ i < d + n then
          packedBit (old.getD ((s + (i - d)) / 64) (u64 0)) ((s + (i - d)) % 64)
        else packedBit (old.getD (i / 64) (u64 0)) (i % 64) := by
  let ws : List Word := old.map pureWord
  let lift (us : List Word) := heap (us.map juliaWord)
  have original : ws.map juliaWord = old := by
    rw [show ws = old.map pureWord from rfl, List.map_map]
    exact (List.map_congr_left (g := id) (fun x _ => toJInt_fromJInt x)).trans (List.map_id _)
  have hl : ws.length = old.length := List.length_map _
  have getWord (us : List Word) (j : Nat) :
      (us.map juliaWord).getD j (u64 0) = juliaWord (us.getD j 0) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases us[j]? <;> rfl
  obtain ⟨out, len, run, bits⟩ := copyChunks_rightward_words lift chunks ws d s n order positive
    limit (by rw [hl]; exact extent)
    (fun us j hu hj => by
      simpa only [lift, getWord] using read (us.map juliaWord) j
        (by rw [List.length_map]; exact hu.trans hl) (hl ▸ hj))
    (fun us j w hu hj => by
      simpa only [lift, List.map_set] using write (us.map juliaWord) j (juliaWord w)
        (by rw [List.length_map]; exact hu.trans hl) (hl ▸ hj))
  refine ⟨out.map juliaWord, (List.length_map _).trans (len.trans hl), ?_, ?_⟩
  · simpa only [lift, original] using run
  · intro i
    simp only [← original, getWord, wordBit]
    exact bits i

end JuliaLean.Proofs.base.bitarray.CopyPushHelpersReverse
