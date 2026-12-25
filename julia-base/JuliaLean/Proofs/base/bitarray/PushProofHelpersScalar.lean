import JuliaLean.Proofs.base.bitarray.common.count
import JuliaLean.Proofs.base.bitarray.common.shift
import JuliaLean.Proofs.base.bitarray.common.reshape
import JuliaLean.Proofs.base.bitarray.ReasonableInput
import JuliaLean.Proofs.base.int
import JuliaLean.Proofs.base.array.common.copy

namespace JuliaLean.Proofs.base.bitarray.PushProofHelpersScalar

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray
open JuliaLean.Proofs.base.bitarray.Models1Group16
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group2
open JuliaLean.Proofs.base.array

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private theorem int_one_val : (int 1).val = 1 := rfl

private theorem shape_run_throw {α : Type} (e : Error) (s : Heap) :
    (throw e : BitMutationM α).run s = (.error e, s) := rfl

theorem packedBit_eq_decide (w : U64) (b : Nat) :
    packedBit w b = decide ((w.val.toNat / 2 ^ b) % 2 = 1) := by
  unfold packedBit
  rw [Nat.testBit_eq_decide_div_mod_eq]

theorem bitAt_of_some (s : Heap) {N : Nat} (B : BitArray N) (i : Nat) (w : U64)
    (h : (s.contents B.chunks)[i / 64]? = some (some w)) :
    Models1Group16.bitAt s B i = packedBit w (i % 64) := by
  unfold Models1Group16.bitAt
  rw [h]
  simp only [Option.getD_some, packedBit_eq_decide]

theorem u64_lt_pow_iff (w : U64) (r : Nat) (hr : r < 64) :
    w.val.toNat < 2 ^ r ↔ ∀ b, r ≤ b → b < 64 → packedBit w b = false := by
  constructor
  · intro hlt b hrb _
    unfold packedBit
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hp : 2 ^ r ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hrb
    have hdiv : w.val.toNat / 2 ^ b = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt hp)
    rw [hdiv]; decide
  · intro hzero
    have hpowPos : 0 < 2 ^ r := Nat.two_pow_pos r
    have hmod : w.val.toNat % 2 ^ r = w.val.toNat := by
      apply Nat.eq_of_testBit_eq
      intro b
      rw [Nat.testBit_mod_two_pow]
      by_cases hbr : b < r
      · simp only [hbr, decide_true, Bool.true_and]
      · simp only [hbr, decide_false, Bool.false_and]
        by_cases hb64 : b < 64
        · exact (hzero b (by omega) hb64).symm
        · have hwlt : w.val.toNat < 2 ^ 64 := by
            have hp := w.property
            change 0 ≤ w.val ∧ w.val ≤ 18446744073709551615 at hp
            omega
          have hp : 2 ^ 64 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hwlt hp)]
          decide
    rw [← hmod]
    exact Nat.mod_lt _ hpowPos

theorem checkindexOneTo_iff (last i : I64) (hlast : 0 ≤ last.val) :
    JuliaLean.base.abstractarray.checkindexOneTo last i = decide (1 ≤ i.val ∧ i.val ≤ last.val) := by
  unfold JuliaLean.base.abstractarray.checkindexOneTo
  have hlb := ival_bounds last
  have hib := ival_bounds i
  have hremLast : (JInt.rem .u64 last).val = last.val := urem_val last hlast
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  change (JInt.rem .u64 (i - int 1)).val < (JInt.rem .u64 last).val ↔ 1 ≤ i.val ∧ i.val ≤ last.val
  rw [hremLast]
  have h1 := int_one_val
  by_cases hge1 : 1 ≤ i.val
  · have hsub : (i - int 1).val = i.val - 1 := ival_sub i (int 1) (by omega)
    have hremI : (JInt.rem .u64 (i - int 1)).val = i.val - 1 := by
      rw [urem_val (i - int 1) (by omega), hsub]
    rw [hremI]; omega
  · constructor
    · intro hlt
      exfalso
      by_cases hmin : i.val = -9223372036854775808
      · have hsub : (i - int 1).val = 9223372036854775807 := by
          change wrapInt .i64 (i.val - 1) = 9223372036854775807
          rw [hmin]; decide
        have hremI : (JInt.rem .u64 (i - int 1)).val = 9223372036854775807 := by
          rw [urem_val (i - int 1) (by omega), hsub]
        rw [hremI] at hlt; omega
      · have hsub : (i - int 1).val = i.val - 1 := ival_sub i (int 1) (by omega)
        have hremI : (JInt.rem .u64 (i - int 1)).val = 18446744073709551616 + (i.val - 1) := by
          change wrapInt .u64 (i - int 1).val = _
          rw [hsub]
          unfold wrapInt IntTy.signed IntTy.bits
          simp only [Bool.false_eq_true, ite_false]
          omega
        rw [hremI] at hlt; omega
    · intro h; omega

private theorem packedBit_shl1 (w : U64) (b : Nat) (hb : b < 64) :
    packedBit (shl_int w (int 1)) b = if b = 0 then false else packedBit w (b - 1) := by
  change packedBit (shl_int w (int ((1 : Nat) : Int))) b = _
  rw [dequePackedShiftLeft w 1 b (by decide)]
  by_cases hz : b = 0
  · subst hz; simp only [ite_true]; rfl
  · simp only [hb, show 1 ≤ b by omega, decide_true, Bool.true_and, hz, ite_false]

private theorem packedBit_lshr1 (w : U64) (b : Nat) (hb : b < 64) :
    packedBit (lshr_int w (int 1)) b = if b = 63 then false else packedBit w (b + 1) := by
  change packedBit (lshr_int w (int ((1 : Nat) : Int))) b = _
  rw [dequePackedShiftRight w 1 b (by decide)]
  by_cases ht : b = 63
  · subst ht; rw [dequePackedBitHigh w 64 (by decide)]; decide
  · simp only [hb, decide_true, Bool.true_and, ht, ite_false]

private theorem packedBit_carryRight (cur nxt : U64) (b : Nat) (hb : b < 64) :
    packedBit (or_int (lshr_int cur (int 1)) (shl_int nxt (int 63))) b =
      if b = 63 then packedBit nxt 0 else packedBit cur (b + 1) := by
  rw [packedBit_or, packedBit_lshr1 cur b hb,
    show packedBit (shl_int nxt (int 63)) b = packedBit (shl_int nxt (int ((63 : Nat) : Int))) b from rfl,
    dequePackedShiftLeft nxt 63 b (by decide)]
  by_cases ht : b = 63
  · subst ht; simp only [ite_true, show 63 < 64 by decide, show 63 ≤ 63 by decide, decide_true,
      Bool.true_and, Nat.sub_self, Bool.false_or]
  · simp only [ht, ite_false, hb, show ¬ 63 ≤ b by omega, decide_true, decide_false,
      Bool.false_and, Bool.and_false, Bool.or_false]

private theorem packedBit_carryLeft (cur prev : U64) (b : Nat) (hb : b < 64) :
    packedBit (or_int (shl_int cur (int 1)) (lshr_int prev (int 63))) b =
      if b = 0 then packedBit prev 63 else packedBit cur (b - 1) := by
  rw [packedBit_or, packedBit_shl1 cur b hb,
    show packedBit (lshr_int prev (int 63)) b = packedBit (lshr_int prev (int ((63 : Nat) : Int))) b from rfl,
    dequePackedShiftRight prev 63 b (by decide)]
  by_cases hz : b = 0
  · subst hz; simp only [ite_true, show 0 < 64 by decide, decide_true, Bool.true_and,
      Nat.zero_add, Bool.false_or]
  · simp only [hz, ite_false, hb, decide_true, Bool.true_and,
      dequePackedBitHigh prev (b + 63) (by omega), Bool.or_false]

private theorem packedBit_boolWord (v : Bool) (b : Nat) :
    packedBit (u64 (if v then 1 else 0)) b = if b = 0 then v else false := by
  cases v
  · change packedBit (u64 0) b = if b = 0 then false else false
    rw [packedBit_zero]; exact (ite_self false).symm
  · change Nat.testBit 1 b = if b = 0 then true else false
    rw [show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
    by_cases hz : b = 0
    · subst hz; rfl
    · simp only [hz, Ne.symm hz, decide_false, ite_false]

theorem nativeInteger_run {t : IntTy} (x : JInt t) (s : Heap) :
    (JuliaLean.base.bitarray.Models1Group16.nativeInteger x).run s =
      if FitsNative x.val then (.ok (int x.val), s) else (.error .inexact, s) := by
  by_cases hf : FitsNative x.val
  · rw [if_pos hf]
    have hr : IntTy.i64.min ≤ x.val ∧ x.val ≤ IntTy.i64.max := by
      change -(2 : Int)^63 ≤ x.val ∧ x.val ≤ (2 : Int)^63 - 1
      rcases hf with ⟨hl, hu⟩; exact ⟨hl, by omega⟩
    unfold JuliaLean.base.bitarray.Models1Group16.nativeInteger JuliaLean.base.int.convert JInt.convert
    rw [dif_pos hr]
    change (Except.ok ⟨x.val, hr⟩, s) = (Except.ok (int x.val), s)
    have he : (⟨x.val, hr⟩ : I64) = int x.val := by
      apply Subtype.ext
      exact (wrapInt_of_inRange .i64 x.val hr).symm
    rw [he]
  · rw [if_neg hf]
    have hr : ¬ (IntTy.i64.min ≤ x.val ∧ x.val ≤ IntTy.i64.max) := by
      intro h; apply hf
      change -(2 : Int)^63 ≤ x.val ∧ x.val < (2 : Int)^63
      change -(2 : Int)^63 ≤ x.val ∧ x.val ≤ (2 : Int)^63 - 1 at h
      exact ⟨h.1, by omega⟩
    unfold JuliaLean.base.bitarray.Models1Group16.nativeInteger JuliaLean.base.int.convert JInt.convert
    rw [dif_neg hr]; rfl

theorem scalarToBool_run (item : JuliaLean.base.bitarray.Models1Group16.ScalarItem) (s : Heap) :
    (JuliaLean.base.bitarray.Models1Group16.scalarToBool item).run s =
      match item with
      | .boolean v => (.ok v, s)
      | .integer _ v =>
          if v.val = 0 then (.ok false, s)
          else if v.val = 1 then (.ok true, s)
          else (.error .inexact, s) := by
  cases item with
  | boolean v => rfl
  | integer ty v =>
      unfold JuliaLean.base.bitarray.Models1Group16.scalarToBool
        JuliaLean.base.number.convertNumber JuliaLean.base.number.convertNumberSource
        JuliaLean.base.bool.boolFromReal
      have h0 : JuliaLean.base.int.eq v (int 0) = decide (v.val = 0) :=
        JuliaLean.Proofs.base.int.eq_eq v (int 0)
      have h1 : JuliaLean.base.int.eq v (int 1) = decide (v.val = 1) :=
        JuliaLean.Proofs.base.int.eq_eq v (int 1)
      simp only [h0, h1, Except.mapError, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure]
      by_cases hv0 : v.val = 0
      · simp only [hv0, decide_true, ite_true]; rfl
      · by_cases hv1 : v.val = 1
        · simp only [hv0, hv1, decide_false, decide_true, ite_false, ite_true]; rfl
        · simp only [hv0, hv1, decide_false, ite_false]; rfl

theorem contents_all_some_words {s : Heap} {h : Nat}
    (hall : ∀ cell ∈ s.contents h, cell.isSome = true) :
    ∃ ws : List U64, s.contents h = ws.map some := by
  have aux : ∀ l : List (Option U64), (∀ cell ∈ l, cell.isSome = true) → ∃ ws : List U64, l = ws.map some := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons c cs ih =>
        intro hc
        have h1 := hc c List.mem_cons_self
        cases c with
        | none => cases h1
        | some w =>
            obtain ⟨ws, hws⟩ := ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))
            exact ⟨w :: ws, by rw [hws]; rfl⟩
  exact aux (s.contents h) hall

theorem vecAt_read_word {s : Heap} {handle mem : Nat} {off size : I64}
    {slots : List (Option U64)} {ws : List U64}
    (hv : VecAt s handle mem off size slots) (hcont : s.contents handle = ws.map some)
    (j : Nat) (hj : j < ws.length) :
    (mutableGet handle (int ((j + 1 : Nat) : Int))).run s = (.ok (ws.getD j (u64 0)), s) := by
  have hlen : ws.length = size.val.toNat := by
    have h1 := congrArg List.length hcont
    rw [hv.contents, vwWindow_length hv, List.length_map] at h1
    exact h1.symm
  have hsBound := ival_bounds size
  have hjVal : (int ((j + 1 : Nat) : Int)).val = (j : Int) + 1 := packedInt_val (j + 1) (by omega)
  have hget := vwGet_run s handle mem off size slots hv (int ((j + 1 : Nat) : Int)) (by rw [hjVal]; omega)
  rw [← hv.contents, hcont, show ((int ((j + 1 : Nat) : Int)).val - 1).toNat = j by rw [hjVal]; omega,
    List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem_eq_getD] at hget
  exact hget

theorem vecAt_write_word {s : Heap} {handle mem : Nat} {off size : I64}
    {slots : List (Option U64)} {ws : List U64}
    (hv : VecAt s handle mem off size slots) (hcont : s.contents handle = ws.map some)
    (hmem : ∀ sl ∈ s.memories, sl.length < 2 ^ 60)
    (j : Nat) (hj : j < ws.length) (w : U64) :
    ∃ s' slots',
      (mutableSet handle w (int ((j + 1 : Nat) : Int))).run s = (.ok (), s') ∧
      VecAt s' handle mem off size slots' ∧
      s'.contents handle = (ws.set j w).map some ∧
      (∀ sl ∈ s'.memories, sl.length < 2 ^ 60) := by
  have hlen : ws.length = size.val.toNat := by
    have h1 := congrArg List.length hcont
    rw [hv.contents, vwWindow_length hv, List.length_map] at h1
    exact h1.symm
  have hsBound := ival_bounds size
  have hjVal : (int ((j + 1 : Nat) : Int)).val = (j : Int) + 1 := packedInt_val (j + 1) (by omega)
  have hjBounds : 1 ≤ (int ((j + 1 : Nat) : Int)).val ∧ (int ((j + 1 : Nat) : Int)).val ≤ size.val := by
    have h0 := hv.2.2.2.1
    clear w hmem hv hcont
    rw [hjVal]; exact ⟨by omega, by omega⟩
  have hjSub : ((int ((j + 1 : Nat) : Int)).val - 1).toNat = j := by
    clear w hmem hv hcont
    rw [hjVal]; omega
  have hset := vwSet_run s handle mem off size slots hv (int ((j + 1 : Nat) : Int)) hjBounds w
  let pos := (off.val - 1 + (int ((j + 1 : Nat) : Int)).val - 1).toNat
  let slots' := slots.set pos (some w)
  let s' : Heap := { s with memories := s.memories.set mem slots' }
  have hv' : VecAt s' handle mem off size slots' := hv.set pos (some w)
  refine ⟨s', slots', hset, hv', ?_, ?_⟩
  · rw [hv'.contents, vwWindow_set slots off size (int ((j + 1 : Nat) : Int)) (some w) hv.2.2.1 hjBounds.1,
      ← hv.contents, hcont, hjSub, ← List.map_set]
  · intro sl hsl
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hsl
    have hidxS : idx < s.memories.length := by simpa only [s', List.length_set] using hidx
    by_cases he : mem = idx
    · subst he
      have hge : (s'.memories)[mem]'hidx = slots' := List.getElem_set_self hidx
      rw [hge, show slots'.length = slots.length from List.length_set]
      exact hmem slots (List.mem_of_getElem? hv.2.1)
    · have hge : (s'.memories)[idx]'hidx = (s.memories)[idx]'hidxS := List.getElem_set_ne he hidx
      rw [hge]
      exact hmem _ (List.getElem_mem hidxS)

/-- `deleteChunkEnd` on a `VecAt` handle, preserving the `2^60` memory-length bound. -/
theorem deleteChunkEnd_vecAt (s : Heap) (handle mem : Nat) (off n : I64)
    (slots : List (Option U64)) (h : VecAt s handle mem off n slots)
    (hmem : ∀ sl ∈ s.memories, sl.length < 2 ^ 60) (d : I64)
    (hd : 0 ≤ d.val) (hdn : d.val ≤ n.val) (hmax : n.val - d.val < 9223372036854775807) :
    ∃ next slots',
      (deleteChunkEnd handle d).run s = (.ok (), next) ∧
      VecAt next handle mem off (n - d) slots' ∧
      next.contents handle = (s.contents handle).take (n.val - d.val).toNat ∧
      (∀ sl ∈ next.memories, sl.length < 2 ^ 60) := by
  have hnb := ival_bounds n
  have hdb := ival_bounds d
  have hn0 := h.2.2.2.1
  have hsub : (n - d).val = n.val - d.val := ival_sub _ _ (by omega)
  have hsmall : ¬ (JInt.rem .u64 d > JInt.rem .u64 n) := by
    change ¬ ((JInt.rem .u64 n).val < (JInt.rem .u64 d).val)
    rw [urem_val n hn0, urem_val d hd]; omega
  have hlo : (n - d + one).val = n.val - d.val + 1 := by
    rw [ival_add (n - d) one (by rw [hsub]; simp only [ival_one]; omega), hsub]; simp
  have hjs : ∀ j ∈ intRange (n - d + one) n, 1 ≤ j.val ∧ j.val ≤ n.val := by
    intro j hj; have := intRange_mem _ _ j hj; omega
  let layout := MemoryLayoutMetadata.ofRuntime uint64Layout
  have hloop := vwUnsetLoop_run (unsetRuntime := layout.runtime) handle mem off n
    (intRange (n - d + one) n) s slots h hjs
  have hlt := (List.getElem?_eq_some_iff.mp h.2.1).choose
  have halt := (List.getElem?_eq_some_iff.mp h.1).choose
  let slots' := vwUnset (unsetRuntime := layout.runtime) slots off (intRange (n - d + one) n)
  have hlen' : slots'.length = slots.length := vwUnset_length ..
  have hmidv : VecAt { s with memories := s.memories.set mem slots' } handle mem off n slots' := by
    obtain ⟨ha, _, ho, hn, he, hc⟩ := h
    exact ⟨ha, List.getElem?_set_self hlt, ho, hn, by rw [hlen']; exact he, by rw [hlen']; exact hc⟩
  have hsize := vwSetSize_run (layout := layout) _ handle mem off n _ hmidv (n - d)
  let next : Heap := { s with memories := s.memories.set mem slots', arrays := s.arrays.set handle ⟨(mem, off), n - d⟩ }
  have hv' : VecAt next handle mem off (n - d) slots' := by
    obtain ⟨_, _, ho, _, he, hc⟩ := h
    exact ⟨List.getElem?_set_self halt, List.getElem?_set_self hlt, ho, by omega,
      by rw [hlen', hsub]; omega, by rw [hlen']; exact hc⟩
  refine ⟨next, slots', ?_, hv', ?_, ?_⟩
  · change (deleteend (mutableStorage layout) pure handle d).run s = (.ok (), next)
    simp only [deleteend, ms_length, ms_unsetArray, stateExcept_bind, stateExcept_pure,
      mutableLength_run s handle _ h.1, hsmall, ite_false, hloop]
    exact hsize
  · have hk : ∀ j ∈ intRange (n - d + one) n,
        (off.val - 1).toNat + (n.val - d.val).toNat ≤ (off.val - 1 + j.val - 1).toNat := by
      intro j hj; have := intRange_mem _ _ j hj; have := h.2.2.1; omega
    rw [hv'.contents, h.contents]
    simp only [vwWindow, hsub, List.take_take, List.take_drop]
    rw [show min ((off.val - 1).toNat + (n.val - d.val).toNat)
        ((off.val - 1).toNat + n.val.toNat) = (off.val - 1).toNat + (n.val - d.val).toNat by omega,
      vwUnset_take _ _ _ _ hk]
  · intro sl hsl
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hsl
    have hidxS : idx < s.memories.length := by simpa only [next, List.length_set] using hidx
    by_cases he : mem = idx
    · subst he
      have hge : (next.memories)[mem]'hidx = slots' := List.getElem_set_self hidx
      rw [hge, hlen']
      exact hmem slots (List.mem_of_getElem? h.2.1)
    · have hge : (next.memories)[idx]'hidx = (s.memories)[idx]'hidxS := List.getElem_set_ne he hidx
      rw [hge]
      exact hmem _ (List.getElem_mem hidxS)

/-- `growChunkVector handle (int 1)` on a `VecAt` handle with reasonable capacity/size,
preserving the `2^60` memory-length bound. -/
theorem growChunkOne_vecAt (s : Heap) (handle mem : Nat) (off n : I64)
    (slots : List (Option U64)) (h : VecAt s handle mem off n slots)
    (hmem : ∀ sl ∈ s.memories, sl.length < 2 ^ 60)
    (hcap : slots.length < 2 ^ 58) (hnBound : n.val.toNat + 1 ≤ 2 ^ 57) :
    ∃ next mem' off' slots',
      (growChunkVector handle (int 1)).run s = (.ok (), next) ∧
      VecAt next handle mem' off' (n + int 1) slots' ∧
      (n + int 1).val = n.val + 1 ∧
      (next.contents handle).take n.val.toNat = s.contents handle ∧
      (∀ sl ∈ next.memories, sl.length < 2 ^ 60) := by
  have h1 := int_one_val
  have ho := h.2.2.1
  have hn0 := h.2.2.2.1
  have hwin := h.2.2.2.2.1
  have hc := h.2.2.2.2.2
  have hob := ival_bounds off
  have hnb := ival_bounds n
  have hlt := (List.getElem?_eq_some_iff.mp h.2.1).choose
  have halt := (List.getElem?_eq_some_iff.mp h.1).choose
  let layout := MemoryLayoutMetadata.ofRuntime uint64Layout
  have hnd : (n + int 1).val = n.val + 1 := ival_add n (int 1) (by omega)
  by_cases hfast : (int 1).val ≤ (slots.length : Int) - (off.val - 1) - n.val
  · have hrun := opusGrowth.growend_fast (layout := layout) h (int 1) (by decide) hfast
    let next : Heap := { s with arrays := s.arrays.set handle ⟨(mem, off), n + int 1⟩ }
    have hv' : VecAt next handle mem off (n + int 1) slots :=
      ⟨List.getElem?_set_self halt, h.2.1, ho, by omega, by omega, hc⟩
    refine ⟨next, mem, off, slots, hrun, hv', hnd, ?_, hmem⟩
    rw [hv'.contents, h.contents]
    simp only [vwWindow, List.take_take, Nat.min_eq_left (by omega : n.val.toNat ≤ (n + int 1).val.toNat)]
  · have hslow : (slots.length : Int) - (off.val - 1) - n.val < (int 1).val := by omega
    have hov : off.val - 1 + n.val + (int 1).val ≤ 9223372036854775807 := by omega
    by_cases hsl : n.val + (int 1).val < off.val - 1 ∧
        (n.val + (int 1).val) / 4 < off.val - 1 - (n.val + (int 1).val)
    · obtain ⟨newoff, slots', hint, hnewoff, hlen', hwin'⟩ :=
        opusGrowth.growendInternal_slide (layout := layout) h (int 1) (by decide) hov hsl.1 hsl.2
      have hrun := opusGrowth.growend_slow_run (layout := layout) h (int 1) (by decide) hslow _ _ hint
      rw [opusGrowth.setSize_after s _ handle _ halt] at hrun
      dsimp only at hrun
      let next : Heap := { s with memories := s.memories.set mem slots', arrays := s.arrays.set handle ⟨(mem, newoff), n + int 1⟩ }
      have hv' : VecAt next handle mem newoff (n + int 1) slots' :=
        ⟨List.getElem?_set_self halt, List.getElem?_set_self hlt, by omega, by omega,
          by rw [hlen', hnewoff, hnd]; omega, by rw [hlen']; exact hc⟩
      refine ⟨next, mem, newoff, slots', hrun, hv', hnd, ?_, ?_⟩
      · rw [hv'.contents, h.contents]
        simp only [vwWindow, List.take_take, Nat.min_eq_left (by omega : n.val.toNat ≤ (n + int 1).val.toNat)]
        exact hwin'
      · intro sl hmemSl
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmemSl
        have hidxS : idx < s.memories.length := by simpa only [next, List.length_set] using hidx
        by_cases he : mem = idx
        · subst he
          have hge : (next.memories)[mem]'hidx = slots' := List.getElem_set_self hidx
          rw [hge, hlen']
          exact hmem slots (List.mem_of_getElem? h.2.1)
        · have hge : (next.memories)[idx]'hidx = (s.memories)[idx]'hidxS := List.getElem_set_ne he hidx
          rw [hge]
          exact hmem _ (List.getElem_mem hidxS)
    · obtain ⟨_, hok⟩ := opusGrowth.growendInternal_alloc uint64Layout h (int 1) (by decide) hov hsl
      have hwidth : (if slots.length = 0 then 0 else slots.length.log2 + 1) * 7 / 8 ≤ 52 := by
        by_cases hz : slots.length = 0
        · simp only [hz, ite_true, Nat.zero_mul, Nat.zero_div, Nat.zero_le]
        · have hlog : slots.length.log2 < 58 := (Nat.log2_lt hz).mpr hcap
          simp only [hz, ite_false]; omega
      have hpow : 2 ^ ((if slots.length = 0 then 0 else slots.length.log2 + 1) * 7 / 8) ≤ (2 : Nat) ^ 52 :=
        Nat.pow_le_pow_right (by decide) hwidth
      have hall : overallocationNat slots.length < 2 ^ 60 := by
        unfold overallocationNat typemaxNat
        dsimp only
        rw [if_neg (by omega)]
        omega
      let newCap := max (overallocationNat slots.length) (off.val - 1 + n.val + (int 1).val).toNat
      have hnewCapLt : newCap < 2 ^ 60 := by
        dsimp only [newCap]; rw [Nat.max_def]; split <;> omega
      have hfit : memoryFits (allocationSummary uint64Layout) newCap := by
        change newCap < 9223372036854775806 ∧ newCap * 8 + 0 < 9223372036854775806
        omega
      obtain ⟨D, hint, hDlen, hDwin⟩ := hok hfit
      have hrun := opusGrowth.growend_slow_run (layout := layout) h (int 1) (by decide) hslow _ _ hint
      rw [opusGrowth.setSize_after s _ handle _ halt] at hrun
      dsimp only at hrun
      let mems' := (s.memories ++ [List.replicate newCap none]).set s.memories.length D
      let next : Heap := { s with memories := mems', arrays := s.arrays.set handle ⟨(s.memories.length, off), n + int 1⟩ }
      have hMlt : s.memories.length < (s.memories ++ [List.replicate newCap none]).length := by simp
      have hv' : VecAt next handle s.memories.length off (n + int 1) D :=
        ⟨List.getElem?_set_self halt, List.getElem?_set_self hMlt, ho, by omega,
          by rw [hDlen, hnd]; have : (off.val - 1 + n.val + (int 1).val).toNat ≤ newCap := Nat.le_max_right _ _; omega,
          by rw [hDlen]; omega⟩
      refine ⟨next, s.memories.length, off, D, hrun, hv', hnd, ?_, ?_⟩
      · rw [hv'.contents, h.contents]
        simp only [vwWindow, List.take_take, Nat.min_eq_left (by omega : n.val.toNat ≤ (n + int 1).val.toNat)]
        exact hDwin
      · intro sl hsl
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hsl
        have hlenM : next.memories.length = s.memories.length + 1 := by simp [next, mems']
        by_cases he : s.memories.length = idx
        · subst he
          have hge : (next.memories)[s.memories.length]'hidx = D := List.getElem_set_self hidx
          rw [hge, hDlen]; exact hnewCapLt
        · have hidxS : idx < s.memories.length := by omega
          have hge : (next.memories)[idx]'hidx = (s.memories ++ [List.replicate newCap none])[idx]'(by simp; omega) :=
            List.getElem_set_ne he hidx
          rw [hge, List.getElem_append_left hidxS]
          exact hmem _ (List.getElem_mem hidxS)

private theorem forIn_cons_yield {α β : Type} (x : α) (xs : List α) (b b' : β)
    (body : α → β → BitMutationM (ForInStep β)) (s0 s1 s2 : Heap) (res : β)
    (hstep : (body x b).run s0 = (.ok (.yield b'), s1))
    (hrest : (forIn xs b' body).run s1 = (.ok res, s2)) :
    (forIn (x :: xs) b body).run s0 = (.ok res, s2) := by
  rw [List.forIn_cons, shape_run_bind, hstep]; exact hrest

/-- Ascending carry-right loop on a `VecAt` handle: updates chunks `lo .. hi - 1`
(0-based, with `hi < ws.length`) to `(ws[m] >>> 1) | (ws[m + 1] << 63)`. -/
private theorem vecAt_carryRight_loop (handle mem : Nat) (off size : I64) (lo hi : Nat)
    (hlo : lo ≤ hi) :
    ∀ (s : Heap) (slots : List (Option U64)) (ws : List U64),
      VecAt s handle mem off size slots →
      s.contents handle = ws.map some →
      (∀ sl ∈ s.memories, sl.length < 2 ^ 60) →
      hi < ws.length →
      ∃ (s' : Heap) (slots' : List (Option U64)) (ws' : List U64),
        (forIn (intRange (int ((lo + 1 : Nat) : Int)) (int (hi : Int))) PUnit.unit (fun t _ => do
          let current ← mutableGet handle t
          let next ← mutableGet handle (t + int 1)
          mutableSet handle (or_int (lshr_int current (int 1)) (shl_int next (int 63))) t
          pure (ForInStep.yield PUnit.unit))).run s = (.ok PUnit.unit, s') ∧
        VecAt s' handle mem off size slots' ∧
        s'.contents handle = ws'.map some ∧
        ws'.length = ws.length ∧
        (∀ sl ∈ s'.memories, sl.length < 2 ^ 60) ∧
        (∀ m, m < ws.length → ws'.getD m (u64 0) =
          if lo ≤ m ∧ m < hi then
            or_int (lshr_int (ws.getD m (u64 0)) (int 1)) (shl_int (ws.getD (m + 1) (u64 0)) (int 63))
          else ws.getD m (u64 0)) := by
  generalize hk : hi - lo = cnt
  induction cnt generalizing lo with
  | zero =>
      intro s slots ws hv hcont hmem hhi
      have hhe : lo = hi := by omega
      subst hhe
      have hwsMax : ws.length < 2 ^ 60 := by
        have h1 := congrArg List.length hcont
        rw [hv.contents, vwWindow_length hv, List.length_map] at h1
        have hcap := hmem slots (List.mem_of_getElem? hv.2.1)
        have := hv.2.2.1; have := hv.2.2.2.1; have := hv.2.2.2.2.1; omega
      have hnil : intRange (int ((lo + 1 : Nat) : Int)) (int (lo : Int)) = [] := by
        unfold intRange
        rw [packedInt_val (lo + 1) (by omega), packedInt_val lo (by omega)]
        have hz : ((lo : Int) - ((lo + 1 : Nat) : Int) + 1).toNat = 0 := by omega
        rw [hz]; rfl
      refine ⟨s, slots, ws, ?_, hv, hcont, rfl, hmem, ?_⟩
      · rw [hnil]; rfl
      · intro m _; rw [if_neg (by omega)]
  | succ d ih =>
      intro s slots ws hv hcont hmem hhi
      have hwsMax : ws.length < 2 ^ 60 := by
        have h1 := congrArg List.length hcont
        rw [hv.contents, vwWindow_length hv, List.length_map] at h1
        have hcap := hmem slots (List.mem_of_getElem? hv.2.1)
        have := hv.2.2.1; have := hv.2.2.2.1; have := hv.2.2.2.2.1; omega
      have hlt : lo < hi := by omega
      have hcons : intRange (int ((lo + 1 : Nat) : Int)) (int (hi : Int)) =
          int ((lo + 1 : Nat) : Int) :: intRange (int ((lo + 1 + 1 : Nat) : Int)) (int (hi : Int)) := by
        unfold intRange
        rw [packedInt_val (lo + 1) (by omega), packedInt_val (lo + 1 + 1) (by omega),
          packedInt_val hi (by omega)]
        have hlen1 : ((hi : Int) - ((lo + 1 : Nat) : Int) + 1).toNat =
            ((hi : Int) - ((lo + 1 + 1 : Nat) : Int) + 1).toNat + 1 := by omega
        rw [hlen1, List.range_succ_eq_map, List.map_cons, List.map_map]
        have hhead : JInt.wrap .i64 (((lo + 1 : Nat) : Int) + (0 : Nat)) = int ((lo + 1 : Nat) : Int) := by
          apply Subtype.ext
          rw [packedInt_val (lo + 1) (by omega)]
          have he : (((lo + 1 : Nat) : Int) + ((0 : Nat) : Int)) = ((lo + 1 : Nat) : Int) := by omega
          rw [he]
          exact wrapInt_of_inRange .i64 _ ⟨by change -9223372036854775808 ≤ _; omega,
            by change _ ≤ 9223372036854775807; omega⟩
        have htail : List.map ((fun k => JInt.wrap .i64 (((lo + 1 : Nat) : Int) + ↑k)) ∘ Nat.succ)
            (List.range ((hi : Int) - ((lo + 1 + 1 : Nat) : Int) + 1).toNat) =
            List.map (fun k => JInt.wrap .i64 (((lo + 1 + 1 : Nat) : Int) + ↑k))
              (List.range ((hi : Int) - ((lo + 1 + 1 : Nat) : Int) + 1).toNat) := by
          apply List.map_congr_left
          intro x _
          apply congrArg (JInt.wrap .i64); omega
        rw [hhead, htail]
      have hgetCur := vecAt_read_word hv hcont lo (by omega)
      have hgetNxt := vecAt_read_word hv hcont (lo + 1) (by omega)
      have hplus : int ((lo + 1 : Nat) : Int) + int 1 = int ((lo + 1 + 1 : Nat) : Int) := by
        rw [packedInt_add]; rfl
      let wNew := or_int (lshr_int (ws.getD lo (u64 0)) (int 1)) (shl_int (ws.getD (lo + 1) (u64 0)) (int 63))
      obtain ⟨s1, slots1, hset, hv1, hcont1, hmem1⟩ := vecAt_write_word hv hcont hmem lo (by omega) wNew
      obtain ⟨s2, slots2, ws2, hrec, hv2, hcont2, hlen2, hmem2, hget2⟩ :=
        ih (lo + 1) (by omega) (by omega) s1 slots1 (ws.set lo wNew) hv1 hcont1 hmem1
          (by rw [List.length_set]; exact hhi)
      refine ⟨s2, slots2, ws2, ?_, hv2, hcont2, hlen2.trans List.length_set, hmem2, ?_⟩
      · rw [hcons]
        apply forIn_cons_yield _ _ _ PUnit.unit _ _ s1 _ _ _ hrec
        rw [shape_run_bind, hgetCur]; dsimp only
        rw [hplus, shape_run_bind, hgetNxt]; dsimp only
        rw [shape_run_bind, hset]; rfl
      · intro m hm
        rw [hget2 m (by rw [List.length_set]; exact hm)]
        by_cases hgt : lo + 1 ≤ m ∧ m < hi
        · rw [if_pos hgt, if_pos (by omega),
            dequeWordGetSet ws lo m wNew (by omega), if_neg (by omega),
            dequeWordGetSet ws lo (m + 1) wNew (by omega), if_neg (by omega)]
        · rw [if_neg hgt, dequeWordGetSet ws lo m wNew (by omega)]
          by_cases he : lo = m
          · subst he; rw [if_pos rfl, if_pos (by omega)]
          · rw [if_neg he, if_neg (by omega)]

/-- Descending carry-left loop on a `VecAt` handle: updates chunks `lo .. hi - 1`
(0-based, with `1 ≤ lo` and `hi ≤ ws.length`) in descending order to `(ws[m] << 1) | (ws[m - 1] >>> 63)`. -/
private theorem vecAt_carryLeft_loop (handle mem : Nat) (off size : I64) (lo hi : Nat)
    (hlo1 : 1 ≤ lo) (hle : lo ≤ hi) :
    ∀ (s : Heap) (slots : List (Option U64)) (ws : List U64),
      VecAt s handle mem off size slots →
      s.contents handle = ws.map some →
      (∀ sl ∈ s.memories, sl.length < 2 ^ 60) →
      hi ≤ ws.length →
      ∃ (s' : Heap) (slots' : List (Option U64)) (ws' : List U64),
        (forIn (intRange (int ((lo + 1 : Nat) : Int)) (int (hi : Int))).reverse PUnit.unit (fun t _ => do
          let current ← mutableGet handle t
          let previous ← mutableGet handle (t - int 1)
          mutableSet handle (or_int (shl_int current (int 1)) (lshr_int previous (int 63))) t
          pure (ForInStep.yield PUnit.unit))).run s = (.ok PUnit.unit, s') ∧
        VecAt s' handle mem off size slots' ∧
        s'.contents handle = ws'.map some ∧
        ws'.length = ws.length ∧
        (∀ sl ∈ s'.memories, sl.length < 2 ^ 60) ∧
        (∀ m, m < ws.length → ws'.getD m (u64 0) =
          if lo ≤ m ∧ m < hi then
            or_int (shl_int (ws.getD m (u64 0)) (int 1)) (lshr_int (ws.getD (m - 1) (u64 0)) (int 63))
          else ws.getD m (u64 0)) := by
  generalize hk : hi - lo = cnt
  induction cnt generalizing hi with
  | zero =>
      intro s slots ws hv hcont hmem hhi
      have hhe : hi = lo := by omega
      subst hhe
      have hwsMax : ws.length < 2 ^ 60 := by
        have h1 := congrArg List.length hcont
        rw [hv.contents, vwWindow_length hv, List.length_map] at h1
        have hcap := hmem slots (List.mem_of_getElem? hv.2.1)
        have := hv.2.2.1; have := hv.2.2.2.1; have := hv.2.2.2.2.1; omega
      have hnil : intRange (int ((hi + 1 : Nat) : Int)) (int (hi : Int)) = [] := by
        unfold intRange
        rw [packedInt_val (hi + 1) (by omega), packedInt_val hi (by omega)]
        have hz : ((hi : Int) - ((hi + 1 : Nat) : Int) + 1).toNat = 0 := by omega
        rw [hz]; rfl
      refine ⟨s, slots, ws, ?_, hv, hcont, rfl, hmem, ?_⟩
      · rw [hnil]; rfl
      · intro m _; rw [if_neg (by omega)]
  | succ d ih =>
      intro s slots ws hv hcont hmem hhi
      have hwsMax : ws.length < 2 ^ 60 := by
        have h1 := congrArg List.length hcont
        rw [hv.contents, vwWindow_length hv, List.length_map] at h1
        have hcap := hmem slots (List.mem_of_getElem? hv.2.1)
        have := hv.2.2.1; have := hv.2.2.2.1; have := hv.2.2.2.2.1; omega
      have hlt : lo < hi := by omega
      have hsnoc : (intRange (int ((lo + 1 : Nat) : Int)) (int (hi : Int))).reverse =
          int (hi : Int) :: (intRange (int ((lo + 1 : Nat) : Int)) (int ((hi - 1 : Nat) : Int))).reverse := by
        have happ : intRange (int ((lo + 1 : Nat) : Int)) (int (hi : Int)) =
            intRange (int ((lo + 1 : Nat) : Int)) (int ((hi - 1 : Nat) : Int)) ++ [int (hi : Int)] := by
          unfold intRange
          rw [packedInt_val (lo + 1) (by omega), packedInt_val hi (by omega),
            packedInt_val (hi - 1) (by omega)]
          have hlen1 : ((hi : Int) - ((lo + 1 : Nat) : Int) + 1).toNat =
              (((hi - 1 : Nat) : Int) - ((lo + 1 : Nat) : Int) + 1).toNat + 1 := by omega
          rw [hlen1, List.range_succ, List.map_append, List.map_singleton]
          have hlast : JInt.wrap .i64 (((lo + 1 : Nat) : Int) +
              ((((hi - 1 : Nat) : Int) - ((lo + 1 : Nat) : Int) + 1).toNat : Int)) = int (hi : Int) := by
            apply Subtype.ext
            rw [packedInt_val hi (by omega)]
            have he : ((lo + 1 : Nat) : Int) + ((((hi - 1 : Nat) : Int) - ((lo + 1 : Nat) : Int) + 1).toNat : Int) = (hi : Int) := by omega
            rw [he]
            exact wrapInt_of_inRange .i64 _ ⟨by change -9223372036854775808 ≤ _; omega,
              by change _ ≤ 9223372036854775807; omega⟩
          rw [hlast]
        rw [happ, List.reverse_append, List.reverse_singleton, List.singleton_append]
      let top := hi - 1
      have htopEq : top + 1 = hi := by dsimp only [top]; omega
      have hgetCur := vecAt_read_word hv hcont top (by omega)
      rw [htopEq] at hgetCur
      have hgetPrev := vecAt_read_word hv hcont (top - 1) (by omega)
      rw [show top - 1 + 1 = top by omega] at hgetPrev
      have hsub1 : int (hi : Int) - int 1 = int (top : Int) := by
        rw [dequeIntSub]; apply congrArg int; dsimp only [top]; omega
      let wNew := or_int (shl_int (ws.getD top (u64 0)) (int 1)) (lshr_int (ws.getD (top - 1) (u64 0)) (int 63))
      obtain ⟨s1, slots1, hset, hv1, hcont1, hmem1⟩ := vecAt_write_word hv hcont hmem top (by omega) wNew
      rw [htopEq] at hset
      obtain ⟨s2, slots2, ws2, hrec, hv2, hcont2, hlen2, hmem2, hget2⟩ :=
        ih (hi - 1) (by omega) (by omega) s1 slots1 (ws.set top wNew) hv1 hcont1 hmem1
          (by rw [List.length_set]; omega)
      refine ⟨s2, slots2, ws2, ?_, hv2, hcont2, hlen2.trans List.length_set, hmem2, ?_⟩
      · rw [hsnoc]
        apply forIn_cons_yield _ _ _ PUnit.unit _ _ s1 _ _ _ hrec
        rw [shape_run_bind, hgetCur]; dsimp only
        rw [hsub1, shape_run_bind, hgetPrev]; dsimp only
        rw [shape_run_bind, hset]; rfl
      · intro m hm
        rw [hget2 m (by rw [List.length_set]; exact hm)]
        by_cases hlow : lo ≤ m ∧ m < hi - 1
        · rw [if_pos hlow, if_pos (by omega),
            dequeWordGetSet ws top m wNew (by omega), if_neg (by omega),
            dequeWordGetSet ws top (m - 1) wNew (by omega), if_neg (by omega)]
        · rw [if_neg hlow, dequeWordGetSet ws top m wNew (by omega)]
          by_cases he : top = m
          · subst he; rw [if_pos rfl, if_pos (by omega)]
          · rw [if_neg he, if_neg (by omega)]

/-- Core execution theorem for `Models1Group16.deleteAtInt` on arbitrary `Readable s B`. -/
theorem deleteAtInt_run (s : Heap) (B : BitVector) (i : I64)
    (h : Readable s B) (hlo : 1 ≤ i.val) (hhi : i.val ≤ B.len.val) :
    let B' : BitVector := { B with len := B.len - int 1 }
    ∃ after : Heap,
      (JuliaLean.base.bitarray.Models1Group16.deleteAtInt B i).run s = (.ok B', after) ∧
      (B.len - int 1).val = B.len.val - 1 ∧
      bits after B' = (bits s B).eraseIdx (i.val - 1).toNat ∧
      (Packed s B → Packed after B') := by
  dsimp only
  have h1 := int_one_val
  obtain ⟨mem, off, size, slots, hv⟩ := validVector_vecAt h.1
  obtain ⟨ws, hcont⟩ := contents_all_some_words h.2.2.2.2.2.2.2.2.1
  have hmem := h.2.2.2.2.2.2.2.2.2
  have hwsLen : ws.length = size.val.toNat := by
    have h1 := congrArg List.length hcont
    rw [hv.contents, vwWindow_length hv, List.length_map] at h1
    exact h1.symm
  have hBLenBound := ival_bounds B.len
  have hSizeBound := ival_bounds size
  let n := B.len.val.toNat
  let idx := (i.val - 1).toNat
  let k0 := idx / 64
  let j0 := idx % 64
  let c := ws.length
  have hnPos : 1 ≤ n := by dsimp only [n]; omega
  have hidxLt : idx < n := by dsimp only [idx, n]; omega
  have hroom : (n + 63) / 64 ≤ c := by
    have hr := h.2.2.2.2.2.2.2.1
    rw [hcont, List.length_map] at hr; exact hr
  have hk0Lt : k0 < c := by dsimp only [k0]; omega
  have hj0Lt : j0 < 64 := Nat.mod_lt _ (by decide)
  have hiEq : i = int ((idx + 1 : Nat) : Int) := by
    apply Subtype.ext; rw [packedInt_val (idx + 1) (by omega)]; dsimp only [idx]; omega
  have hchunks : getChunksId i = (int ((k0 + 1 : Nat) : Int), int (j0 : Int)) := by
    rw [hiEq]; exact scalar_chunks_nat idx (by omega)
  have hsubLen : (B.len - int 1).val = B.len.val - 1 := ival_sub B.len (int 1) (by omega)
  let mskBef0 := lshr_int u64Max (int 63 - int (j0 : Int))
  let mskAft := not_int mskBef0
  let mskBef := lshr_int mskBef0 (int 1)
  have h63sub : int 63 - int (j0 : Int) = int ((63 - j0 : Nat) : Int) := by
    rw [dequeIntSub]; apply congrArg int; omega
  have hmskBef0Bit (b : Nat) (hb : b < 64) : packedBit mskBef0 b = decide (b ≤ j0) := by
    dsimp only [mskBef0]; rw [h63sub, dequePackedShiftRight u64Max (63 - j0) b (by omega)]
    by_cases hle : b ≤ j0
    · simp only [hb, hle, decide_true, Bool.true_and, packedBit_max, show b + (63 - j0) < 64 by omega]
    · simp only [hb, decide_true, Bool.true_and, dequePackedBitHigh u64Max (b + (63 - j0)) (by omega),
        show ¬ b ≤ j0 from hle, decide_false]
  have hmskBefBit (b : Nat) (hb : b < 64) : packedBit mskBef b = decide (b < j0) := by
    dsimp only [mskBef]; rw [packedBit_lshr1 _ b hb]
    by_cases ht : b = 63
    · subst ht; simp only [ite_true, show ¬ 63 < j0 by omega, decide_false]
    · rw [if_neg ht, hmskBef0Bit (b + 1) (by omega)]
      by_cases h : b < j0 <;> simp only [h, show b + 1 ≤ j0 ↔ b < j0 by omega, decide_true, decide_false]
  have hmskAftBit (b : Nat) (hb : b < 64) : packedBit mskAft b = decide (j0 < b) := by
    dsimp only [mskAft]; rw [scalar_packedBit_not _ b hb, hmskBef0Bit b hb]
    by_cases h : b ≤ j0
    · simp only [h, show ¬ j0 < b by omega, decide_true, decide_false, Bool.not_true]
    · simp only [h, show j0 < b by omega, decide_false, decide_true, Bool.not_false]
  let wOldK := ws.getD k0 (u64 0)
  let wK1 := or_int (and_int mskBef wOldK) (lshr_int (and_int mskAft wOldK) (int 1))
  have hwK1Bit (b : Nat) (hb : b < 64) :
      packedBit wK1 b = if b < j0 then packedBit wOldK b
        else if b < 63 then packedBit wOldK (b + 1) else false := by
    dsimp only [wK1]
    rw [packedBit_or, dequePackedAnd, hmskBefBit b hb, packedBit_lshr1 _ b hb]
    by_cases hlt : b < j0
    · rw [if_pos hlt, decide_eq_true hlt, Bool.true_and, if_neg (by omega),
        dequePackedAnd, hmskAftBit (b + 1) (by omega),
        decide_eq_false (by omega : ¬ j0 < b + 1), Bool.false_and, Bool.or_false]
    · rw [if_neg hlt, decide_eq_false hlt, Bool.false_and, Bool.false_or]
      by_cases ht : b = 63
      · subst ht; simp only [ite_true, show ¬ 63 < 63 by omega, ite_false]
      · rw [if_neg ht, if_pos (by omega), dequePackedAnd, hmskAftBit (b + 1) (by omega),
          decide_eq_true (by omega : j0 < b + 1), Bool.true_and]
  have hgetK0 := vecAt_read_word hv hcont k0 hk0Lt
  obtain ⟨s1, slots1, hsetK1, hv1, hcont1, hmem1⟩ := vecAt_write_word hv hcont hmem k0 hk0Lt wK1
  let ws1 := ws.set k0 wK1
  have hws1Len : ws1.length = c := List.length_set
  have hlen1 : (mutableLength B.chunks).run s1 = (.ok size, s1) := mutableLength_run s1 B.chunks _ hv1.1
  have hkCmp : (size > int ((k0 + 1 : Nat) : Int)) ↔ k0 + 1 < c := by
    change (int ((k0 + 1 : Nat) : Int)).val < size.val ↔ k0 + 1 < ws.length
    rw [packedInt_val (k0 + 1) (by omega)]; omega
  have hstep2 : ∃ (s2 : Heap) (slots2 : List (Option U64)) (ws2 : List U64),
      (∀ (cont : Unit → BitMutationM BitVector),
        ((do
          let len1 ← mutableLength B.chunks
          if len1 > int ((k0 + 1 : Nat) : Int) then
            let current ← mutableGet B.chunks (int ((k0 + 1 : Nat) : Int))
            let next ← mutableGet B.chunks (int ((k0 + 1 : Nat) : Int) + int 1)
            let r ← mutableSet B.chunks (or_int current (shl_int next (int 63))) (int ((k0 + 1 : Nat) : Int))
            cont r
          else cont ()) : BitMutationM BitVector).run s1 = (cont ()).run s2) ∧
      VecAt s2 B.chunks mem off size slots2 ∧
      s2.contents B.chunks = ws2.map some ∧
      ws2.length = c ∧
      (∀ sl ∈ s2.memories, sl.length < 2 ^ 60) ∧
      (∀ m, m < c → m ≠ k0 → ws2.getD m (u64 0) = ws.getD m (u64 0)) ∧
      (∀ b, b < 64 → packedBit (ws2.getD k0 (u64 0)) b =
        if b < j0 then packedBit wOldK b
        else if b < 63 then packedBit wOldK (b + 1)
        else if k0 + 1 < c then packedBit (ws.getD (k0 + 1) (u64 0)) 0 else false) := by
    by_cases hgt : k0 + 1 < c
    · have hgetCur := vecAt_read_word hv1 hcont1 k0 (by rw [hws1Len]; exact hk0Lt)
      have hgetNxt := vecAt_read_word hv1 hcont1 (k0 + 1) (by rw [hws1Len]; exact hgt)
      have hplus : int ((k0 + 1 : Nat) : Int) + int 1 = int ((k0 + 1 + 1 : Nat) : Int) := by
        rw [packedInt_add]; rfl
      have hws1K : ws1.getD k0 (u64 0) = wK1 := by
        rw [dequeWordGetSet ws k0 k0 wK1 hk0Lt, if_pos rfl]
      have hws1N : ws1.getD (k0 + 1) (u64 0) = ws.getD (k0 + 1) (u64 0) := by
        rw [dequeWordGetSet ws k0 (k0 + 1) wK1 hk0Lt, if_neg (by omega)]
      let wK2 := or_int wK1 (shl_int (ws.getD (k0 + 1) (u64 0)) (int 63))
      obtain ⟨s2, slots2, hsetK2, hv2, hcont2, hmem2⟩ :=
        vecAt_write_word hv1 hcont1 hmem1 k0 (by rw [hws1Len]; exact hk0Lt) wK2
      refine ⟨s2, slots2, ws1.set k0 wK2, ?_, hv2, hcont2, by rw [List.length_set, hws1Len], hmem2, ?_, ?_⟩
      · intro cont
        rw [shape_run_bind, hlen1]; dsimp only
        rw [if_pos (hkCmp.mpr hgt), shape_run_bind, hgetCur]; dsimp only
        rw [hplus, shape_run_bind, hgetNxt]; dsimp only
        rw [hws1K, hws1N, shape_run_bind, hsetK2]
      · intro m hm hne
        rw [dequeWordGetSet ws1 k0 m wK2 (by rw [hws1Len]; exact hk0Lt), if_neg (Ne.symm hne),
          dequeWordGetSet ws k0 m wK1 hk0Lt, if_neg (Ne.symm hne)]
      · intro b hb
        rw [dequeWordGetSet ws1 k0 k0 wK2 (by rw [hws1Len]; exact hk0Lt), if_pos rfl]
        dsimp only [wK2]
        rw [packedBit_or, hwK1Bit b hb,
          show packedBit (shl_int (ws.getD (k0 + 1) (u64 0)) (int 63)) b =
            packedBit (shl_int (ws.getD (k0 + 1) (u64 0)) (int ((63 : Nat) : Int))) b from rfl,
          dequePackedShiftLeft _ 63 b (by decide)]
        by_cases hlt : b < j0
        · simp only [hlt, ite_true, hb, show ¬ 63 ≤ b by omega, decide_true, decide_false,
            Bool.false_and, Bool.and_false, Bool.or_false]
        · by_cases h63 : b < 63
          · simp only [hlt, h63, ite_false, ite_true, hb, show ¬ 63 ≤ b by omega,
              decide_true, decide_false, Bool.false_and, Bool.and_false, Bool.or_false]
          · have hb63 : b = 63 := by omega
            subst hb63
            simp only [hlt, h63, hgt, ite_false, ite_true, show 63 < 64 by decide,
              show 63 ≤ 63 by decide, decide_true, Bool.true_and, Nat.sub_self, Bool.false_or]
    · refine ⟨s1, slots1, ws1, ?_, hv1, hcont1, hws1Len, hmem1, ?_, ?_⟩
      · intro cont
        rw [shape_run_bind, hlen1]; dsimp only
        rw [if_neg (fun h => hgt (hkCmp.mp h))]
      · intro m hm hne; rw [dequeWordGetSet ws k0 m wK1 hk0Lt, if_neg (Ne.symm hne)]
      · intro b hb
        rw [dequeWordGetSet ws k0 k0 wK1 hk0Lt, if_pos rfl, hwK1Bit b hb, if_neg hgt]
  obtain ⟨s2, slots2, ws2, hrun2, hv2, hcont2, hws2Len, hmem2, hws2Other, hws2K⟩ := hstep2
  have hlen2 : (mutableLength B.chunks).run s2 = (.ok size, s2) := mutableLength_run s2 B.chunks _ hv2.1
  have hplusK : int ((k0 + 1 : Nat) : Int) + int 1 = int ((k0 + 1 + 1 : Nat) : Int) := by
    rw [packedInt_add]; rfl
  have hsubSize : size - int 1 = int ((c - 1 : Nat) : Int) := by
    apply Subtype.ext
    rw [ival_sub size (int 1) (by omega), packedInt_val (c - 1) (by omega)]
    omega
  have hstep3 : ∃ (s3 : Heap) (slots3 : List (Option U64)) (ws3 : List U64),
      (forIn (intRange (int ((k0 + 1 : Nat) : Int) + int 1) (size - int 1)) PUnit.unit (fun t _ => do
        let current ← mutableGet B.chunks t
        let next ← mutableGet B.chunks (t + int 1)
        mutableSet B.chunks (or_int (lshr_int current (int 1)) (shl_int next (int 63))) t
        pure (ForInStep.yield PUnit.unit))).run s2 = (.ok PUnit.unit, s3) ∧
      VecAt s3 B.chunks mem off size slots3 ∧
      s3.contents B.chunks = ws3.map some ∧
      ws3.length = c ∧
      (∀ sl ∈ s3.memories, sl.length < 2 ^ 60) ∧
      (∀ m, m < c → ws3.getD m (u64 0) =
        if k0 + 1 ≤ m ∧ m < c - 1 then
          or_int (lshr_int (ws.getD m (u64 0)) (int 1)) (shl_int (ws.getD (m + 1) (u64 0)) (int 63))
        else ws2.getD m (u64 0)) := by
    rw [hplusK, hsubSize]
    by_cases hleLoop : k0 + 1 ≤ c - 1
    · obtain ⟨s3, slots3, ws3, hloop, hv3, hcont3, hlen3, hmem3, hget3⟩ :=
        vecAt_carryRight_loop B.chunks mem off size (k0 + 1) (c - 1) hleLoop s2 slots2 ws2
          hv2 hcont2 hmem2 (by rw [hws2Len]; omega)
      refine ⟨s3, slots3, ws3, hloop, hv3, hcont3, hlen3.trans hws2Len, hmem3, ?_⟩
      intro m hm
      rw [hget3 m (by rw [hws2Len]; exact hm)]
      by_cases hIn : k0 + 1 ≤ m ∧ m < c - 1
      · rw [if_pos hIn, if_pos hIn, hws2Other m hm (by omega), hws2Other (m + 1) (by omega) (by omega)]
      · rw [if_neg hIn, if_neg hIn]
    · have hnil : intRange (int ((k0 + 1 + 1 : Nat) : Int)) (int ((c - 1 : Nat) : Int)) = [] := by
        unfold intRange
        rw [packedInt_val (k0 + 1 + 1) (by omega), packedInt_val (c - 1) (by omega)]
        have hz : (((c - 1 : Nat) : Int) - ((k0 + 1 + 1 : Nat) : Int) + 1).toNat = 0 := by omega
        rw [hz]; rfl
      refine ⟨s2, slots2, ws2, by rw [hnil]; rfl, hv2, hcont2, hws2Len, hmem2, ?_⟩
      intro m _; rw [if_neg (by omega)]
  obtain ⟨s3, slots3, ws3, hrun3, hv3, hcont3, hws3Len, hmem3, hws3Get⟩ := hstep3
  have hmodVal : (mod64 B.len).val = (n % 64 : Nat) := by
    rw [scalar_mod64_val]; change B.len.val % 64 = (n % 64 : Nat); omega
  have hmod1 : (mod64 B.len == int 1) = decide (n % 64 = 1) := by
    apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h; have := congrArg Subtype.val h; rw [hmodVal] at this; change (n % 64 : Int) = 1 at this; omega
    · intro h; apply Subtype.ext; rw [hmodVal]; change (n % 64 : Int) = 1; omega
  have hstep4 : ∃ (after : Heap) (size' : I64) (slots' : List (Option U64)) (ws' : List U64),
      (∀ (cont : Unit → BitMutationM BitVector),
        ((if (mod64 B.len == int 1) = true then do
            let r ← deleteChunkEnd B.chunks (int 1)
            cont r
          else do
            let len3 ← mutableLength B.chunks
            if len3 > int ((k0 + 1 : Nat) : Int) then
              let last ← mutableLength B.chunks
              let g ← mutableGet B.chunks last
              let r ← mutableSet B.chunks (lshr_int g (int 1)) last
              cont r
            else cont ()) : BitMutationM BitVector).run s3 = (cont ()).run after) ∧
      VecAt after B.chunks mem off size' slots' ∧
      after.contents B.chunks = ws'.map some ∧
      ws'.length = (if n % 64 = 1 then c - 1 else c) ∧
      (∀ sl ∈ after.memories, sl.length < 2 ^ 60) ∧
      (∀ m, m < ws'.length → ∀ b, b < 64 →
        packedBit (ws'.getD m (u64 0)) b =
          if m < k0 then packedBit (ws.getD m (u64 0)) b
          else if m = k0 then
            if b < j0 then packedBit wOldK b
            else if b < 63 then packedBit wOldK (b + 1)
            else if k0 + 1 < c then packedBit (ws.getD (k0 + 1) (u64 0)) 0 else false
          else if m < c - 1 then
            if b = 63 then packedBit (ws.getD (m + 1) (u64 0)) 0 else packedBit (ws.getD m (u64 0)) (b + 1)
          else
            if b = 63 then false else packedBit (ws.getD m (u64 0)) (b + 1)) := by
    by_cases hm1 : n % 64 = 1
    · obtain ⟨s4, slots4, hdel, hv4, hcont4', hmem4⟩ :=
        deleteChunkEnd_vecAt s3 B.chunks mem off size slots3 hv3 hmem3 (int 1)
          (by decide) (by omega) (by omega)
      have hcont4 : s4.contents B.chunks = (ws3.take (c - 1)).map some := by
        rw [hcont4', hcont3, ← List.map_take]; congr 2; omega
      have hlen4 : (ws3.take (c - 1)).length = c - 1 := by
        rw [List.length_take, hws3Len, Nat.min_eq_left (by omega)]
      refine ⟨s4, size - int 1, slots4, ws3.take (c - 1), ?_, hv4, hcont4,
        by rw [if_pos hm1, hlen4], hmem4, ?_⟩
      · intro cont
        rw [hmod1, decide_eq_true hm1, if_pos rfl, shape_run_bind, hdel]
      · intro m hm b hb
        have hmc : m < c - 1 := by rw [hlen4] at hm; exact hm
        have htake : (ws3.take (c - 1)).getD m (u64 0) = ws3.getD m (u64 0) := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hmc]
        rw [htake, hws3Get m (by omega)]
        by_cases hlt : m < k0
        · rw [if_neg (by omega), if_pos hlt, hws2Other m (by omega) (by omega)]
        · by_cases heq : m = k0
          · subst heq; rw [if_neg (by omega), if_neg hlt, if_pos rfl]; exact hws2K b hb
          · rw [if_pos (by omega), if_neg hlt, if_neg heq, if_pos hmc]
            exact packedBit_carryRight _ _ b hb
    · have hlen3 : (mutableLength B.chunks).run s3 = (.ok size, s3) := mutableLength_run s3 B.chunks _ hv3.1
      by_cases hgt : k0 + 1 < c
      · have hszEq : size = int (((c - 1) + 1 : Nat) : Int) := by
          apply Subtype.ext; rw [packedInt_val (c - 1 + 1) (by omega)]; omega
        have hgetL := vecAt_read_word hv3 hcont3 (c - 1) (by rw [hws3Len]; omega)
        rw [← hszEq] at hgetL
        let wLast := lshr_int (ws3.getD (c - 1) (u64 0)) (int 1)
        obtain ⟨s4, slots4, hsetL, hv4, hcont4, hmem4⟩ :=
          vecAt_write_word hv3 hcont3 hmem3 (c - 1) (by rw [hws3Len]; omega) wLast
        rw [← hszEq] at hsetL
        refine ⟨s4, size, slots4, ws3.set (c - 1) wLast, ?_, hv4, hcont4,
          by rw [if_neg hm1, List.length_set, hws3Len], hmem4, ?_⟩
        · intro cont
          rw [hmod1, decide_eq_false hm1, if_neg (by decide), shape_run_bind, hlen3]; dsimp only
          rw [if_pos (hkCmp.mpr hgt), shape_run_bind, hlen3]; dsimp only
          rw [shape_run_bind, hgetL]; dsimp only
          rw [shape_run_bind, hsetL]
        · intro m hm b hb
          have hmc : m < c := by rw [List.length_set, hws3Len] at hm; exact hm
          rw [dequeWordGetSet ws3 (c - 1) m wLast (by rw [hws3Len]; omega)]
          by_cases hlast : c - 1 = m
          · subst hlast
            rw [if_pos rfl, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            dsimp only [wLast]
            rw [hws3Get (c - 1) (by omega), if_neg (by omega), hws2Other (c - 1) (by omega) (by omega)]
            exact packedBit_lshr1 _ b hb
          · rw [if_neg hlast, hws3Get m hmc]
            by_cases hlt : m < k0
            · rw [if_neg (by omega), if_pos hlt, hws2Other m hmc (by omega)]
            · by_cases heq : m = k0
              · subst heq; rw [if_neg (by omega), if_neg hlt, if_pos rfl]; exact hws2K b hb
              · rw [if_pos (by omega), if_neg hlt, if_neg heq, if_pos (by omega)]
                exact packedBit_carryRight _ _ b hb
      · refine ⟨s3, size, slots3, ws3, ?_, hv3, hcont3, by rw [if_neg hm1, hws3Len], hmem3, ?_⟩
        · intro cont
          rw [hmod1, decide_eq_false hm1, if_neg (by decide), shape_run_bind, hlen3]; dsimp only
          rw [if_neg (fun h => hgt (hkCmp.mp h))]
        · intro m hm b hb
          have hmc : m < c := by rw [hws3Len] at hm; exact hm
          rw [hws3Get m hmc, if_neg (by omega)]
          by_cases hlt : m < k0
          · rw [if_pos hlt, hws2Other m hmc (by omega)]
          · have heq : m = k0 := by omega
            subst heq; rw [if_neg hlt, if_pos rfl]; exact hws2K b hb
  obtain ⟨after, size', slots', ws', hrun4, hv', hcont', hws'Len, hmem', hws'Bits⟩ := hstep4
  have hfullRun : (JuliaLean.base.bitarray.Models1Group16.deleteAtInt B i).run s =
      (.ok { B with len := B.len - int 1 }, after) := by
    unfold JuliaLean.base.bitarray.Models1Group16.deleteAtInt
    rw [hchunks]
    rw [shape_run_bind, hgetK0]; dsimp only
    rw [shape_run_bind, hgetK0]; dsimp only
    rw [shape_run_bind, hsetK1]; dsimp only
    rw [hrun2]
    rw [shape_run_bind, hlen2]; dsimp only
    rw [shape_run_bind, hrun3]; dsimp only
    exact hrun4 (fun _ => pure { B with len := B.len - int 1 })
  let B' : BitVector := { B with len := B.len - int 1 }
  have hws'Room : (n - 1 + 63) / 64 ≤ ws'.length := by
    rw [hws'Len]; split <;> omega
  have hbitEq : ∀ p < n - 1, Models1Group16.bitAt after B' p =
      if p < idx then Models1Group16.bitAt s B p else Models1Group16.bitAt s B (p + 1) := by
    intro p hp
    have hpc : p / 64 < ws'.length := by omega
    have hpSome' : (after.contents B'.chunks)[p / 64]? = some (some (ws'.getD (p / 64) (u64 0))) := by
      change (after.contents B.chunks)[p / 64]? = _
      rw [hcont', List.getElem?_map, List.getElem?_eq_getElem hpc, List.getElem_eq_getD]; rfl
    rw [bitAt_of_some (N := 1) after B' p _ hpSome', hws'Bits (p / 64) hpc (p % 64) (Nat.mod_lt _ (by decide))]
    have holdBit (q : Nat) (hq : q < n) :
        Models1Group16.bitAt s B q = packedBit (ws.getD (q / 64) (u64 0)) (q % 64) := by
      have hqc : q / 64 < c := by omega
      have hqSome : (s.contents B.chunks)[q / 64]? = some (some (ws.getD (q / 64) (u64 0))) := by
        rw [hcont, List.getElem?_map, List.getElem?_eq_getElem hqc, List.getElem_eq_getD]; rfl
      exact bitAt_of_some (N := 1) s B q _ hqSome
    by_cases hltI : p < idx
    · rw [if_pos hltI, holdBit p (by omega)]
      by_cases hltK : p / 64 < k0
      · rw [if_pos hltK]
      · have heqK : p / 64 = k0 := by dsimp only [k0] at *; omega
        have hltJ : p % 64 < j0 := by dsimp only [k0, j0] at *; omega
        rw [if_neg hltK, if_pos heqK, if_pos hltJ, heqK]
    · rw [if_neg hltI, holdBit (p + 1) (by omega)]
      have hgeK : ¬ p / 64 < k0 := by dsimp only [k0] at *; omega
      rw [if_neg hgeK]
      by_cases heqK : p / 64 = k0
      · rw [if_pos heqK, if_neg (by dsimp only [k0, j0] at *; omega)]
        by_cases h63 : p % 64 < 63
        · rw [if_pos h63, show (p + 1) / 64 = k0 by omega, show (p + 1) % 64 = p % 64 + 1 by omega]
        · have hp63 : p % 64 = 63 := by omega
          have hk1 : k0 + 1 < c := by omega
          rw [if_neg h63, if_pos hk1, show (p + 1) / 64 = k0 + 1 by omega, show (p + 1) % 64 = 0 by omega]
      · rw [if_neg heqK]
        by_cases hltLast : p / 64 < c - 1
        · rw [if_pos hltLast]
          by_cases hp63 : p % 64 = 63
          · rw [if_pos hp63, show (p + 1) / 64 = p / 64 + 1 by omega, show (p + 1) % 64 = 0 by omega]
          · rw [if_neg hp63, show (p + 1) / 64 = p / 64 by omega, show (p + 1) % 64 = p % 64 + 1 by omega]
        · rw [if_neg hltLast]
          have hp63 : p % 64 ≠ 63 := by omega
          rw [if_neg hp63, show (p + 1) / 64 = p / 64 by omega, show (p + 1) % 64 = p % 64 + 1 by omega]
  refine ⟨after, hfullRun, hsubLen, ?_, ?_⟩
  · apply List.ext_getElem
    · simp only [Models1Group16.bits, List.length_map, List.length_range, List.length_eraseIdx, hsubLen]
      rw [if_pos hidxLt]; omega
    · intro p hp1 hp2
      have hpn : p < n - 1 := by
        simp only [Models1Group16.bits, List.length_map, List.length_range, hsubLen] at hp1
        dsimp only [n]; omega
      simp only [Models1Group16.bits, List.getElem_map, List.getElem_range]
      rw [List.getElem_eraseIdx]
      simp only [List.getElem_map, List.getElem_range]
      exact hbitEq p hpn
  · intro hpack
    have hpackLen : c = (n + 63) / 64 := by
      have h1 := hpack.2.1; rw [hcont, List.length_map] at h1; exact h1
    have hnewLen : ws'.length = (n - 1 + 63) / 64 := by
      rw [hws'Len, hpackLen]; split <;> omega
    have hread' : Readable after B' := by
      refine ⟨hv'.valid, by change 0 ≤ (B.len - int 1).val; omega, h.2.2.1,
        by simp [bitArraySizeRanked, B'],
        by intro d hd; simp only [bitArraySizeRanked, B', ite_true, List.mem_singleton] at hd; subst hd; omega,
        by intro hne; exact False.elim (hne rfl),
        by simp [bitArraySizeRanked, B'],
        by rw [hcont', List.length_map, hnewLen]; change ((B.len - int 1).val.toNat + 63) / 64 ≤ _; rw [hsubLen]; dsimp only [n]; omega,
        by intro cell hcell; rw [hcont', List.mem_map] at hcell; obtain ⟨_, _, rfl⟩ := hcell; rfl,
        hmem'⟩
    refine ⟨hread', by rw [hcont', List.length_map, hnewLen]; change _ = ((B.len - int 1).val.toNat + 63) / 64; rw [hsubLen]; dsimp only [n]; omega, ?_⟩
    intro w hlast hmod
    have hremEq : B'.len.val.toNat = n - 1 := by change (B.len - int 1).val.toNat = n - 1; rw [hsubLen]; dsimp only [n]; omega
    rw [hremEq] at hmod ⊢
    have hnotMod1 : n % 64 ≠ 1 := by omega
    have hws'Pos : 0 < ws'.length := by rw [hnewLen]; omega
    have hcEq : ws'.length = c := by rw [hws'Len, if_neg hnotMod1]
    have hwEq : w = ws'.getD (c - 1) (u64 0) := by
      rw [hcont', List.getLast?_map] at hlast
      have hgl : ws'.getLast? = some (ws'[ws'.length - 1]'(by omega)) := List.getLast?_eq_getElem? .. |>.trans (List.getElem?_eq_getElem (by omega))
      rw [hgl] at hlast
      have h1 := Option.some.inj (Option.some.inj hlast)
      rw [← h1, List.getElem_eq_getD (fallback := u64 0), hcEq]
    rw [hwEq, u64_lt_pow_iff _ ((n - 1) % 64) (Nat.mod_lt _ (by decide))]
    intro b hrb hb64
    rw [hws'Bits (c - 1) (by omega) b hb64]
    have holdZero : ∀ b', n % 64 ≠ 0 → n % 64 ≤ b' → b' < 64 → packedBit (ws.getD (c - 1) (u64 0)) b' = false := by
      intro b' hnm0 hge hb'
      have hgl : (s.contents B.chunks).getLast? = some (some (ws.getD (c - 1) (u64 0))) := by
        rw [hcont, List.getLast?_map, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
          List.getElem_eq_getD (fallback := u64 0)]; rfl
      exact (u64_lt_pow_iff _ (n % 64) (Nat.mod_lt _ (by decide))).mp (hpack.2.2 _ hgl hnm0) b' hge hb'
    by_cases hke : c - 1 = k0
    · rw [if_neg (by omega), if_pos hke]
      have hgeJ : ¬ b < j0 := by dsimp only [k0, j0] at *; omega
      rw [if_neg hgeJ]
      by_cases h63 : b < 63
      · rw [if_pos h63]; dsimp only [wOldK]; rw [← hke]
        by_cases hnm0 : n % 64 = 0
        · exfalso; omega
        · exact holdZero (b + 1) hnm0 (by omega) (by omega)
      · rw [if_neg h63, if_neg (by omega)]
    · rw [if_neg (by omega), if_neg hke, if_neg (by omega)]
      by_cases h63 : b = 63
      · rw [if_pos h63]
      · rw [if_neg h63]
        by_cases hnm0 : n % 64 = 0
        · exfalso; omega
        · exact holdZero (b + 1) hnm0 (by omega) (by omega)

/-- Full-tier proof of `Models1Group16.DeleteAtMachineContract`. -/
theorem deleteAtMachine_proof {t : IntTy} (s : Heap) (B : BitVector) (i : JInt t)
    (h : Readable s B) :
    let result := (JuliaLean.base.bitarray.Models1Group16.deleteAtMachine B i).run s
    if ¬ FitsNative i.val then result.1 = .error .inexact ∧ result.2 = s
    else if i.val < 1 ∨ B.len.val < i.val then
      result.1 = .error .bounds ∧ result.2 = s
    else
      match result.1 with
      | .ok updated =>
          updated.chunks = B.chunks ∧ updated.len.val = B.len.val - 1 ∧
          updated.dims = B.dims ∧
          bits result.2 updated = (bits s B).eraseIdx (i.val - 1).toNat ∧
          (Packed s B → Packed result.2 updated)
      | .error _ => False := by
  dsimp only
  by_cases hf : FitsNative i.val
  · rw [if_neg (fun h => h hf)]
    have hiv : (int i.val).val = i.val := by
      apply wrapInt_of_inRange .i64
      rcases hf with ⟨hl, hu⟩; change -(2 : Int)^63 ≤ i.val ∧ i.val ≤ (2 : Int)^63 - 1; exact ⟨hl, by omega⟩
    by_cases hob : i.val < 1 ∨ B.len.val < i.val
    · rw [if_pos hob]
      have hcond : ¬ (int 1 ≤ int i.val ∧ int i.val ≤ B.len) := by
        intro ⟨h1, h2⟩
        have h1' : (1 : Int) ≤ (int i.val).val := h1
        have h2' : (int i.val).val ≤ B.len.val := h2
        rw [hiv] at h1' h2'; omega
      have hrun : (JuliaLean.base.bitarray.Models1Group16.deleteAtMachine B i).run s = (.error .bounds, s) := by
        unfold JuliaLean.base.bitarray.Models1Group16.deleteAtMachine
        rw [shape_run_bind, nativeInteger_run i s, if_pos hf]; dsimp only
        simp only [hcond, decide_false, Bool.not_false, ite_true, shape_run_bind, shape_run_throw]
      rw [hrun]; exact ⟨rfl, rfl⟩
    · rw [if_neg hob]
      have hcond : int 1 ≤ int i.val ∧ int i.val ≤ B.len := by
        change (1 : Int) ≤ (int i.val).val ∧ (int i.val).val ≤ B.len.val
        rw [hiv]; omega
      obtain ⟨after, hdel, hlen, hbits, hpack⟩ := deleteAtInt_run s B (int i.val) h (by omega) (by omega)
      have hrun : (JuliaLean.base.bitarray.Models1Group16.deleteAtMachine B i).run s =
          (.ok { B with len := B.len - int 1 }, after) := by
        unfold JuliaLean.base.bitarray.Models1Group16.deleteAtMachine
        rw [shape_run_bind, nativeInteger_run i s, if_pos hf]; dsimp only
        simp only [hcond, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
        exact hdel
      rw [hrun]; rw [hiv] at hbits
      exact ⟨rfl, hlen, rfl, hbits, hpack⟩
  · rw [if_pos hf]
    have hrun : (JuliaLean.base.bitarray.Models1Group16.deleteAtMachine B i).run s = (.error .inexact, s) := by
      unfold JuliaLean.base.bitarray.Models1Group16.deleteAtMachine
      rw [shape_run_bind, nativeInteger_run i s, if_neg hf]
    rw [hrun]; exact ⟨rfl, rfl⟩

/-- Full-tier proof of `Models1Group16.SpliceMachineContract`. -/
theorem spliceMachine_proof {t : IntTy} (s : Heap) (B : BitVector) (i : JInt t)
    (h : Readable s B) :
    let result := (JuliaLean.base.bitarray.Models1Group16.spliceMachine B i).run s
    if ¬ FitsNative i.val then result.1 = .error .inexact ∧ result.2 = s
    else if i.val < 1 ∨ B.len.val < i.val then
      result.1 = .error .bounds ∧ result.2 = s
    else
      match result.1 with
      | .ok (updated, removed) =>
          removed = Models1Group16.bitAt s B (i.val - 1).toNat ∧
          updated.chunks = B.chunks ∧ updated.len.val = B.len.val - 1 ∧
          updated.dims = B.dims ∧
          bits result.2 updated = (bits s B).eraseIdx (i.val - 1).toNat ∧
          (Packed s B → Packed result.2 updated)
      | .error _ => False := by
  dsimp only
  by_cases hf : FitsNative i.val
  · rw [if_neg (fun h => h hf)]
    have hiv : (int i.val).val = i.val := by
      apply wrapInt_of_inRange .i64
      rcases hf with ⟨hl, hu⟩; change -(2 : Int)^63 ≤ i.val ∧ i.val ≤ (2 : Int)^63 - 1; exact ⟨hl, by omega⟩
    by_cases hob : i.val < 1 ∨ B.len.val < i.val
    · rw [if_pos hob]
      have hcond : ¬ (int 1 ≤ int i.val ∧ int i.val ≤ B.len) := by
        intro ⟨h1, h2⟩
        have h1' : (1 : Int) ≤ (int i.val).val := h1
        have h2' : (int i.val).val ≤ B.len.val := h2
        rw [hiv] at h1' h2'; omega
      have hrun : (JuliaLean.base.bitarray.Models1Group16.spliceMachine B i).run s = (.error .bounds, s) := by
        unfold JuliaLean.base.bitarray.Models1Group16.spliceMachine
        rw [shape_run_bind, nativeInteger_run i s, if_pos hf]; dsimp only
        simp only [hcond, decide_false, Bool.not_false, ite_true, shape_run_bind, shape_run_throw]
      rw [hrun]; exact ⟨rfl, rfl⟩
    · rw [if_neg hob]
      have hcond : int 1 ≤ int i.val ∧ int i.val ≤ B.len := by
        change (1 : Int) ≤ (int i.val).val ∧ (int i.val).val ≤ B.len.val
        rw [hiv]; omega
      obtain ⟨mem, off, size, slots, hv⟩ := validVector_vecAt h.1
      obtain ⟨ws, hcont⟩ := contents_all_some_words h.2.2.2.2.2.2.2.2.1
      let idx := (i.val - 1).toNat
      have hBLenBound := ival_bounds B.len
      have hidxLt : idx < B.len.val.toNat := by dsimp only [idx]; omega
      have hroom : (B.len.val.toNat + 63) / 64 ≤ ws.length := by
        have hr := h.2.2.2.2.2.2.2.1; rw [hcont, List.length_map] at hr; exact hr
      have hkLt : idx / 64 < ws.length := by omega
      have hiNat : int i.val = int ((idx + 1 : Nat) : Int) := by
        apply Subtype.ext; rw [hiv, packedInt_val (idx + 1) (by omega)]; dsimp only [idx]; omega
      have hgetBit : (JuliaLean.base.bitarray.Models1Group16.getBit B (int i.val)).run s =
          (.ok (Models1Group16.bitAt s B idx), s) := by
        unfold JuliaLean.base.bitarray.Models1Group16.getBit bitArrayGetIndex
          JuliaLean.base.bitarray.Models1Group16.checkBounds
        rw [checkindexOneTo_iff B.len (int i.val) h.2.1, hiv, decide_eq_true (by omega)]
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, shape_run_bind, shape_run_pure]
        rw [hiNat]
        have hread := vecAt_read_word hv hcont (idx / 64) hkLt
        have hrun := scalar_internal_read_run s B.chunks (int ((idx + 1 : Nat) : Int))
          (int ((idx / 64 + 1 : Nat) : Int)) (int ((idx % 64 : Nat) : Int))
          (ws.getD (idx / 64) (u64 0)) (scalar_chunks_nat idx (by omega)) hread
        rw [hrun, scalar_mask_test _ (idx % 64) (Nat.mod_lt _ (by decide))]
        have hsome : (s.contents B.chunks)[idx / 64]? = some (some (ws.getD (idx / 64) (u64 0))) := by
          rw [hcont, List.getElem?_map, List.getElem?_eq_getElem hkLt, List.getElem_eq_getD]; rfl
        have hbit := bitAt_of_some (N := 1) s B idx _ hsome
        exact congrArg (fun b => (Except.ok b, s)) hbit.symm
      obtain ⟨after, hdelRun, hlen, hbits, hpack⟩ := deleteAtInt_run s B (int i.val) h (by omega) (by omega)
      have hrun : (JuliaLean.base.bitarray.Models1Group16.spliceMachine B i).run s =
          (.ok ({ B with len := B.len - int 1 }, Models1Group16.bitAt s B idx), after) := by
        unfold JuliaLean.base.bitarray.Models1Group16.spliceMachine
        rw [shape_run_bind, nativeInteger_run i s, if_pos hf]; dsimp only
        simp only [hcond, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
        rw [shape_run_bind, hgetBit]; dsimp only
        rw [shape_run_bind, hdelRun]; rfl
      rw [hrun]; rw [hiv] at hbits
      exact ⟨rfl, rfl, hlen, rfl, hbits, hpack⟩
  · rw [if_pos hf]
    have hrun : (JuliaLean.base.bitarray.Models1Group16.spliceMachine B i).run s = (.error .inexact, s) := by
      unfold JuliaLean.base.bitarray.Models1Group16.spliceMachine
      rw [shape_run_bind, nativeInteger_run i s, if_neg hf]
    rw [hrun]; exact ⟨rfl, rfl⟩

private def scalarGrowthPhase (B : BitVector) : BitMutationM Unit :=
  if (mod64 B.len == int 0) = true then do
    growChunkVector B.chunks (int 1)
    mutableSet B.chunks (u64 0) (← mutableLength B.chunks)
  else pure ()

private theorem growIfMod64Zero (s : Heap) (B : BitVector) (mem : Nat) (off size : I64)
    (slots : List (Option U64)) (ws : List U64)
    (hv : VecAt s B.chunks mem off size slots)
    (hcont : s.contents B.chunks = ws.map some)
    (hmem : ∀ sl ∈ s.memories, sl.length < 2 ^ 60)
    (hB0 : 0 ≤ B.len.val)
    (hCapReas : slots.length ≤ 2 ^ 31)
    (hSizeReas : size.val.natAbs ≤ 2 ^ 31) :
    ∃ (s1 : Heap) (mem1 : Nat) (off1 size1 : I64) (slots1 : List (Option U64)) (ws1 : List U64),
      (scalarGrowthPhase B).run s = (.ok (), s1) ∧
      VecAt s1 B.chunks mem1 off1 size1 slots1 ∧
      s1.contents B.chunks = ws1.map some ∧
      ws1 = (if B.len.val.toNat % 64 = 0 then ws ++ [u64 0] else ws) ∧
      (∀ sl ∈ s1.memories, sl.length < 2 ^ 60) := by
  have h1 := int_one_val
  let n := B.len.val.toNat
  have hwsLen : ws.length = size.val.toNat := by
    have h1' := congrArg List.length hcont
    rw [hv.contents, vwWindow_length hv, List.length_map] at h1'; exact h1'.symm
  have hSizeLe : size.val.toNat ≤ 2 ^ 31 := by have := hv.2.2.2.1; omega
  have hmodVal : (mod64 B.len).val = (n % 64 : Nat) := by
    rw [scalar_mod64_val]; change B.len.val % 64 = (n % 64 : Nat); omega
  have hmod0 : (mod64 B.len == int 0) = decide (n % 64 = 0) := by
    apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro he; have := congrArg Subtype.val he; rw [hmodVal] at this; change (n % 64 : Int) = 0 at this; omega
    · intro he; apply Subtype.ext; rw [hmodVal]; change (n % 64 : Int) = 0; omega
  by_cases hm0 : n % 64 = 0
  · obtain ⟨mid, mem1, off1, slots1, hgrow, hvMid, hszAdd, htake, hmemMid⟩ :=
      growChunkOne_vecAt s B.chunks mem off size slots hv hmem (by omega) (by omega)
    have hmidLen : (mid.contents B.chunks).length = ws.length + 1 := by
      have := hv.2.2.2.1
      rw [hvMid.contents, vwWindow_length hvMid, hszAdd]; omega
    have hlenMid : (mutableLength B.chunks).run mid = (.ok (size + int 1), mid) :=
      mutableLength_run mid B.chunks _ hvMid.1
    have hszPos : 1 ≤ (size + int 1).val := by rw [hszAdd]; have := hv.2.2.2.1; omega
    have hsetLast := vwSet_run mid B.chunks mem1 off1 (size + int 1) slots1 hvMid
      (size + int 1) ⟨hszPos, Int.le_refl _⟩ (u64 0)
    let pos := (off1.val - 1 + (size + int 1).val - 1).toNat
    let s1 : Heap := { mid with memories := mid.memories.set mem1 (slots1.set pos (some (u64 0))) }
    have hv1 : VecAt s1 B.chunks mem1 off1 (size + int 1) (slots1.set pos (some (u64 0))) :=
      hvMid.set pos (some (u64 0))
    have hcont1 : s1.contents B.chunks = (ws ++ [u64 0]).map some := by
      rw [hv1.contents, vwWindow_set slots1 off1 (size + int 1) (size + int 1) (some (u64 0))
        hvMid.2.2.1 hszPos, ← hvMid.contents]
      have hidx : ((size + int 1).val - 1).toNat = ws.length := by
        have := hv.2.2.2.1; rw [hszAdd]; omega
      rw [hidx, List.map_append, List.map_singleton]
      exact list_set_last _ _ ws.length (some (u64 0)) hmidLen (by rwa [← hwsLen, hcont] at htake)
    have hmem1 : ∀ sl ∈ s1.memories, sl.length < 2 ^ 60 := by
      intro sl hsl
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hsl
      have hidxM : idx < mid.memories.length := by simpa only [s1, List.length_set] using hidx
      by_cases he : mem1 = idx
      · subst he
        have hge : (s1.memories)[mem1]'hidx = slots1.set pos (some (u64 0)) := List.getElem_set_self hidx
        rw [hge, List.length_set]; exact hmemMid slots1 (List.mem_of_getElem? hvMid.2.1)
      · have hge : (s1.memories)[idx]'hidx = (mid.memories)[idx]'hidxM := List.getElem_set_ne he hidx
        rw [hge]; exact hmemMid _ (List.getElem_mem hidxM)
    refine ⟨s1, mem1, off1, size + int 1, slots1.set pos (some (u64 0)), ws ++ [u64 0],
      ?_, hv1, hcont1, by rw [if_pos hm0], hmem1⟩
    unfold scalarGrowthPhase
    rw [hmod0, decide_eq_true hm0, if_pos rfl, shape_run_bind, hgrow]; dsimp only
    rw [shape_run_bind, hlenMid]; dsimp only
    exact hsetLast
  · refine ⟨s, mem, off, size, slots, ws, ?_, hv, hcont, by rw [if_neg hm0], hmem⟩
    unfold scalarGrowthPhase
    rw [hmod0, decide_eq_false hm0, if_neg (by decide)]; rfl

private def scalarFrontTail (B : BitVector) (value : Bool) : BitMutationM BitVector := do
  let B : BitVector := { B with len := B.len + int 1 }
  if B.len == int 1 then
    mutableSet B.chunks (u64 (if value then 1 else 0)) (int 1)
    return B
  for i in (intRange (int 2) (← mutableLength B.chunks)).reverse do
    let current ← mutableGet B.chunks i
    let previous ← mutableGet B.chunks (i - int 1)
    mutableSet B.chunks (or_int (shl_int current (int 1)) (lshr_int previous (int 63))) i
  let first ← mutableGet B.chunks (int 1)
  mutableSet B.chunks (or_int (u64 (if value then 1 else 0)) (shl_int first (int 1))) (int 1)
  return B

private theorem pushFirst_factor (B : BitVector) (item : JuliaLean.base.bitarray.Models1Group16.ScalarItem) :
    JuliaLean.base.bitarray.Models1Group16.pushFirstScalar B item = (do
      let value ← JuliaLean.base.bitarray.Models1Group16.scalarToBool item
      scalarGrowthPhase B
      scalarFrontTail B value) := by
  by_cases h : (mod64 B.len == int 0) = true <;>
    simp only [JuliaLean.base.bitarray.Models1Group16.pushFirstScalar, bitVectorPushfirst,
      scalarGrowthPhase, scalarFrontTail, h, ite_true, Bool.false_eq_true, ite_false,
      bind_assoc, pure_bind]

private theorem pushFirst_from (B outB : BitVector)
    (item : JuliaLean.base.bitarray.Models1Group16.ScalarItem) (value : Bool)
    (s grown out : Heap)
    (hc : (JuliaLean.base.bitarray.Models1Group16.scalarToBool item).run s = (.ok value, s))
    (hg : (scalarGrowthPhase B).run s = (.ok (), grown))
    (ht : (scalarFrontTail B value).run grown = (.ok outB, out)) :
    (JuliaLean.base.bitarray.Models1Group16.pushFirstScalar B item).run s = (.ok outB, out) := by
  rw [pushFirst_factor]
  simp only [shape_run_bind, hc, hg, ht]

private theorem scalarFrontTailOneFrom (B : BitVector) (value : Bool) (s out : Heap)
    (hlen : (B.len + int 1 == int 1) = true)
    (hs : (mutableSet B.chunks (u64 (if value then 1 else 0)) (int 1)).run s = (.ok (), out)) :
    (scalarFrontTail B value).run s = (.ok ({ B with len := B.len + int 1 } : BitVector), out) := by
  simp only [scalarFrontTail, hlen, ite_true, shape_run_bind, hs, shape_run_pure]
  rfl

private theorem scalarFrontTailLongFrom (B : BitVector) (value : Bool)
    (s shifted out : Heap) (nc : I64) (first : U64)
    (hlen : (B.len + int 1 == int 1) = false)
    (hl : (mutableLength B.chunks).run s = (.ok nc, s))
    (hloop : (forIn (intRange (int 2) nc).reverse PUnit.unit (fun i _ => do
      let current ← mutableGet B.chunks i
      let previous ← mutableGet B.chunks (i - int 1)
      mutableSet B.chunks (or_int (shl_int current (int 1)) (lshr_int previous (int 63))) i
      pure (ForInStep.yield PUnit.unit))).run s = (.ok PUnit.unit, shifted))
    (hf : (mutableGet B.chunks (int 1)).run shifted = (.ok first, shifted))
    (hs : (mutableSet B.chunks
      (or_int (u64 (if value then 1 else 0)) (shl_int first (int 1))) (int 1)).run shifted =
        (.ok (), out)) :
    (scalarFrontTail B value).run s = (.ok ({ B with len := B.len + int 1 } : BitVector), out) := by
  simp only [scalarFrontTail, hlen, Bool.false_eq_true, ite_false,
    shape_run_bind, hl, hloop, hf, hs, shape_run_pure]
  rfl

private def scalarInsertTail (B : BitVector) (i : I64) (value : Bool) : BitMutationM BitVector := do
  let Bc := B.chunks
  let (k, j) := getChunksId i
  let B : BitVector := { B with len := B.len + int 1 }
  for t in (intRange (k + int 1) (← mutableLength Bc)).reverse do
    let current ← mutableGet Bc t
    let previous ← mutableGet Bc (t - int 1)
    mutableSet Bc (or_int (shl_int current (int 1)) (lshr_int previous (int 63))) t
  let maskAfter := shl_int u64Max j
  let maskBefore := not_int maskAfter
  let before ← mutableGet Bc k
  let after ← mutableGet Bc k
  mutableSet Bc
    (or_int (and_int maskBefore before) (shl_int (and_int maskAfter after) (int 1))) k
  let _ ← JuliaLean.base.bitarray.Models1Group16.setBit B value i
  pure B

private theorem insertIntScalar_factor (B : BitVector) (i : I64)
    (item : JuliaLean.base.bitarray.Models1Group16.ScalarItem) :
    JuliaLean.base.bitarray.Models1Group16.insertIntScalar B i item = (do
      let i ← JuliaLean.base.bitarray.Models1Group16.nativeInteger i
      if !(int 1 ≤ i ∧ i ≤ B.len + int 1) then throw .bounds
      let value ← JuliaLean.base.bitarray.Models1Group16.scalarToBool item
      scalarGrowthPhase B
      scalarInsertTail B i value) := by
  by_cases h : (mod64 B.len == int 0) = true <;>
    simp only [JuliaLean.base.bitarray.Models1Group16.insertIntScalar,
      scalarGrowthPhase, scalarInsertTail, h, ite_true, Bool.false_eq_true, ite_false,
      bind_assoc, pure_bind]

private theorem insertIntScalar_from (B outB : BitVector) (i : I64)
    (item : JuliaLean.base.bitarray.Models1Group16.ScalarItem) (value : Bool)
    (s grown out : Heap)
    (hnat : (JuliaLean.base.bitarray.Models1Group16.nativeInteger i).run s = (.ok i, s))
    (hi : int 1 ≤ i ∧ i ≤ B.len + int 1)
    (hc : (JuliaLean.base.bitarray.Models1Group16.scalarToBool item).run s = (.ok value, s))
    (hg : (scalarGrowthPhase B).run s = (.ok (), grown))
    (ht : (scalarInsertTail B i value).run grown = (.ok outB, out)) :
    (JuliaLean.base.bitarray.Models1Group16.insertIntScalar B i item).run s = (.ok outB, out) := by
  rw [insertIntScalar_factor]
  simp only [shape_run_bind, hnat, hi, and_self, decide_true, Bool.not_true,
    Bool.false_eq_true, ite_false, hc, hg, ht]

private theorem scalarInsertTailFrom (B : BitVector) (i chunk bit nc : I64) (value : Bool)
    (word : U64) (s shifted prepared out : Heap)
    (ha : getChunksId i = (chunk, bit))
    (hl : (mutableLength B.chunks).run s = (.ok nc, s))
    (hloop : (forIn (intRange (chunk + int 1) nc).reverse PUnit.unit (fun t _ => do
      let current ← mutableGet B.chunks t
      let previous ← mutableGet B.chunks (t - int 1)
      mutableSet B.chunks (or_int (shl_int current (int 1)) (lshr_int previous (int 63))) t
      pure (ForInStep.yield PUnit.unit))).run s = (.ok PUnit.unit, shifted))
    (hget : (mutableGet B.chunks chunk).run shifted = (.ok word, shifted))
    (hmask : (mutableSet B.chunks
      (or_int (and_int (not_int (shl_int u64Max bit)) word)
        (shl_int (and_int (shl_int u64Max bit) word) (int 1))) chunk).run shifted =
          (.ok (), prepared))
    (hsetBit : (JuliaLean.base.bitarray.Models1Group16.setBit ({ B with len := B.len + int 1 } : BitVector) value i).run prepared =
      (.ok ({ B with len := B.len + int 1 } : BitVector), out)) :
    (scalarInsertTail B i value).run s = (.ok ({ B with len := B.len + int 1 } : BitVector), out) := by
  simp only [scalarInsertTail, ha]
  dsimp only [BitVector] at *
  simp only [shape_run_bind, hl, hloop, hget, hmask, hsetBit]
  rfl

private theorem insert_shift_and_set_word_bits (w : U64) (j0 : Nat) (value : Bool) (hj0Lt : j0 < 64) :
    let maskAfter := shl_int u64Max (int (j0 : Int))
    let maskBefore := not_int maskAfter
    let wShift := or_int (and_int maskBefore w) (shl_int (and_int maskAfter w) (int 1))
    ∀ b < 64,
      packedBit (scalar_set_word wShift j0 value) b =
        if b < j0 then packedBit w b else if b = j0 then value else packedBit w (b - 1) := by
  intro maskAfter maskBefore wShift b hb
  dsimp only [scalar_set_word]
  rw [scalar_set_word_bits wShift j0 b value hj0Lt hb]
  by_cases hbe : b = j0
  · subst hbe; simp only [ite_true, Nat.lt_irrefl, ite_false]
  · rw [if_neg hbe]
    dsimp only [wShift, maskBefore, maskAfter]
    rw [packedBit_or, dequePackedAnd, scalar_packedBit_not _ b hb,
      rangeSingleHighMaskBit j0 b (by omega) hb, packedBit_shl1 _ b hb]
    by_cases hlt : b < j0
    · rw [if_pos hlt, decide_eq_false (by omega : ¬ j0 ≤ b), Bool.not_false, Bool.true_and]
      by_cases hb0 : b = 0
      · subst hb0; simp only [ite_true, Bool.or_false]
      · rw [if_neg hb0, dequePackedAnd, rangeSingleHighMaskBit j0 (b - 1) (by omega) (by omega),
          decide_eq_false (by omega : ¬ j0 ≤ b - 1), Bool.false_and, Bool.or_false]
    · have hgt : j0 < b := by omega
      rw [if_neg hlt, if_neg hbe, decide_eq_true (by omega : j0 ≤ b), Bool.not_true,
        Bool.false_and, Bool.false_or, if_neg (by omega : b ≠ 0), dequePackedAnd,
        rangeSingleHighMaskBit j0 (b - 1) (by omega) (by omega),
        decide_eq_true (by omega : j0 ≤ b - 1), Bool.true_and]

/-- Reasonable-tier proof of `Models1Group16.PushFirstScalarContractReasonable`. -/
theorem pushFirstScalar_reasonable_proof (s : Heap) (B : BitVector)
    (item : JuliaLean.base.bitarray.Models1Group16.ScalarItem)
    (hs : HeapInput s) (hB : ArrayInput B) (h : Readable s B) :
    let result := (JuliaLean.base.bitarray.Models1Group16.pushFirstScalar B item).run s
    match (match item with
      | .boolean v => some v
      | .integer _ v => if v.val = 0 then some false else if v.val = 1 then some true else none) with
    | none => result.1 = .error .inexact ∧ result.2 = s
    | some value =>
        match result.1 with
        | .ok output =>
            output.chunks = B.chunks ∧ output.dims = B.dims ∧
            output.len.val = B.len.val + 1 ∧
            bits result.2 output = value :: bits s B ∧
            (Packed s B → Packed result.2 output)
        | .error _ => False := by
  dsimp only
  have h1 := int_one_val
  have hconv : (match item with
      | .boolean v => some v
      | .integer _ v => if v.val = 0 then some false else if v.val = 1 then some true else none) = none →
      (JuliaLean.base.bitarray.Models1Group16.scalarToBool item).run s = (.error .inexact, s) := by
    rw [scalarToBool_run item s]
    cases item with
    | boolean v => intro hc; cases hc
    | integer _ v =>
        by_cases h0 : v.val = 0
        · simp [h0]
        · by_cases h1' : v.val = 1
          · simp [h1']
          · simp [h0, h1']
  cases hval : (match item with
    | .boolean v => some v
    | .integer _ v => if v.val = 0 then some false else if v.val = 1 then some true else none) with
  | none =>
      have hrun : (JuliaLean.base.bitarray.Models1Group16.pushFirstScalar B item).run s = (.error .inexact, s) := by
        unfold JuliaLean.base.bitarray.Models1Group16.pushFirstScalar bitVectorPushfirst
        rw [shape_run_bind, hconv hval]
      rw [hrun]; exact ⟨rfl, rfl⟩
  | some value =>
      have hok : (JuliaLean.base.bitarray.Models1Group16.scalarToBool item).run s = (.ok value, s) := by
        rw [scalarToBool_run item s]
        cases item with
        | boolean v => simp only at hval; cases hval; rfl
        | integer _ v =>
            simp only at hval
            by_cases h0 : v.val = 0
            · simp only [h0, ite_true] at hval ⊢; cases hval; rfl
            · by_cases h1' : v.val = 1
              · simp only [h0, h1', ite_false, ite_true] at hval ⊢; cases hval; rfl
              · simp only [h0, h1', ite_false] at hval; cases hval
      obtain ⟨mem, off, size, slots, hv⟩ := validVector_vecAt h.1
      obtain ⟨ws, hcont⟩ := contents_all_some_words h.2.2.2.2.2.2.2.2.1
      have hmem := h.2.2.2.2.2.2.2.2.2
      have hLenReas : B.len.val.natAbs ≤ 2 ^ 31 := hB.2.2.1
      have hCapReas : slots.length ≤ 2 ^ 31 := by
        have h1' := (hs.2.2.1 slots (List.mem_of_getElem? hv.2.1)).1
        simpa only [ReasonableInt, Int.ofNat_eq_natCast, Int.natAbs_natCast] using h1'
      have hSizeReas : size.val.natAbs ≤ 2 ^ 31 :=
        (hs.2.2.2 _ (List.mem_of_getElem? hv.1)).2.2
      let n := B.len.val.toNat
      have hnLe : n ≤ 2 ^ 31 := by dsimp only [n]; have := h.2.1; omega
      have haddLen : (B.len + int 1).val = B.len.val + 1 := ival_add B.len (int 1) (by have := h.2.1; omega)
      obtain ⟨s1, mem1, off1, size1, slots1, ws1, hrun1, hv1, hcont1, hws1Eq, hmem1⟩ :=
        growIfMod64Zero s B mem off size slots ws hv hcont hmem h.2.1 hCapReas hSizeReas
      have hws1Len : ws1.length = size1.val.toNat := by
        have h1' := congrArg List.length hcont1
        rw [hv1.contents, vwWindow_length hv1, List.length_map] at h1'; exact h1'.symm
      have hroom : (n + 63) / 64 ≤ ws.length := by
        have hr := h.2.2.2.2.2.2.2.1; rw [hcont, List.length_map] at hr; exact hr
      have hroom1 : (n + 1 + 63) / 64 ≤ ws1.length := by
        rw [hws1Eq]; split
        · simp only [List.length_append, List.length_singleton]; dsimp only [n]; omega
        · dsimp only [n]; omega
      have hws1Pos : 1 ≤ ws1.length := by omega
      let B' : BitVector := { B with len := B.len + int 1 }
      -- Case n = 0 (B'.len == int 1)
      by_cases hn0 : n = 0
      · have hB1 : (B.len + int 1 == int 1) = true := by
          apply beq_iff_eq.mpr; apply Subtype.ext; rw [haddLen]; dsimp only [n] at hn0; have := h.2.1; omega
        have hset0 := vecAt_write_word hv1 hcont1 hmem1 0 hws1Pos (u64 (if value then 1 else 0))
        obtain ⟨s2, slots2, hsetRun, hv2, hcont2, hmem2⟩ := hset0
        have hfull : (JuliaLean.base.bitarray.Models1Group16.pushFirstScalar B item).run s = (.ok B', s2) := by
          rw [show int ((0 + 1 : Nat) : Int) = int 1 from rfl] at hsetRun
          exact pushFirst_from B B' item value s s1 s2 hok hrun1
            (scalarFrontTailOneFrom B value s1 s2 hB1 hsetRun)
        rw [hfull]
        refine ⟨rfl, rfl, haddLen, ?_, ?_⟩
        · have hB'len : B'.len.val.toNat = 1 := by change (B.len + int 1).val.toNat = 1; rw [haddLen]; dsimp only [n] at hn0; have := h.2.1; omega
          have hBlen0 : B.len.val.toNat = 0 := hn0
          simp only [Models1Group16.bits, hB'len, hBlen0, List.range_one, List.range_zero, List.map_cons, List.map_nil]
          congr 1
          have hsome : (s2.contents B'.chunks)[0]? = some (some (u64 (if value then 1 else 0))) := by
            change (s2.contents B.chunks)[0]? = _
            rw [hcont2, List.getElem?_map, List.getElem?_set_self hws1Pos]; rfl
          rw [bitAt_of_some (N := 1) s2 B' 0 _ hsome, packedBit_boolWord value 0]; rfl
        · intro hpack
          have hws0 : ws.length = 0 := by
            have h1' := hpack.2.1; rw [hcont, List.length_map] at h1'; dsimp only [n] at hn0; omega
          have hws1One : ws1.length = 1 := by
            rw [hws1Eq, if_pos (by dsimp only [n] at hn0; omega), List.length_append, hws0]; rfl
          have hB'len : B'.len.val.toNat = 1 := by change (B.len + int 1).val.toNat = 1; rw [haddLen]; dsimp only [n] at hn0; have := h.2.1; omega
          have hread' : Readable s2 B' := by
            refine ⟨hv2.valid, by change 0 ≤ (B.len + int 1).val; have := h.2.1; omega, h.2.2.1,
              by simp [bitArraySizeRanked, B'],
              by intro d hd; simp only [bitArraySizeRanked, B', ite_true, List.mem_singleton] at hd; subst hd; have := h.2.1; omega,
              by intro hne; exact False.elim (hne rfl),
              by simp [bitArraySizeRanked, B'],
              by rw [hcont2, List.length_map, List.length_set, hws1One, hB'len]; decide,
              by intro cell hc; rw [hcont2, List.mem_map] at hc; obtain ⟨_, _, rfl⟩ := hc; rfl,
              hmem2⟩
          refine ⟨hread', by rw [hcont2, List.length_map, List.length_set, hws1One, hB'len], ?_⟩
          intro w hgl _
          rw [hcont2, List.getLast?_map] at hgl
          have hset1 : ws1.set 0 (u64 (if value then 1 else 0)) = [u64 (if value then 1 else 0)] := by
            cases ws1 with
            | nil => simp at hws1One
            | cons a as =>
                cases as with
                | nil => rfl
                | cons _ _ => simp at hws1One
          rw [hset1] at hgl
          have hwEq := Option.some.inj (Option.some.inj hgl)
          rw [← hwEq, hB'len]; cases value <;> decide
      -- Case n ≥ 1 (B'.len != int 1)
      · have hnPos : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hBnot1 : (B.len + int 1 == int 1) = false := by
          apply beq_eq_false_iff_ne.mpr; intro he
          have hv' := congrArg Subtype.val he; rw [haddLen] at hv'; dsimp only [n] at hnPos; have := h.2.1; omega
        have hlen1 : (mutableLength B.chunks).run s1 = (.ok size1, s1) := mutableLength_run s1 B.chunks _ hv1.1
        have hsz1Eq : size1 = int (ws1.length : Int) := by
          apply Subtype.ext; rw [packedInt_val ws1.length (by rw [hws1Len]; have := ival_bounds size1; omega)]
          have := hv1.2.2.2.1; omega
        obtain ⟨s2, slots2, ws2, hloopRun, hv2, hcont2, hws2Len, hmem2, hws2Get⟩ :=
          vecAt_carryLeft_loop B.chunks mem1 off1 size1 1 ws1.length (Nat.le_refl 1) hws1Pos
            s1 slots1 ws1 hv1 hcont1 hmem1 (Nat.le_refl _)
        have hget0 := vecAt_read_word hv2 hcont2 0 (by omega)
        let wFirst := or_int (u64 (if value then 1 else 0)) (shl_int (ws2.getD 0 (u64 0)) (int 1))
        obtain ⟨s3, slots3, hset0, hv3, hcont3, hmem3⟩ := vecAt_write_word hv2 hcont2 hmem2 0 (by omega) wFirst
        have hfull : (JuliaLean.base.bitarray.Models1Group16.pushFirstScalar B item).run s = (.ok B', s3) := by
          rw [← hsz1Eq, show int ((1 + 1 : Nat) : Int) = int 2 from rfl] at hloopRun
          rw [show int ((0 + 1 : Nat) : Int) = int 1 from rfl] at hget0 hset0
          exact pushFirst_from B B' item value s s1 s3 hok hrun1
            (scalarFrontTailLongFrom B value s1 s2 s3 size1 (ws2.getD 0 (u64 0))
              hBnot1 hlen1 hloopRun hget0 hset0)
        rw [hfull]
        let ws3 := ws2.set 0 wFirst
        have hws3Len : ws3.length = ws1.length := by rw [List.length_set, hws2Len]
        have hws1Get (m : Nat) (hm : m < ws.length) : ws1.getD m (u64 0) = ws.getD m (u64 0) := by
          rw [hws1Eq]; split
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hm]
          · rfl
        have hw20 : ws2.getD 0 (u64 0) = ws1.getD 0 (u64 0) := by
          rw [hws2Get 0 hws1Pos, if_neg (by omega)]
        have hws3Bit (m : Nat) (hm : m < ws1.length) (b : Nat) (hb : b < 64) :
            packedBit (ws3.getD m (u64 0)) b =
              if m = 0 then (if b = 0 then value else packedBit (ws1.getD 0 (u64 0)) (b - 1))
              else (if b = 0 then packedBit (ws1.getD (m - 1) (u64 0)) 63 else packedBit (ws1.getD m (u64 0)) (b - 1)) := by
          dsimp only [ws3]
          rw [dequeWordGetSet ws2 0 m wFirst (by omega)]
          by_cases hm0 : m = 0
          · subst hm0; rw [if_pos rfl, if_pos rfl]
            dsimp only [wFirst]
            rw [packedBit_or, packedBit_boolWord value b, packedBit_shl1 _ b hb, hw20]
            by_cases hb0 : b = 0
            · subst hb0; simp only [ite_true, Bool.or_false]
            · simp only [hb0, ite_false, Bool.false_or]
          · rw [if_neg (Ne.symm hm0), if_neg hm0, hws2Get m hm, if_pos (by omega)]
            exact packedBit_carryLeft _ _ b hb
        refine ⟨rfl, rfl, haddLen, ?_, ?_⟩
        · have hB'len : B'.len.val.toNat = n + 1 := by change (B.len + int 1).val.toNat = n + 1; rw [haddLen]; dsimp only [n]; have := h.2.1; omega
          apply List.ext_getElem
          · simp only [Models1Group16.bits, List.length_cons, List.length_map, List.length_range, hB'len]; rfl
          · intro p hp1 hp2
            have hpn : p < n + 1 := by simpa only [Models1Group16.bits, List.length_map, List.length_range, hB'len] using hp1
            have hpc : p / 64 < ws1.length := by omega
            have hsome' : (s3.contents B'.chunks)[p / 64]? = some (some (ws3.getD (p / 64) (u64 0))) := by
              change (s3.contents B.chunks)[p / 64]? = _
              rw [hcont3, List.getElem?_map, List.getElem?_eq_getElem (by rw [hws3Len]; exact hpc), List.getElem_eq_getD]; rfl
            simp only [Models1Group16.bits, List.getElem_map, List.getElem_range]
            rw [bitAt_of_some (N := 1) s3 B' p _ hsome', hws3Bit (p / 64) hpc (p % 64) (Nat.mod_lt _ (by decide))]
            cases p with
            | zero => simp only [Nat.zero_div, Nat.zero_mod, ite_true, List.getElem_cons_zero]
            | succ q =>
                simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
                have hqc : q / 64 < ws.length := by omega
                have hqSome : (s.contents B.chunks)[q / 64]? = some (some (ws.getD (q / 64) (u64 0))) := by
                  rw [hcont, List.getElem?_map, List.getElem?_eq_getElem hqc, List.getElem_eq_getD]; rfl
                rw [bitAt_of_some (N := 1) s B q _ hqSome]
                by_cases hdiv0 : (q + 1) / 64 = 0
                · rw [if_pos hdiv0, if_neg (by omega), hws1Get 0 (by omega)]
                  rw [show q / 64 = 0 by omega, show (q + 1) % 64 - 1 = q % 64 by omega]
                · rw [if_neg hdiv0]
                  by_cases hmod0 : (q + 1) % 64 = 0
                  · rw [if_pos hmod0, show (q + 1) / 64 - 1 = q / 64 by omega,
                      hws1Get (q / 64) hqc, show q % 64 = 63 by omega]
                  · rw [if_neg hmod0, show (q + 1) / 64 = q / 64 by omega,
                      hws1Get (q / 64) hqc, show (q + 1) % 64 - 1 = q % 64 by omega]
        · intro hpack
          have hB'len : B'.len.val.toNat = n + 1 := by change (B.len + int 1).val.toNat = n + 1; rw [haddLen]; dsimp only [n]; have := h.2.1; omega
          have hpackLen : ws.length = (n + 63) / 64 := by
            have h1' := hpack.2.1; rw [hcont, List.length_map] at h1'; exact h1'
          have hnewLen : ws1.length = (n + 1 + 63) / 64 := by
            rw [hws1Eq]; split <;> simp only [List.length_append, List.length_singleton, hpackLen] <;> dsimp only [n] at * <;> omega
          have hread' : Readable s3 B' := by
            refine ⟨hv3.valid, by change 0 ≤ (B.len + int 1).val; have := h.2.1; omega, h.2.2.1,
              by simp [bitArraySizeRanked, B'],
              by intro d hd; simp only [bitArraySizeRanked, B', ite_true, List.mem_singleton] at hd; subst hd; have := h.2.1; omega,
              by intro hne; exact False.elim (hne rfl),
              by simp [bitArraySizeRanked, B'],
              by rw [hcont3, List.length_map, hws3Len, hnewLen, hB'len]; exact Nat.le_refl _,
              by intro cell hc; rw [hcont3, List.mem_map] at hc; obtain ⟨_, _, rfl⟩ := hc; rfl,
              hmem3⟩
          refine ⟨hread', by rw [hcont3, List.length_map, hws3Len, hnewLen, hB'len], ?_⟩
          intro w hgl hmod
          rw [hB'len] at hmod ⊢
          rw [hcont3, List.getLast?_map, List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (by rw [hws3Len]; omega), List.getElem_eq_getD (fallback := u64 0), hws3Len] at hgl
          have hwEq := Option.some.inj (Option.some.inj hgl)
          rw [← hwEq, u64_lt_pow_iff _ ((n + 1) % 64) (Nat.mod_lt _ (by decide))]
          intro b hrb hb64
          rw [hws3Bit (ws1.length - 1) (by omega) b hb64]
          by_cases hm0 : n % 64 = 0
          · have hlastZero : ws1.getD (ws1.length - 1) (u64 0) = u64 0 := by
              rw [hws1Eq, if_pos (show B.len.val.toNat % 64 = 0 from hm0)]
              simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
                List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            have hws1Ge2 : 2 ≤ ws1.length := by rw [hnewLen]; omega
            rw [if_neg (by omega), if_neg (by omega), hlastZero, packedBit_zero]
          · have hglOld : (s.contents B.chunks).getLast? = some (some (ws.getD (ws.length - 1) (u64 0))) := by
              rw [hcont, List.getLast?_map, List.getLast?_eq_getElem?,
                List.getElem?_eq_getElem (by omega), List.getElem_eq_getD (fallback := u64 0)]; rfl
            have holdZ := (u64_lt_pow_iff _ (n % 64) (Nat.mod_lt _ (by decide))).mp (hpack.2.2 _ hglOld hm0)
            have hws1Same : ws1 = ws := by rw [hws1Eq, if_neg (show B.len.val.toNat % 64 ≠ 0 from hm0)]
            rw [hws1Same]
            have hbPos : b ≠ 0 := by omega
            by_cases hwz : ws.length - 1 = 0
            · rw [if_pos hwz, if_neg hbPos, ← hwz]
              exact holdZ (b - 1) (by omega) (by omega)
            · rw [if_neg hwz, if_neg hbPos]
              exact holdZ (b - 1) (by omega) (by omega)

private theorem list_insert_eq {α : Type} (l1 l2 : List α) (idx : Nat) (val : α)
    (hidx : idx ≤ l1.length) (hlen : l2.length = l1.length + 1)
    (hget : ∀ p (hp : p < l1.length + 1),
      l2[p]'(hlen ▸ hp) =
        if h1 : p < idx then l1[p]'(by omega)
        else if h2 : p = idx then val
        else l1[p - 1]'(by omega)) :
    l2 = l1.take idx ++ [val] ++ l1.drop idx := by
  have htakeLen : (l1.take idx).length = idx := by rw [List.length_take, Nat.min_eq_left hidx]
  have happLen : (l1.take idx ++ [val]).length = idx + 1 := by
    rw [List.length_append, htakeLen, List.length_singleton]
  apply List.ext_getElem
  · rw [hlen, List.length_append, happLen, List.length_drop]; omega
  · intro p hp1 hp2
    have hpn : p < l1.length + 1 := hlen ▸ hp1
    rw [hget p hpn]
    by_cases hlt : p < idx
    · rw [dif_pos hlt, List.getElem_append_left (by rw [happLen]; omega),
        List.getElem_append_left (by rw [htakeLen]; exact hlt), List.getElem_take]
    · rw [dif_neg hlt]
      by_cases heq : p = idx
      · subst heq
        rw [dif_pos rfl, List.getElem_append_left (by rw [happLen]; omega),
          List.getElem_append_right (by rw [htakeLen]; exact Nat.le_refl _)]
        simp only [htakeLen, Nat.sub_self, List.getElem_singleton]
      · rw [dif_neg heq, List.getElem_append_right (by rw [happLen]; omega)]
        simp only [happLen, List.getElem_drop]
        congr 1; omega

private theorem setBit_valid_run (s3 s4 : Heap) (B' : BitVector) (i : I64)
    (k0 j0 : Nat) (wOld : U64) (value : Bool)
    (hB0 : 0 ≤ B'.len.val) (hlo : 1 ≤ i.val) (hhi : i.val ≤ B'.len.val)
    (hchunks : getChunksId i = (int ((k0 + 1 : Nat) : Int), int (j0 : Int)))
    (hget : (mutableGet B'.chunks (int ((k0 + 1 : Nat) : Int))).run s3 = (.ok wOld, s3))
    (hset : (mutableSet B'.chunks (scalar_set_word wOld j0 value) (int ((k0 + 1 : Nat) : Int))).run s3 = (.ok (), s4)) :
    (JuliaLean.base.bitarray.Models1Group16.setBit B' value i).run s3 = (.ok B', s4) := by
  unfold JuliaLean.base.bitarray.Models1Group16.setBit bitArraySetIndex
    JuliaLean.base.bitarray.Models1Group16.checkBounds
  rw [checkindexOneTo_iff B'.len i hB0, decide_eq_true ⟨hlo, hhi⟩]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, shape_run_bind, shape_run_pure]
  have hwrite := scalar_internal_write_run s3 s4 B'.chunks i
    (int ((k0 + 1 : Nat) : Int)) (int (j0 : Int)) wOld value hchunks hget hset
  simp only [hwrite]; rfl

private theorem insertIntScalar_exec (s : Heap) (B : BitVector) (i : I64)
    (item : JuliaLean.base.bitarray.Models1Group16.ScalarItem) (value : Bool)
    (mem : Nat) (off size : I64) (slots : List (Option U64)) (ws : List U64)
    (h : Readable s B) (hv : VecAt s B.chunks mem off size slots)
    (hcont : s.contents B.chunks = ws.map some)
    (hLenReas : B.len.val.natAbs ≤ 2 ^ 31)
    (hCapReas : slots.length ≤ 2 ^ 31)
    (hSizeReas : size.val.natAbs ≤ 2 ^ 31)
    (hlo : 1 ≤ i.val) (hhi : i.val ≤ B.len.val + 1)
    (hok : (JuliaLean.base.bitarray.Models1Group16.scalarToBool item).run s = (.ok value, s)) :
    let B' : BitVector := { B with len := B.len + int 1 }
    let idx := (i.val - 1).toNat
    let k0 := idx / 64
    let j0 := idx % 64
    ∃ (after : Heap) (mem1 : Nat) (off1 size1 : I64) (slots4 : List (Option U64)) (ws1 ws4 : List U64),
      (JuliaLean.base.bitarray.Models1Group16.insertIntScalar B i item).run s = (.ok B', after) ∧
      (B.len + int 1).val = B.len.val + 1 ∧
      VecAt after B.chunks mem1 off1 size1 slots4 ∧
      after.contents B.chunks = ws4.map some ∧
      (∀ sl ∈ after.memories, sl.length < 2 ^ 60) ∧
      ws1 = (if B.len.val.toNat % 64 = 0 then ws ++ [u64 0] else ws) ∧
      ws4.length = ws1.length ∧
      (∀ m, m < ws1.length → ∀ b < 64,
        packedBit (ws4.getD m (u64 0)) b =
          if m < k0 then packedBit (ws1.getD m (u64 0)) b
          else if m = k0 then
            (if b < j0 then packedBit (ws1.getD k0 (u64 0)) b
             else if b = j0 then value
             else packedBit (ws1.getD k0 (u64 0)) (b - 1))
          else
            (if b = 0 then packedBit (ws1.getD (m - 1) (u64 0)) 63 else packedBit (ws1.getD m (u64 0)) (b - 1))) := by
  dsimp only
  have h1 := int_one_val
  have hmem := h.2.2.2.2.2.2.2.2.2
  have haddLen : (B.len + int 1).val = B.len.val + 1 := ival_add B.len (int 1) (by have := h.2.1; omega)
  have hnatSelf : (JuliaLean.base.bitarray.Models1Group16.nativeInteger i).run s = (.ok i, s) := by
    have hib := ival_bounds i
    have hfit : FitsNative i.val := ⟨hib.1, by omega⟩
    rw [nativeInteger_run i s, if_pos hfit]
    have heq : int i.val = i := Subtype.ext (JuliaLean.Proofs.base.int.wrapInt_val i)
    rw [heq]
  have hcond : int 1 ≤ i ∧ i ≤ B.len + int 1 := by
    change (1 : Int) ≤ i.val ∧ i.val ≤ (B.len + int 1).val
    rw [haddLen]; exact ⟨hlo, hhi⟩
  let n := B.len.val.toNat
  let idx := (i.val - 1).toNat
  let k0 := idx / 64
  let j0 := idx % 64
  have hnLe : n ≤ 2 ^ 31 := by dsimp only [n]; have := h.2.1; omega
  have hidxLe : idx ≤ n := by dsimp only [idx, n]; have := h.2.1; omega
  have hj0Lt : j0 < 64 := Nat.mod_lt _ (by decide)
  have hiNat : i = int ((idx + 1 : Nat) : Int) := by
    apply Subtype.ext; rw [packedInt_val (idx + 1) (by omega)]; dsimp only [idx]; omega
  have hchunks : getChunksId i = (int ((k0 + 1 : Nat) : Int), int (j0 : Int)) := by
    rw [hiNat]; exact scalar_chunks_nat idx (by omega)
  obtain ⟨s1, mem1, off1, size1, slots1, ws1, hrun1, hv1, hcont1, hws1Eq, hmem1⟩ :=
    growIfMod64Zero s B mem off size slots ws hv hcont hmem h.2.1 hCapReas hSizeReas
  have hws1Len : ws1.length = size1.val.toNat := by
    have h1' := congrArg List.length hcont1
    rw [hv1.contents, vwWindow_length hv1, List.length_map] at h1'; exact h1'.symm
  have hroom : (n + 63) / 64 ≤ ws.length := by
    have hr := h.2.2.2.2.2.2.2.1; rw [hcont, List.length_map] at hr; exact hr
  have hroom1 : (n + 1 + 63) / 64 ≤ ws1.length := by
    rw [hws1Eq]; split
    · simp only [List.length_append, List.length_singleton]; dsimp only [n]; omega
    · dsimp only [n]; omega
  have hk0Lt : k0 < ws1.length := by dsimp only [k0]; omega
  have hlen1 : (mutableLength B.chunks).run s1 = (.ok size1, s1) := mutableLength_run s1 B.chunks _ hv1.1
  have hsz1Eq : size1 = int (ws1.length : Int) := by
    apply Subtype.ext; rw [packedInt_val ws1.length (by rw [hws1Len]; have := ival_bounds size1; omega)]
    have := hv1.2.2.2.1; omega
  have hplusK : int ((k0 + 1 : Nat) : Int) + int 1 = int (((k0 + 1) + 1 : Nat) : Int) := by
    rw [packedInt_add]; rfl
  obtain ⟨s2, slots2, ws2, hloopRun, hv2, hcont2, hws2Len, hmem2, hws2Get⟩ :=
    vecAt_carryLeft_loop B.chunks mem1 off1 size1 (k0 + 1) ws1.length (Nat.succ_le_succ (Nat.zero_le _)) hk0Lt
      s1 slots1 ws1 hv1 hcont1 hmem1 (Nat.le_refl _)
  have hk0Ws2 : k0 < ws2.length := hws2Len.symm ▸ hk0Lt
  have hgetK := vecAt_read_word hv2 hcont2 k0 hk0Ws2
  have hws2K : ws2.getD k0 (u64 0) = ws1.getD k0 (u64 0) := by
    rw [hws2Get k0 hk0Lt, if_neg (fun ⟨h1', _⟩ => Nat.not_lt_of_ge h1' (Nat.lt_succ_self k0))]
  let wShiftK := or_int (and_int (not_int (shl_int u64Max (int (j0 : Int)))) (ws1.getD k0 (u64 0)))
    (shl_int (and_int (shl_int u64Max (int (j0 : Int))) (ws1.getD k0 (u64 0))) (int 1))
  obtain ⟨s3, slots3, hsetK, hv3, hcont3, hmem3⟩ :=
    vecAt_write_word hv2 hcont2 hmem2 k0 hk0Ws2 wShiftK
  let B' : BitVector := { B with len := B.len + int 1 }
  have hk0Ws3 : k0 < (ws2.set k0 wShiftK).length := by rw [List.length_set]; exact hk0Ws2
  have hgetK3 := vecAt_read_word hv3 hcont3 k0 hk0Ws3
  have hws3K : (ws2.set k0 wShiftK).getD k0 (u64 0) = wShiftK := by
    rw [dequeWordGetSet ws2 k0 k0 wShiftK hk0Ws2, if_pos rfl]
  let wFinalK := scalar_set_word wShiftK j0 value
  obtain ⟨s4, slots4, hsetBitWord, hv4, hcont4, hmem4⟩ :=
    vecAt_write_word hv3 hcont3 hmem3 k0 hk0Ws3 wFinalK
  have hB'0 : 0 ≤ B'.len.val := by
    change 0 ≤ (B.len + int 1).val; rw [haddLen]; exact Int.le_trans h.2.1 (Int.le_add_of_nonneg_right (by decide))
  have hsetBitRun := setBit_valid_run s3 s4 B' i k0 j0 wShiftK value
    hB'0 hlo (by change i.val ≤ (B.len + int 1).val; rw [haddLen]; exact hhi)
    hchunks (by rwa [hws3K] at hgetK3) hsetBitWord
  have hfull : (JuliaLean.base.bitarray.Models1Group16.insertIntScalar B i item).run s = (.ok B', s4) := by
    rw [← hsz1Eq, ← hplusK] at hloopRun
    exact insertIntScalar_from B B' i item value s s1 s4 hnatSelf hcond hok hrun1
      (scalarInsertTailFrom B i (int ((k0 + 1 : Nat) : Int)) (int (j0 : Int)) size1 value
        (ws1.getD k0 (u64 0)) s1 s2 s3 s4 hchunks hlen1 hloopRun
        (by rwa [hws2K] at hgetK) hsetK hsetBitRun)
  let ws4 := (ws2.set k0 wShiftK).set k0 wFinalK
  have hws4Eq : ws4 = ws2.set k0 wFinalK := List.set_set _
  have hws4Len : ws4.length = ws1.length := by rw [hws4Eq, List.length_set, hws2Len]
  refine ⟨s4, mem1, off1, size1, slots4, ws1, ws4, hfull, haddLen, hv4, hcont4, hmem4, hws1Eq, hws4Len, ?_⟩
  intro m hm b hb
  rw [hws4Eq, dequeWordGetSet ws2 k0 m wFinalK hk0Ws2]
  by_cases hlt : m < k0
  · rw [if_neg (Nat.ne_of_gt hlt), if_pos hlt, hws2Get m hm,
      if_neg (fun ⟨h1', _⟩ => Nat.not_lt_of_ge (Nat.le_trans (Nat.le_succ k0) h1') hlt)]
  · by_cases heq : m = k0
    · subst heq; rw [if_pos rfl, if_neg hlt, if_pos rfl]
      exact insert_shift_and_set_word_bits (ws1.getD k0 (u64 0)) j0 value hj0Lt b hb
    · have hgt : k0 + 1 ≤ m := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm heq))
      rw [if_neg (Ne.symm heq), if_neg hlt, if_neg heq, hws2Get m hm, if_pos ⟨hgt, hm⟩]
      exact packedBit_carryLeft _ _ b hb

private theorem insertIntScalar_bits (s after : Heap) (B : BitVector) (i : I64) (value : Bool)
    (ws ws1 ws4 : List U64)
    (hB0 : 0 ≤ B.len.val) (hlo : 1 ≤ i.val) (hhi : i.val ≤ B.len.val + 1)
    (haddLen : (B.len + int 1).val = B.len.val + 1)
    (hcont : s.contents B.chunks = ws.map some)
    (hcont4 : after.contents B.chunks = ws4.map some)
    (hroom : (B.len.val.toNat + 63) / 64 ≤ ws.length)
    (hws1Eq : ws1 = (if B.len.val.toNat % 64 = 0 then ws ++ [u64 0] else ws))
    (hws4Len : ws4.length = ws1.length)
    (hws4Bit : ∀ m, m < ws1.length → ∀ b < 64,
      packedBit (ws4.getD m (u64 0)) b =
        if m < (i.val - 1).toNat / 64 then packedBit (ws1.getD m (u64 0)) b
        else if m = (i.val - 1).toNat / 64 then
          (if b < (i.val - 1).toNat % 64 then packedBit (ws1.getD ((i.val - 1).toNat / 64) (u64 0)) b
           else if b = (i.val - 1).toNat % 64 then value
           else packedBit (ws1.getD ((i.val - 1).toNat / 64) (u64 0)) (b - 1))
        else
          (if b = 0 then packedBit (ws1.getD (m - 1) (u64 0)) 63 else packedBit (ws1.getD m (u64 0)) (b - 1))) :
    let B' : BitVector := { B with len := B.len + int 1 }
    bits after B' = (bits s B).take (i.val - 1).toNat ++ [value] ++ (bits s B).drop (i.val - 1).toNat := by
  dsimp only
  let B' : BitVector := { B with len := B.len + int 1 }
  let n := B.len.val.toNat
  let idx := (i.val - 1).toNat
  let k0 := idx / 64
  let j0 := idx % 64
  have hidxLe : idx ≤ n := by dsimp only [idx, n]; omega
  have hB'len : (B.len + int 1).val.toNat = n + 1 := by
    rw [haddLen]; dsimp only [n]; omega
  have hroom1 : (n + 1 + 63) / 64 ≤ ws1.length := by
    rw [hws1Eq]; split
    · simp only [List.length_append, List.length_singleton]; dsimp only [n]; omega
    · dsimp only [n]; omega
  have hws1Get (m : Nat) (hm : m < ws.length) : ws1.getD m (u64 0) = ws.getD m (u64 0) := by
    rw [hws1Eq]; split
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hm]
    · rfl
  have holdBit (q : Nat) (hq : q < n) :
      Models1Group16.bitAt s B q = packedBit (ws.getD (q / 64) (u64 0)) (q % 64) := by
    have hqc : q / 64 < ws.length := by omega
    have hqSome : (s.contents B.chunks)[q / 64]? = some (some (ws.getD (q / 64) (u64 0))) := by
      rw [hcont, List.getElem?_map, List.getElem?_eq_getElem hqc, List.getElem_eq_getD]; rfl
    exact bitAt_of_some (N := 1) s B q _ hqSome
  refine list_insert_eq (bits s B) (bits after B') idx value ?_ ?_ ?_
  · simp only [Models1Group16.bits, List.length_map, List.length_range]; exact hidxLe
  · simp only [Models1Group16.bits, List.length_map, List.length_range, B', hB'len]; rfl
  · intro p hp
    have hpn : p < n + 1 := by
      simpa only [Models1Group16.bits, List.length_map, List.length_range] using hp
    have hpc : p / 64 < ws1.length := by omega
    have hsome' : (after.contents B'.chunks)[p / 64]? = some (some (ws4.getD (p / 64) (u64 0))) := by
      change (after.contents B.chunks)[p / 64]? = _
      rw [hcont4, List.getElem?_map, List.getElem?_eq_getElem (by rw [hws4Len]; exact hpc), List.getElem_eq_getD]; rfl
    simp only [Models1Group16.bits, List.getElem_map, List.getElem_range]
    rw [bitAt_of_some (N := 1) after B' p _ hsome', hws4Bit (p / 64) hpc (p % 64) (Nat.mod_lt _ (by decide))]
    by_cases hltI : p < idx
    · rw [dif_pos hltI, holdBit p (by omega)]
      by_cases hltK : p / 64 < k0
      · rw [if_pos hltK, hws1Get (p / 64) (by omega)]
      · have heqK : p / 64 = k0 := by dsimp only [k0] at *; omega
        rw [if_neg hltK, if_pos heqK, if_pos (by dsimp only [k0, j0] at *; omega),
          heqK, hws1Get k0 (by omega)]
    · rw [dif_neg hltI]
      by_cases heqI : p = idx
      · subst heqI
        rw [dif_pos rfl, if_neg (by omega), if_pos rfl,
          if_neg (by omega), if_pos rfl]
      · rw [dif_neg heqI, holdBit (p - 1) (by omega), if_neg (by omega)]
        by_cases heqK : p / 64 = k0
        · rw [if_pos heqK, if_neg (by dsimp only [k0, j0] at *; omega),
            if_neg (by dsimp only [k0, j0] at *; omega),
            show (p - 1) / 64 = k0 by omega, show (p - 1) % 64 = p % 64 - 1 by omega,
            hws1Get k0 (by omega)]
        · rw [if_neg heqK]
          by_cases hmod0 : p % 64 = 0
          · rw [if_pos hmod0, show (p - 1) / 64 = p / 64 - 1 by omega,
              show (p - 1) % 64 = 63 by omega, hws1Get (p / 64 - 1) (by omega)]
          · rw [if_neg hmod0, show (p - 1) / 64 = p / 64 by omega,
              show (p - 1) % 64 = p % 64 - 1 by omega, hws1Get (p / 64) (by omega)]

private theorem insertIntScalar_packed (s after : Heap) (B : BitVector) (i : I64) (value : Bool)
    (mem1 : Nat) (off1 size1 : I64) (slots4 : List (Option U64)) (ws ws1 ws4 : List U64)
    (hpack : Packed s B) (hlo : 1 ≤ i.val) (hhi : i.val ≤ B.len.val + 1)
    (haddLen : (B.len + int 1).val = B.len.val + 1)
    (hv4 : VecAt after B.chunks mem1 off1 size1 slots4)
    (hcont : s.contents B.chunks = ws.map some)
    (hcont4 : after.contents B.chunks = ws4.map some)
    (hmem4 : ∀ sl ∈ after.memories, sl.length < 2 ^ 60)
    (hws1Eq : ws1 = (if B.len.val.toNat % 64 = 0 then ws ++ [u64 0] else ws))
    (hws4Len : ws4.length = ws1.length)
    (hws4Bit : ∀ m, m < ws1.length → ∀ b < 64,
      packedBit (ws4.getD m (u64 0)) b =
        if m < (i.val - 1).toNat / 64 then packedBit (ws1.getD m (u64 0)) b
        else if m = (i.val - 1).toNat / 64 then
          (if b < (i.val - 1).toNat % 64 then packedBit (ws1.getD ((i.val - 1).toNat / 64) (u64 0)) b
           else if b = (i.val - 1).toNat % 64 then value
           else packedBit (ws1.getD ((i.val - 1).toNat / 64) (u64 0)) (b - 1))
        else
          (if b = 0 then packedBit (ws1.getD (m - 1) (u64 0)) 63 else packedBit (ws1.getD m (u64 0)) (b - 1))) :
    Packed after ({ B with len := B.len + int 1 } : BitVector) := by
  have h := hpack.1
  let B' : BitVector := { B with len := B.len + int 1 }
  let n := B.len.val.toNat
  let idx := (i.val - 1).toNat
  let k0 := idx / 64
  let j0 := idx % 64
  have hidxLe : idx ≤ n := by dsimp only [idx, n]; have := h.2.1; omega
  have hB'len : B'.len.val.toNat = n + 1 := by
    change (B.len + int 1).val.toNat = n + 1; rw [haddLen]; dsimp only [n]; have := h.2.1; omega
  have hpackLen : ws.length = (n + 63) / 64 := by
    have h1' := hpack.2.1; rw [hcont, List.length_map] at h1'; exact h1'
  have hnewLen : ws1.length = (n + 1 + 63) / 64 := by
    rw [hws1Eq]; split <;> simp only [List.length_append, List.length_singleton, hpackLen] <;> dsimp only [n] at * <;> omega
  have hread' : Readable after B' := by
    refine ⟨hv4.valid, by change 0 ≤ (B.len + int 1).val; have := h.2.1; omega, h.2.2.1,
      by simp [bitArraySizeRanked, B'],
      by intro d hd; simp only [bitArraySizeRanked, B', ite_true, List.mem_singleton] at hd; subst hd; have := h.2.1; omega,
      by intro hne; exact False.elim (hne rfl),
      by simp [bitArraySizeRanked, B'],
      by rw [hcont4, List.length_map, hws4Len, hnewLen, hB'len]; exact Nat.le_refl _,
      by intro cell hc; rw [hcont4, List.mem_map] at hc; obtain ⟨_, _, rfl⟩ := hc; rfl,
      hmem4⟩
  refine ⟨hread', by rw [hcont4, List.length_map, hws4Len, hnewLen, hB'len], ?_⟩
  intro w hgl hmod
  rw [hB'len] at hmod ⊢
  rw [hcont4, List.getLast?_map, List.getLast?_eq_getElem?,
    List.getElem?_eq_getElem (by rw [hws4Len]; omega), List.getElem_eq_getD (fallback := u64 0), hws4Len] at hgl
  have hwEq := Option.some.inj (Option.some.inj hgl)
  rw [← hwEq, u64_lt_pow_iff _ ((n + 1) % 64) (Nat.mod_lt _ (by decide))]
  intro b hrb hb64
  rw [hws4Bit (ws1.length - 1) (by omega) b hb64]
  by_cases hm0 : n % 64 = 0
  · have hlastZero : ws1.getD (ws1.length - 1) (u64 0) = u64 0 := by
      rw [hws1Eq, if_pos (show B.len.val.toNat % 64 = 0 from hm0)]
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
        List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    have hbPos : b ≠ 0 := by omega
    by_cases hke : ws1.length - 1 = (i.val - 1).toNat / 64
    · have hj0z : j0 = 0 := by dsimp only [j0, idx] at *; rw [hnewLen] at hke; omega
      rw [if_neg (by omega), if_pos hke, if_neg (by omega), if_neg (by omega),
        ← hke, hlastZero, packedBit_zero]
    · rw [if_neg (by omega), if_neg hke, if_neg hbPos, hlastZero, packedBit_zero]
  · have hglOld : (s.contents B.chunks).getLast? = some (some (ws.getD (ws.length - 1) (u64 0))) := by
      rw [hcont, List.getLast?_map, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega), List.getElem_eq_getD (fallback := u64 0)]; rfl
    have holdZ := (u64_lt_pow_iff _ (n % 64) (Nat.mod_lt _ (by decide))).mp (hpack.2.2 _ hglOld hm0)
    have hws1Same : ws1 = ws := by rw [hws1Eq, if_neg (show B.len.val.toNat % 64 ≠ 0 from hm0)]
    rw [hws1Same]
    have hbPos : b ≠ 0 := by omega
    by_cases hke : ws.length - 1 = (i.val - 1).toNat / 64
    · have hjb : j0 < b := by dsimp only [j0, idx] at *; rw [hpackLen] at hke; omega
      rw [if_neg (by omega), if_pos hke, if_neg (by omega), if_neg (by omega), ← hke]
      exact holdZ (b - 1) (by omega) (by omega)
    · rw [if_neg (by omega), if_neg hke, if_neg hbPos]
      exact holdZ (b - 1) (by omega) (by omega)

private theorem insertIntScalar_valid_run (s : Heap) (B : BitVector) (i : I64)
    (item : JuliaLean.base.bitarray.Models1Group16.ScalarItem) (value : Bool)
    (hs : HeapInput s) (hB : ArrayInput B) (h : Readable s B)
    (hlo : 1 ≤ i.val) (hhi : i.val ≤ B.len.val + 1)
    (hok : (JuliaLean.base.bitarray.Models1Group16.scalarToBool item).run s = (.ok value, s)) :
    let B' : BitVector := { B with len := B.len + int 1 }
    ∃ after : Heap,
      (JuliaLean.base.bitarray.Models1Group16.insertIntScalar B i item).run s = (.ok B', after) ∧
      (B.len + int 1).val = B.len.val + 1 ∧
      bits after B' = (bits s B).take (i.val - 1).toNat ++ [value] ++ (bits s B).drop (i.val - 1).toNat ∧
      (Packed s B → Packed after B') := by
  dsimp only
  obtain ⟨mem, off, size, slots, hv⟩ := validVector_vecAt h.1
  obtain ⟨ws, hcont⟩ := contents_all_some_words h.2.2.2.2.2.2.2.2.1
  have hCapReas : slots.length ≤ 2 ^ 31 := by
    have h1' := (hs.2.2.1 slots (List.mem_of_getElem? hv.2.1)).1
    simpa only [ReasonableInt, Int.ofNat_eq_natCast, Int.natAbs_natCast] using h1'
  have hSizeReas : size.val.natAbs ≤ 2 ^ 31 :=
    (hs.2.2.2 _ (List.mem_of_getElem? hv.1)).2.2
  have hroom : (B.len.val.toNat + 63) / 64 ≤ ws.length := by
    have hr := h.2.2.2.2.2.2.2.1; rw [hcont, List.length_map] at hr; exact hr
  obtain ⟨after, mem1, off1, size1, slots4, ws1, ws4, hfull, haddLen, hv4, hcont4, hmem4, hws1Eq, hws4Len, hws4Bit⟩ :=
    insertIntScalar_exec s B i item value mem off size slots ws h hv hcont hB.2.2.1 hCapReas hSizeReas hlo hhi hok
  exact ⟨after, hfull, haddLen,
    insertIntScalar_bits s after B i value ws ws1 ws4 h.2.1 hlo hhi haddLen hcont hcont4 hroom hws1Eq hws4Len hws4Bit,
    fun hpack => insertIntScalar_packed s after B i value mem1 off1 size1 slots4 ws ws1 ws4
      hpack hlo hhi haddLen hv4 hcont hcont4 hmem4 hws1Eq hws4Len hws4Bit⟩

/-- Reasonable-tier proof of `Models1Group16.InsertMachineScalarContractReasonable`. -/
theorem insertMachineScalar_reasonable_proof {t : IntTy} (s : Heap) (B : BitVector)
    (i : JInt t) (item : JuliaLean.base.bitarray.Models1Group16.ScalarItem)
    (hs : HeapInput s) (hB : ArrayInput B) (h : Readable s B) :
    let result := (JuliaLean.base.bitarray.Models1Group16.insertMachineScalar B i item).run s
    if ¬ FitsNative i.val then result.1 = .error .inexact ∧ result.2 = s
    else if i.val < 1 ∨
        (if B.len.val = (2 : Int)^63 - 1 then -(2 : Int)^63 else B.len.val + 1) < i.val then
      result.1 = .error .bounds ∧ result.2 = s
    else
      match (match item with
        | .boolean v => some v
        | .integer _ v => if v.val = 0 then some false else if v.val = 1 then some true else none) with
      | none => result.1 = .error .inexact ∧ result.2 = s
      | some value =>
          match result.1 with
          | .ok output =>
              output.chunks = B.chunks ∧ output.dims = B.dims ∧
              output.len.val = B.len.val + 1 ∧
              bits result.2 output =
                (bits s B).take (i.val - 1).toNat ++ [value] ++
                (bits s B).drop (i.val - 1).toNat ∧
              (Packed s B → Packed result.2 output)
          | .error _ => False := by
  dsimp only
  have h1 := int_one_val
  by_cases hf : FitsNative i.val
  · rw [if_neg (fun h => h hf)]
    have hiv : (int i.val).val = i.val := by
      apply wrapInt_of_inRange .i64
      rcases hf with ⟨hl, hu⟩; change -(2 : Int)^63 ≤ i.val ∧ i.val ≤ (2 : Int)^63 - 1; exact ⟨hl, by omega⟩
    have hLenReas : B.len.val.natAbs ≤ 2 ^ 31 := hB.2.2.1
    have hNotMax : B.len.val ≠ (2 : Int)^63 - 1 := by omega
    rw [if_neg hNotMax]
    have haddLen : (B.len + int 1).val = B.len.val + 1 := ival_add B.len (int 1) (by have := h.2.1; omega)
    have hnatSelf : (JuliaLean.base.bitarray.Models1Group16.nativeInteger (int i.val)).run s = (.ok (int i.val), s) := by
      rw [nativeInteger_run (int i.val) s, if_pos (by change -(2 : Int)^63 ≤ (int i.val).val ∧ (int i.val).val < (2 : Int)^63; rw [hiv]; exact hf)]
      have heq : int (int i.val).val = int i.val := by rw [hiv]
      rw [heq]
    by_cases hob : i.val < 1 ∨ B.len.val + 1 < i.val
    · rw [if_pos hob]
      have hcond : ¬ (int 1 ≤ int i.val ∧ int i.val ≤ B.len + int 1) := by
        intro ⟨h1', h2'⟩
        have h1'' : (1 : Int) ≤ (int i.val).val := h1'
        have h2'' : (int i.val).val ≤ (B.len + int 1).val := h2'
        rw [hiv] at h1'' h2''
        rw [haddLen] at h2''; omega
      have hrun : (JuliaLean.base.bitarray.Models1Group16.insertMachineScalar B i item).run s = (.error .bounds, s) := by
        unfold JuliaLean.base.bitarray.Models1Group16.insertMachineScalar
          JuliaLean.base.bitarray.Models1Group16.insertIntScalar
        rw [shape_run_bind, nativeInteger_run i s, if_pos hf]; dsimp only
        rw [shape_run_bind, hnatSelf]; dsimp only
        simp only [hcond, decide_false, Bool.not_false, ite_true, shape_run_bind, shape_run_throw]
      rw [hrun]; exact ⟨rfl, rfl⟩
    · rw [if_neg hob]
      have hcond : int 1 ≤ int i.val ∧ int i.val ≤ B.len + int 1 := by
        change (1 : Int) ≤ (int i.val).val ∧ (int i.val).val ≤ (B.len + int 1).val
        rw [hiv, haddLen]; omega
      have hconv : (match item with
          | .boolean v => some v
          | .integer _ v => if v.val = 0 then some false else if v.val = 1 then some true else none) = none →
          (JuliaLean.base.bitarray.Models1Group16.scalarToBool item).run s = (.error .inexact, s) := by
        rw [scalarToBool_run item s]
        cases item with
        | boolean v => intro hc; cases hc
        | integer _ v =>
            by_cases h0 : v.val = 0
            · simp [h0]
            · by_cases h1' : v.val = 1
              · simp [h1']
              · simp [h0, h1']
      cases hval : (match item with
        | .boolean v => some v
        | .integer _ v => if v.val = 0 then some false else if v.val = 1 then some true else none) with
      | none =>
          have hrun : (JuliaLean.base.bitarray.Models1Group16.insertMachineScalar B i item).run s = (.error .inexact, s) := by
            unfold JuliaLean.base.bitarray.Models1Group16.insertMachineScalar
              JuliaLean.base.bitarray.Models1Group16.insertIntScalar
            rw [shape_run_bind, nativeInteger_run i s, if_pos hf]; dsimp only
            rw [shape_run_bind, hnatSelf]; dsimp only
            simp only [hcond, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
            rw [shape_run_bind, hconv hval]
          rw [hrun]; exact ⟨rfl, rfl⟩
      | some value =>
          have hok : (JuliaLean.base.bitarray.Models1Group16.scalarToBool item).run s = (.ok value, s) := by
            rw [scalarToBool_run item s]
            cases item with
            | boolean v => simp only at hval; cases hval; rfl
            | integer _ v =>
                simp only at hval
                by_cases h0 : v.val = 0
                · simp only [h0, ite_true] at hval ⊢; cases hval; rfl
                · by_cases h1' : v.val = 1
                  · simp only [h0, h1', ite_false, ite_true] at hval ⊢; cases hval; rfl
                  · simp only [h0, h1', ite_false] at hval; cases hval
          obtain ⟨after, hrunInt, hadd, hbits, hpack⟩ :=
            insertIntScalar_valid_run s B (int i.val) item value hs hB h
              (by rw [hiv]; omega) (by rw [hiv]; omega) hok
          have hfull : (JuliaLean.base.bitarray.Models1Group16.insertMachineScalar B i item).run s =
              (.ok { B with len := B.len + int 1 }, after) := by
            unfold JuliaLean.base.bitarray.Models1Group16.insertMachineScalar
            rw [shape_run_bind, nativeInteger_run i s, if_pos hf]; dsimp only
            exact hrunInt
          rw [hfull]
          rw [hiv] at hbits
          exact ⟨rfl, rfl, hadd, hbits, hpack⟩
  · rw [if_pos hf]
    have hrun : (JuliaLean.base.bitarray.Models1Group16.insertMachineScalar B i item).run s = (.error .inexact, s) := by
      unfold JuliaLean.base.bitarray.Models1Group16.insertMachineScalar
      rw [shape_run_bind, nativeInteger_run i s, if_neg hf]
    rw [hrun]; exact ⟨rfl, rfl⟩

end JuliaLean.Proofs.base.bitarray.PushProofHelpersScalar
