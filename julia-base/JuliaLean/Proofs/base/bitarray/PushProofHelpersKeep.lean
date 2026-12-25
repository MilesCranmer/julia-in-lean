import JuliaLean.Proofs.base.bitarray.common.count
import JuliaLean.Proofs.base.bitarray.common.shift
import JuliaLean.Proofs.base.bitarray.common.reshape
import JuliaLean.Proofs.base.bitarray.PushProofHelpersScalar
import JuliaLean.Proofs.base.range
import JuliaLean.Proofs.base.array.common.copy

namespace JuliaLean.Proofs.base.bitarray.PushProofHelpersKeep

open JuliaLean JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray
open JuliaLean.Proofs.base.bitarray.Models1Group16
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1
open JuliaLean.Proofs.base.bitarray.PushProofHelpersScalar
open JuliaLean.Proofs.base.array
open JuliaLean.base.range (UnitRange colon_T_T_Real JColon2 length_AbstractUnitRange
  JFirst JLast first_OrdinalRange last_OrdinalRange JFieldStart JFieldStop JType JInteger JOneunit)
open JuliaLean.Proofs.base.range (colon_unit unitStop convert_self liftIntegerConvertI64 oneunit_iv)
open JuliaLean.base.bitarray.Models1Group16 (resizeLiftRange nativeUnitRangeLength)

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private theorem int_zero_val : (int 0).val = 0 := rfl
private theorem int_one_val : (int 1).val = 1 := rfl

private theorem wrapInt_i64_of_bounds (x : Int)
    (hlo : -9223372036854775808 ≤ x) (hhi : x ≤ 9223372036854775807) :
    wrapInt .i64 x = x :=
  wrapInt_of_inRange .i64 x ⟨hlo, hhi⟩

private theorem lt_BitSigned_i64 (x y : I64) :
    JuliaLean.base.int.lt_BitSigned x y = decide (x.val < y.val) :=
  JuliaLean.Proofs.base.range.IntVal.slt_int_eq (t := .i64) rfl x y

private theorem eq_int_i64 (x y : I64) :
    JuliaLean.base.int.eq_int x y = decide (x.val = y.val) :=
  JuliaLean.Proofs.base.range.IntVal.eq_int_eq x y

private theorem shape_run_throw {α : Type} (e : Error) (s : Heap) :
    (throw e : BitMutationM α).run s = (.error e, s) := rfl

private abbrev KeepM' := ExceptT JuliaLean.base.abstractarray.ArrayError BitMutationM
private abbrev KeepHeaderM' := StateT BitVector KeepM'

private theorem toNat_sub_one_lt {x y : Int} (h1 : 1 ≤ x) (h2 : x ≤ y) :
    (x - 1).toNat < y.toNat := by omega

private theorem nat_lt_max_le {a b : Nat} (h1 : a < b) (h2 : b ≤ 9223372036854775807) :
    a + 1 ≤ 9223372036854775807 := by omega

private theorem div64_lt_room {a b w : Nat} (h1 : a < b) (h2 : (b + 63) / 64 ≤ w) :
    a / 64 < w := by omega

private theorem nat_ne_of_add1_eq {a b : Nat}
    (h : ((a + 1 : Nat) : Int) = ((b + 1 : Nat) : Int)) : b = a := by omega

private theorem mod_ne_of_div_eq_ne {r idx : Nat}
    (hd : idx / 64 = r / 64) (hne : r ≠ idx) : r % 64 ≠ idx % 64 := by omega

private theorem ne_of_div_ne {r idx : Nat} (hd : idx / 64 ≠ r / 64) : r ≠ idx := by omega

private theorem kept_last_bit_out {kept b : Nat} (hk : 0 < kept) (hm : kept % 64 ≠ 0)
    (hrb : kept % 64 ≤ b) (hb64 : b < 64) : ¬ (wordCount kept - 1) * 64 + b < kept := by
  unfold wordCount; omega

private theorem kept_last_bit_in {kept p : Nat} (hp : p < kept)
    (hlast : (kept + 63) / 64 - 1 = p / 64) : (wordCount kept - 1) * 64 + p % 64 < kept := by
  unfold wordCount; omega

private theorem keepM_pure {α : Type} (a : α) (s : Heap) :
    ((pure a : KeepM' α).run).run s = (.ok (.ok a), s) := rfl

private theorem keepM_throw {α : Type} (e : JuliaLean.base.abstractarray.ArrayError) (s : Heap) :
    ((throw e : KeepM' α).run).run s = (.ok (.error e), s) := rfl

private theorem keepM_bind {α β : Type} (m : KeepM' α) (k : α → KeepM' β) (s : Heap) :
    (((m >>= k) : KeepM' β).run).run s =
      match (m.run).run s with
      | (.error e, s') => (.error e, s')
      | (.ok (.error ae), s') => (.ok (.error ae), s')
      | (.ok (.ok a), s') => ((k a).run).run s' := by
  have h1 : ((m >>= k) : KeepM' β).run = ((m.run : BitMutationM _) >>= ExceptT.bindCont k) := rfl
  rw [h1, shape_run_bind]
  cases (m.run).run s with
  | mk r s' =>
      cases r with
      | error e => rfl
      | ok r2 => cases r2 <;> rfl

private theorem keepM_liftArray {α : Type} (r : JuliaLean.base.abstractarray.Result α) (s : Heap) :
    ((ExceptT.mk (pure r) : KeepM' α).run).run s = (.ok r, s) := rfl

private theorem keepM_liftMut {α : Type} (m : BitMutationM α) (s : Heap) :
    ((ExceptT.mk (do return .ok (← m)) : KeepM' α).run).run s =
      match m.run s with
      | (.error e, s') => (.error e, s')
      | (.ok a, s') => (.ok (.ok a), s') := by
  have h1 : ((ExceptT.mk (do return .ok (← m)) : KeepM' α).run) =
      (m >>= fun a => (pure (Except.ok a) : BitMutationM (Except JuliaLean.base.abstractarray.ArrayError α))) := rfl
  rw [h1, shape_run_bind]
  cases m.run s with
  | mk r s' => cases r <;> rfl

private theorem keepHeader_pure {α : Type} (a : α) (h : BitVector) (s : Heap) :
    (((pure a : KeepHeaderM' α).run h).run).run s = (.ok (.ok (a, h)), s) := rfl

private theorem keepHeader_throw {α : Type} (e : JuliaLean.base.abstractarray.ArrayError)
    (h : BitVector) (s : Heap) :
    (((throw e : KeepHeaderM' α).run h).run).run s = (.ok (.error e), s) := rfl

private theorem keepHeader_get (h : BitVector) (s : Heap) :
    (((get : KeepHeaderM' BitVector).run h).run).run s = (.ok (.ok (h, h)), s) := rfl

private theorem keepHeader_getThe (h : BitVector) (s : Heap) :
    (((getThe BitVector : KeepHeaderM' BitVector).run h).run).run s = (.ok (.ok (h, h)), s) := rfl

private theorem keepHeader_set (h' h : BitVector) (s : Heap) :
    (((set h' : KeepHeaderM' Unit).run h).run).run s = (.ok (.ok ((), h')), s) := rfl

private theorem keepHeader_setOf (h' h : BitVector) (s : Heap) :
    (((MonadStateOf.set h' : KeepHeaderM' Unit).run h).run).run s = (.ok (.ok ((), h')), s) := rfl

private theorem keepHeader_bind {α β : Type} (m : KeepHeaderM' α) (k : α → KeepHeaderM' β)
    (h : BitVector) (s : Heap) :
    ((((m >>= k) : KeepHeaderM' β).run h).run).run s =
      match ((m.run h).run).run s with
      | (.error e, s') => (.error e, s')
      | (.ok (.error ae), s') => (.ok (.error ae), s')
      | (.ok (.ok (a, h')), s') => (((k a).run h').run).run s' := by
  change (((m.run h >>= fun pair => (k pair.1).run pair.2) : KeepM' (β × BitVector)).run).run s = _
  rw [keepM_bind]
  cases ((m.run h).run).run s with
  | mk r s' =>
      cases r with
      | error e => rfl
      | ok r2 => cases r2 <;> rfl

private theorem keepHeader_lift {α : Type} (action : KeepM' α) (h : BitVector) (s : Heap) :
    ((StateT.run (fun header => do let value ← action; return (value, header) : KeepHeaderM' α) h).run).run s =
      match (action.run).run s with
      | (.error e, s') => (.error e, s')
      | (.ok (.error ae), s') => (.ok (.error ae), s')
      | (.ok (.ok v), s') => (.ok (.ok (v, h)), s') := by
  change ((action >>= fun value => (pure (value, h) : KeepM' (α × BitVector))).run).run s = _
  rw [keepM_bind]
  cases (action.run).run s with
  | mk r s' =>
      cases r with
      | error e => rfl
      | ok r2 => cases r2 <;> rfl

private theorem keepHeader_liftMut {α : Type} (m : BitMutationM α) (h : BitVector) (s : Heap) :
    ((StateT.run (fun header => do let value ← ExceptT.mk (do return .ok (← m)); return (value, header) : KeepHeaderM' α) h).run).run s =
      match m.run s with
      | (.error e, s') => (.error e, s')
      | (.ok v, s') => (.ok (.ok (v, h)), s') := by
  rw [keepHeader_lift, keepM_liftMut]
  cases m.run s with
  | mk r s' => cases r <;> rfl

private theorem keepHeader_liftArray {α : Type} (r : JuliaLean.base.abstractarray.Result α)
    (h : BitVector) (s : Heap) :
    ((StateT.run (fun header => do let value ← ExceptT.mk (pure r); return (value, header) : KeepHeaderM' α) h).run).run s =
      match r with
      | .error ae => (.ok (.error ae), s)
      | .ok v => (.ok (.ok (v, h)), s) := by
  rw [keepHeader_lift, keepM_liftArray]
  cases r <;> rfl

abbrev NativeTuplePrefixOK (B : BitVector) (indices : List I64) (p : Nat) : Prop :=
  (∀ k ∈ indices.take p, 1 ≤ k.val ∧ k.val ≤ B.len.val) ∧
  (indices.take p).Pairwise (fun a b => a.val < b.val)

abbrev MaskSelected (s : Heap) (B mask : BitVector) : List Bool :=
  ((bits s B).zip (bits s mask)).filterMap
    (fun pair => if pair.2 then some pair.1 else none)

local macro "unfoldKeepPriv " id:ident : tactic => do
  let ns := Lean.Name.num `_private.JuliaLean.base.bitarray 0
  let name := Lean.mkIdent (ns.append (Lean.Name.append `JuliaLean.base.bitarray.Models1Group16 id.getId))
  `(tactic| unfold $name:ident)

private theorem mutationFrame_refl (s : Heap) (h : Nat) : MutationFrame s s h :=
  ⟨rfl, rfl, fun _ _ _ => rfl⟩

private theorem mutationFrame_trans {s0 s1 s2 : Heap} {h : Nat}
    (h01 : MutationFrame s0 s1 h) (h12 : MutationFrame s1 s2 h) :
    MutationFrame s0 s2 h := by
  refine ⟨h12.1.trans h01.1, h12.2.1.trans h01.2.1, fun m c hnot => ?_⟩
  have hnot1 : ¬ InChunkWindow s1 h m c := by
    intro ⟨hdr, ha, hm, h1, h2⟩
    rw [h01.1] at ha
    exact hnot ⟨hdr, ha, hm, h1, h2⟩
  exact (h12.2.2 m c hnot1).trans (h01.2.2 m c hnot)

/-- Writing a single bit in `B.chunks` preserves `VecAt`, `MutationFrame`, memory lengths,
`all_some` on every memory, and updates only bit `idx` of `B`. -/
private theorem vecAt_unsafeBitSetIndex (s : Heap) (B : BitVector) (mem : Nat) (off size : I64)
    (slots : List (Option U64)) (ws : List U64) (idx : Nat) (val : Bool)
    (hv : VecAt s B.chunks mem off size slots) (hcont : s.contents B.chunks = ws.map some)
    (hmem : ∀ sl ∈ s.memories, sl.length < 2 ^ 60)
    (hidx : idx / 64 < ws.length) (hidxMax : idx + 1 ≤ 9223372036854775807) :
    let w' := scalar_set_word (ws.getD (idx / 64) (u64 0)) (idx % 64) val
    ∃ s' slots',
      (unsafeBitSetIndex B.chunks val (int ((idx + 1 : Nat) : Int))).run s = (.ok (), s') ∧
      VecAt s' B.chunks mem off size slots' ∧
      s'.contents B.chunks = (ws.set (idx / 64) w').map some ∧
      (∀ sl ∈ s'.memories, sl.length < 2 ^ 60) ∧
      MutationFrame s s' B.chunks ∧
      (∀ m : Nat, (s'.memories[m]?.getD []).length = (s.memories[m]?.getD []).length) ∧
      (∀ (m c : Nat), ((s.memories[m]?.getD [])[c]?.getD none).isSome = true →
        ((s'.memories[m]?.getD [])[c]?.getD none).isSome = true) ∧
      (∀ r, r / 64 < ws.length →
        Models1Group16.bitAt s' B r = if r = idx then val else Models1Group16.bitAt s B r) := by
  dsimp only
  let j := idx / 64
  let b := idx % 64
  let wOld := ws.getD j (u64 0)
  let w' := scalar_set_word wOld b val
  have hlenWs : ws.length = size.val.toNat := by
    have h1 := congrArg List.length hcont
    rw [hv.contents, vwWindow_length hv, List.length_map] at h1; exact h1.symm
  have hget := vecAt_read_word hv hcont j hidx
  have hSizeBound := ival_bounds size
  have hjVal : (int ((j + 1 : Nat) : Int)).val = (j : Int) + 1 := packedInt_val (j + 1) (by omega)
  have hjBounds : 1 ≤ (int ((j + 1 : Nat) : Int)).val ∧ (int ((j + 1 : Nat) : Int)).val ≤ size.val := by
    have h0 := hv.2.2.2.1
    clear wOld w' hmem hv hcont
    rw [hjVal]; exact ⟨by omega, by omega⟩
  have hjSub : ((int ((j + 1 : Nat) : Int)).val - 1).toNat = j := by
    clear wOld w' hmem hv hcont
    rw [hjVal]; omega
  let pos := (off.val - 1 + (int ((j + 1 : Nat) : Int)).val - 1).toNat
  have hposBounds : off.val - 1 ≤ (pos : Int) ∧ (pos : Int) < off.val - 1 + size.val ∧ pos < slots.length := by
    have h1 := hv.2.2.1
    have h2 := hv.2.2.2.1
    have h3 := hv.2.2.2.2.1
    clear wOld w' hmem hv hcont hget
    dsimp only [pos]
    omega
  let slots' := slots.set pos (some w')
  let s' : Heap := { s with memories := s.memories.set mem slots' }
  have hset := vwSet_run s B.chunks mem off size slots hv (int ((j + 1 : Nat) : Int)) hjBounds w'
  have hv' : VecAt s' B.chunks mem off size slots' := hv.set pos (some w')
  have hcont' : s'.contents B.chunks = (ws.set j w').map some := by
    rw [hv'.contents, vwWindow_set slots off size (int ((j + 1 : Nat) : Int)) (some w') hv.2.2.1 hjBounds.1,
      ← hv.contents, hcont, hjSub, ← List.map_set]
  have hmemLt : mem < s.memories.length := (List.getElem?_eq_some_iff.mp hv.2.1).choose
  have hmem' : ∀ sl ∈ s'.memories, sl.length < 2 ^ 60 := by
    intro sl hsl
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hsl
    have hmS : m < s.memories.length := by simpa only [s', List.length_set] using hm
    by_cases he : mem = m
    · subst he
      rw [show (s'.memories)[mem]'hm = slots' from List.getElem_set_self hm, List.length_set]
      exact hmem slots (List.mem_of_getElem? hv.2.1)
    · rw [show (s'.memories)[m]'hm = (s.memories)[m]'hmS from List.getElem_set_ne he hm]
      exact hmem _ (List.getElem_mem hmS)
  have hframe : MutationFrame s s' B.chunks := by
    refine ⟨rfl, List.length_set, fun m c hnot => ?_⟩
    by_cases hm : mem = m
    · subst hm
      have hposIn : InChunkWindow s B.chunks mem pos :=
        ⟨⟨(mem, off), size⟩, hv.1, rfl, hposBounds.1, hposBounds.2.1⟩
      have hnePos : pos ≠ c := fun he => hnot (he ▸ hposIn)
      simp only [s', List.getElem?_set_self hmemLt, hv.2.1, Option.getD_some, slots',
        List.getElem?_set_ne hnePos]
    · simp only [s', List.getElem?_set_ne hm]
  have hmemLens : ∀ m : Nat, (s'.memories[m]?.getD []).length = (s.memories[m]?.getD []).length := by
    intro m
    by_cases hm : mem = m
    · subst hm
      simp only [s', List.getElem?_set_self hmemLt, hv.2.1, Option.getD_some, slots', List.length_set]
    · simp only [s', List.getElem?_set_ne hm]
  have hsomePres : ∀ (m c : Nat), ((s.memories[m]?.getD [])[c]?.getD none).isSome = true →
      ((s'.memories[m]?.getD [])[c]?.getD none).isSome = true := by
    intro m c hs
    by_cases hm : mem = m
    · subst hm
      simp only [s', List.getElem?_set_self hmemLt, Option.getD_some, slots']
      by_cases hc : pos = c
      · subst hc
        rw [List.getElem?_set_self hposBounds.2.2]; rfl
      · rw [List.getElem?_set_ne hc]
        simpa only [hv.2.1, Option.getD_some] using hs
    · simpa only [s', List.getElem?_set_ne hm] using hs
  refine ⟨s', slots', ?_, hv', hcont', hmem', hframe, hmemLens, hsomePres, ?_⟩
  · exact scalar_internal_write_run s s' B.chunks (int ((idx + 1 : Nat) : Int))
      (int ((j + 1 : Nat) : Int)) (int (b : Int)) wOld val (scalar_chunks_nat idx hidxMax) hget hset
  · intro r hr
    have hrSome : (s.contents B.chunks)[r / 64]? = some (some (ws.getD (r / 64) (u64 0))) := by
      rw [hcont, List.getElem?_map, List.getElem?_eq_getElem hr, List.getElem_eq_getD]; rfl
    have hrSome' : (s'.contents B.chunks)[r / 64]? = some (some ((ws.set j w').getD (r / 64) (u64 0))) := by
      rw [hcont', List.getElem?_map, List.getElem?_eq_getElem (by rw [List.length_set]; exact hr), List.getElem_eq_getD]; rfl
    rw [bitAt_of_some (N := 1) s' B r _ hrSome', bitAt_of_some (N := 1) s B r _ hrSome,
      dequeWordGetSet ws j (r / 64) w' hidx]
    by_cases hch : j = r / 64
    · rw [if_pos hch]
      dsimp only [w', scalar_set_word]
      rw [scalar_set_word_bits wOld b (r % 64) val (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
      by_cases heq : r = idx
      · rw [if_pos heq, if_pos (heq ▸ rfl : r % 64 = b)]
      · rw [if_neg heq, if_neg (mod_ne_of_div_eq_ne hch heq), ← hch]
    · rw [if_neg hch, if_neg (ne_of_div_ne hch)]

private def deleteTailRangeBody (B : BitVector) (r : UnitRange I64) : BitMutationM BitVector := do
  let iF ← resizeLiftRange (first_OrdinalRange r)
  let iL ← resizeLiftRange (last_OrdinalRange r)
  if iF < int 1 then throw .bounds
  if iL > B.len then throw .bounds
  let count ← nativeUnitRangeLength r
  bitVectorDeleteRange (fun _ => count) B ⟨iF, iL⟩

private theorem shorten_chunks_for_delete (s : Heap) (handle mem : Nat) (off size : I64)
    (slots : List (Option U64)) (ws : List U64) (k : Nat)
    (hv : VecAt s handle mem off size slots)
    (hcont : s.contents handle = ws.map some)
    (hmem : ∀ sl ∈ s.memories, sl.length < 2 ^ 60)
    (hkle : k ≤ ws.length) :
    let delta : I64 := int (k : Int) - size
    ∃ mid slots',
      (∀ (cont : Unit → BitMutationM BitVector),
        (if delta < int 0 then deleteChunkEnd handle (-delta) >>= cont else cont ()).run s =
          (cont ()).run mid) ∧
      VecAt mid handle mem off (int (k : Int)) slots' ∧
      mid.contents handle = (ws.take k).map some ∧
      (∀ sl ∈ mid.memories, sl.length < 2 ^ 60) := by
  dsimp only
  have hSize0 := hv.2.2.2.1
  have hSizeBound := ival_bounds size
  have hwsLen : ws.length = size.val.toNat := by
    have h1 := congrArg List.length hcont
    rw [hv.contents, vwWindow_length hv, List.length_map] at h1; exact h1.symm
  have hcap : size.val < 2 ^ 60 := by
    have hsl := hmem slots (List.mem_of_getElem? hv.2.1)
    have h1 := hv.2.2.1
    have h2 := hv.2.2.2.2.1
    omega
  have hkVal : (int (k : Int)).val = (k : Int) := packedInt_val k (by omega)
  have hdeltaVal : (int (k : Int) - size).val = (k : Int) - size.val := by
    rw [ival_sub (int (k : Int)) size (by rw [hkVal]; omega), hkVal]
  have hnegDeltaVal : (-(int (k : Int) - size)).val = size.val - (k : Int) := by
    change wrapInt .i64 (-(int (k : Int) - size).val) = _
    rw [hdeltaVal, show -((k : Int) - size.val) = size.val - (k : Int) by omega]
    exact wrapInt_i64_of_bounds _ (by omega) (by omega)
  by_cases hd : (int (k : Int) - size).val < 0
  · obtain ⟨mid, slots', hdel, hvMid, hcontMid, hmemMid⟩ :=
      deleteChunkEnd_vecAt s handle mem off size slots hv hmem (-(int (k : Int) - size))
        (by rw [hnegDeltaVal]; omega) (by rw [hnegDeltaVal]; omega) (by rw [hnegDeltaVal]; omega)
    have hszEq : size - (-(int (k : Int) - size)) = int (k : Int) := by
      apply Subtype.ext
      rw [ival_sub _ _ (by rw [hnegDeltaVal]; omega), hnegDeltaVal, hkVal]; omega
    rw [hszEq] at hvMid
    have hdLt : int (k : Int) - size < int 0 := by
      change (int (k : Int) - size).val < (int 0).val; rw [int_zero_val]; exact hd
    refine ⟨mid, slots', fun cont => by rw [if_pos hdLt, shape_run_bind, hdel], hvMid, ?_, hmemMid⟩
    have htakeIdx : (size.val - (-(int (k : Int) - size)).val).toNat = k := by
      rw [hnegDeltaVal]; omega
    rw [hcontMid, htakeIdx, hcont, ← List.map_take]
  · have hszEq : size = int (k : Int) := by
      apply Subtype.ext; rw [hkVal]; omega
    have hdNotLt : ¬ int (k : Int) - size < int 0 := by
      change ¬ ((int (k : Int) - size).val < (int 0).val); rw [int_zero_val]; exact hd
    refine ⟨s, slots, fun cont => by rw [if_neg hdNotLt], hszEq ▸ hv, ?_, hmem⟩
    have hkeq : k = ws.length := by omega
    rw [hcont, hkeq, List.take_length]

private theorem deleteTailRangeBody_zero (s mid : Heap) (B : BitVector)
    (r : UnitRange I64) (iF iL count newL oldChunks nc : I64)
    (hfirst : first_OrdinalRange r = .ok iF)
    (hlast : last_OrdinalRange r = .ok iL)
    (hnotLt : ¬ iF < int 1) (hnotGt : ¬ iL > B.len)
    (hcount : nativeUnitRangeLength r = pure count)
    (hnewL : B.len - count = newL)
    (hlen : (mutableLength B.chunks).run s = (.ok oldChunks, s))
    (hnc : numBitChunks newL = nc)
    (hcopy : (copyChunks B.chunks iF B.chunks (iL + int 1) (B.len - iL)).run s = (.ok (), s))
    (hshort : ∀ (cont : Unit → BitMutationM BitVector),
      (if nc - oldChunks < int 0 then deleteChunkEnd B.chunks (-(nc - oldChunks)) >>= cont else cont ()).run s =
        (cont ()).run mid)
    (hnotPos : ¬ newL > int 0) :
    (deleteTailRangeBody B r).run s = (.ok ({ B with len := newL } : BitVector), mid) := by
  unfold deleteTailRangeBody bitVectorDeleteRange
  dsimp only [BitVector] at *
  simp only [hfirst, hlast, resizeLiftRange, shape_run_bind, shape_run_pure,
    hnotLt, hnotGt, ite_false, hcount, hnewL, hlen, hnc, hcopy]
  rw [hshort]
  simp only [hnotPos, ite_false, shape_run_pure]

private theorem deleteTailRangeBody_pos (s mid after : Heap) (B : BitVector)
    (r : UnitRange I64) (iF iL count newL oldChunks nc midLen : I64) (lastWord : U64)
    (hfirst : first_OrdinalRange r = .ok iF)
    (hlast : last_OrdinalRange r = .ok iL)
    (hnotLt : ¬ iF < int 1) (hnotGt : ¬ iL > B.len)
    (hcount : nativeUnitRangeLength r = pure count)
    (hnewL : B.len - count = newL)
    (hlen : (mutableLength B.chunks).run s = (.ok oldChunks, s))
    (hnc : numBitChunks newL = nc)
    (hcopy : (copyChunks B.chunks iF B.chunks (iL + int 1) (B.len - iL)).run s = (.ok (), s))
    (hshort : ∀ (cont : Unit → BitMutationM BitVector),
      (if nc - oldChunks < int 0 then deleteChunkEnd B.chunks (-(nc - oldChunks)) >>= cont else cont ()).run s =
        (cont ()).run mid)
    (hpos : newL > int 0)
    (hlenMid : (mutableLength B.chunks).run mid = (.ok midLen, mid))
    (hget : (mutableGet B.chunks midLen).run mid = (.ok lastWord, mid))
    (hset : (mutableSet B.chunks (and_int lastWord (maskEnd newL)) midLen).run mid = (.ok (), after)) :
    (deleteTailRangeBody B r).run s = (.ok ({ B with len := newL } : BitVector), after) := by
  unfold deleteTailRangeBody bitVectorDeleteRange
  dsimp only [BitVector] at *
  simp only [hfirst, hlast, resizeLiftRange, shape_run_bind, shape_run_pure,
    hnotLt, hnotGt, ite_false, hcount, hnewL, hlen, hnc, hcopy]
  rw [hshort]
  simp only [hpos, ite_true, shape_run_bind, hlenMid, hget, hset, shape_run_pure]

private theorem nativeUnitRangeLength_colon_eq (i len : I64)
    (hi : 1 ≤ i.val) (hlen0 : 0 ≤ len.val) (hle : i.val ≤ len.val + 1) :
    nativeUnitRangeLength (⟨i, len⟩ : UnitRange I64) =
      (pure (len - int ((i.val - 1).toNat : Int)) : BitMutationM I64) := by
  have hBLenBound := ival_bounds len
  have hiBound := ival_bounds i
  let kept := (i.val - 1).toNat
  have hkeptVal : (int (kept : Int)).val = (kept : Int) := packedInt_val kept (by dsimp only [kept]; omega)
  unfold nativeUnitRangeLength resizeLiftRange
  simp only [length_AbstractUnitRange, JFirst.first, JLast.last, first_OrdinalRange,
    last_OrdinalRange, JFieldStart.start, JFieldStop.stop, convert_self, bind, Except.bind,
    pure, JType.isSigned, Bool.true_or, ite_true, JInteger.integer,
    liftIntegerConvertI64]
  apply congrArg (fun x : I64 => (pure x : BitMutationM I64))
  have hsub1 : (len - i).val = len.val - i.val := ival_sub len i (by omega)
  have hsub2 : (len - int (kept : Int)).val = len.val - (kept : Int) := by
    rw [ival_sub len (int (kept : Int)) (by rw [hkeptVal]; dsimp only [kept]; omega), hkeptVal]
  apply Subtype.ext
  change wrapInt .i64 ((JOneunit.oneunit : I64).val + (len - i).val) = (len - int (kept : Int)).val
  rw [oneunit_iv, hsub1, hsub2]
  have he : 1 + (len.val - i.val) = len.val - (kept : Int) := by dsimp only [kept]; omega
  rw [he]
  exact wrapInt_i64_of_bounds _ (by dsimp only [kept]; omega) (by dsimp only [kept]; omega)

private theorem readable_with_len (s : Heap) (B : BitVector) (newLen : I64)
    (hvalid : s.validVector B.chunks) (hlen0 : 0 ≤ newLen.val) (hN : (1 : Nat) < 2 ^ 63)
    (hroom : (newLen.val.toNat + 63) / 64 ≤ (s.contents B.chunks).length)
    (hall : ∀ cell ∈ s.contents B.chunks, cell.isSome = true)
    (hmem : ∀ sl ∈ s.memories, sl.length < 2 ^ 60) :
    Readable s ({ B with len := newLen } : BitVector) := by
  refine ⟨hvalid, hlen0, hN, ?_, ?_, ?_, ?_, hroom, hall, hmem⟩
  · simp only [bitArraySizeRanked, ite_true, List.length_singleton]
  · intro d hd
    simp only [bitArraySizeRanked, ite_true, List.mem_singleton] at hd
    subst hd; exact hlen0
  · intro hne; exact False.elim (hne rfl)
  · simp only [bitArraySizeRanked, ite_true, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, Nat.mul_one]

private theorem packed_zero_with_len (s : Heap) (B : BitVector) (newLen : I64)
    (hvalid : s.validVector B.chunks) (hval0 : newLen.val = 0) (hN : (1 : Nat) < 2 ^ 63)
    (hcont0 : s.contents B.chunks = [])
    (hmem : ∀ sl ∈ s.memories, sl.length < 2 ^ 60) :
    Packed s ({ B with len := newLen } : BitVector) := by
  have hlen0 : 0 ≤ newLen.val := by rw [hval0]; exact Int.le_refl 0
  have htoNat0 : newLen.val.toNat = 0 := by rw [hval0]; rfl
  have hread : Readable s ({ B with len := newLen } : BitVector) :=
    readable_with_len s B newLen hvalid hlen0 hN
      (by rw [hcont0, htoNat0]; exact Nat.le_refl 0)
      (by intro cell hc; rw [hcont0] at hc; cases hc)
      hmem
  refine ⟨hread, ?_, ?_⟩
  · change (s.contents B.chunks).length = (newLen.val.toNat + 63) / 64
    rw [hcont0, htoNat0]; rfl
  · intro w _ hmod
    exfalso
    change newLen.val.toNat % 64 ≠ 0 at hmod
    rw [htoNat0] at hmod
    exact hmod rfl

private theorem deleteNativeTailRange_pos_post (s after : Heap) (B : BitVector)
    (h : Readable s B) (mem : Nat) (off newLen : I64)
    (slots'' : List (Option U64)) (ws : List U64) (kept k : Nat) (wOld wMasked : U64)
    (hcont : s.contents B.chunks = ws.map some)
    (hkPos : 0 < kept) (hkeptMax : kept ≤ 9223372036854775807)
    (hnewLen : newLen = int (kept : Int))
    (hkeptVal : newLen.val = (kept : Int))
    (hkDef : k = (kept + 63) / 64) (hkle : k ≤ ws.length)
    (hvAfter : VecAt after B.chunks mem off (int (k : Int)) slots'')
    (hcontAfter : after.contents B.chunks = ((ws.take k).set (k - 1) wMasked).map some)
    (hmemAfter : ∀ sl ∈ after.memories, sl.length < 2 ^ 60)
    (hwOld : wOld = (ws.take k).getD (k - 1) (u64 0))
    (hwMasked : wMasked = and_int wOld (maskEnd newLen)) :
    Packed after ({ B with len := newLen } : BitVector) ∧
    ∀ p < kept, Models1Group16.bitAt after ({ B with len := newLen } : BitVector) p =
      Models1Group16.bitAt s B p := by
  have hckPos : 0 < k := by rw [hkDef]; omega
  have htakeLen : (ws.take k).length = k := by rw [List.length_take, Nat.min_eq_left hkle]
  have hkSubLt : k - 1 < (ws.take k).length := by rw [htakeLen]; exact Nat.sub_lt hckPos Nat.zero_lt_one
  have hwsFinalLen : ((ws.take k).set (k - 1) wMasked).length = k := by rw [List.length_set, htakeLen]
  have hlen0 : 0 ≤ newLen.val := by rw [hkeptVal]; exact Int.natCast_nonneg kept
  have htoNat : newLen.val.toNat = kept := by rw [hkeptVal, Int.toNat_natCast]
  refine ⟨?_, ?_⟩
  · have hread' : Readable after ({ B with len := newLen } : BitVector) :=
      readable_with_len after B newLen hvAfter.valid hlen0 h.2.2.1
        (by rw [hcontAfter, List.length_map, hwsFinalLen, hkDef, htoNat]; exact Nat.le_refl _)
        (by intro cell hc; rw [hcontAfter, List.mem_map] at hc; obtain ⟨_, _, rfl⟩ := hc; rfl)
        hmemAfter
    refine ⟨hread', ?_, ?_⟩
    · change (after.contents B.chunks).length = (newLen.val.toNat + 63) / 64
      rw [hcontAfter, List.length_map, hwsFinalLen, hkDef, htoNat]
    · intro w hgl hmod
      change newLen.val.toNat % 64 ≠ 0 at hmod
      change w.val.toNat < 2 ^ (newLen.val.toNat % 64)
      rw [htoNat] at hmod ⊢
      change (after.contents B.chunks).getLast? = some (some w) at hgl
      rw [hcontAfter, List.getLast?_map, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by rw [hwsFinalLen]; exact Nat.sub_lt hckPos Nat.zero_lt_one),
        List.getElem_eq_getD (fallback := u64 0), hwsFinalLen] at hgl
      have hwEq := Option.some.inj (Option.some.inj hgl)
      have hgetMasked : ((ws.take k).set (k - 1) wMasked).getD (k - 1) (u64 0) = wMasked := by
        rw [dequeWordGetSet (ws.take k) (k - 1) (k - 1) wMasked hkSubLt, if_pos rfl]
      rw [← hwEq, hgetMasked, u64_lt_pow_iff _ (kept % 64) (Nat.mod_lt _ (by decide))]
      intro b hrb hb64
      rw [hwMasked, hnewLen, dequePackedAnd, packedMask_last_bit kept b hkPos hkeptMax,
        decide_eq_false (kept_last_bit_out hkPos hmod hrb hb64), Bool.and_false]
  · intro p hp
    have hpk : p / 64 < k := by rw [hkDef]; exact div64_lt_room hp (Nat.le_refl _)
    have hsomeOld : (s.contents B.chunks)[p / 64]? = some (some (ws.getD (p / 64) (u64 0))) := by
      rw [hcont, List.getElem?_map, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hpk hkle), List.getElem_eq_getD]; rfl
    have hsomeNew : (after.contents ({ B with len := newLen } : BitVector).chunks)[p / 64]? =
        some (some (((ws.take k).set (k - 1) wMasked).getD (p / 64) (u64 0))) := by
      change (after.contents B.chunks)[p / 64]? = _
      rw [hcontAfter, List.getElem?_map, List.getElem?_eq_getElem (by rw [hwsFinalLen]; exact hpk), List.getElem_eq_getD]; rfl
    rw [bitAt_of_some (N := 1) after ({ B with len := newLen } : BitVector) p _ hsomeNew,
      bitAt_of_some (N := 1) s B p _ hsomeOld,
      dequeWordGetSet (ws.take k) (k - 1) (p / 64) wMasked hkSubLt]
    by_cases hlastC : k - 1 = p / 64
    · rw [if_pos hlastC, hwMasked, hnewLen, hwOld, dequePackedAnd, packedMask_last_bit kept (p % 64) hkPos hkeptMax,
        decide_eq_true (kept_last_bit_in hp (hkDef ▸ hlastC)), Bool.and_true]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hlastC, List.getElem?_take_of_lt hpk]
    · rw [if_neg hlastC, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hpk]

/-- Tail deletion via `deleteTailRangeBody B (colon_T_T_Real i B.len)` for both
normal (`1 ≤ i.val ≤ B.len.val + 1`) and `typemax`-overflow (`i.val < 1`) endpoints. -/
private theorem deleteNativeTailRange_colon_run (s : Heap) (B : BitVector) (i : I64)
    (h : Readable s B) (hle : i.val ≤ B.len.val + 1) :
    let run := (do
      let r ← resizeLiftRange (colon_T_T_Real i B.len)
      deleteTailRangeBody B r).run s
    if i.val < 1 then
      run = (.error .bounds, s)
    else
      let kept := (i.val - 1).toNat
      let B' : BitVector := { B with len := int (kept : Int) }
      ∃ after : Heap,
        run = (.ok B', after) ∧
        (int (kept : Int)).val = (kept : Int) ∧
        Packed after B' ∧
        ∀ p < kept, Models1Group16.bitAt after B' p =
          Models1Group16.bitAt s B p := by
  dsimp only
  have h0 := int_zero_val
  have h1 := int_one_val
  have hBLenBound := ival_bounds B.len
  have hiBound := ival_bounds i
  by_cases hneg : i.val < 1
  · rw [if_pos hneg]
    have hord : i.val ≤ B.len.val := by have := h.2.1; omega
    let r : UnitRange I64 := ⟨i, B.len⟩
    have hcolon : colon_T_T_Real i B.len = .ok r := by
      have hc := colon_unit i B.len
      simpa only [JColon2.colon, unitStop, hord, dite_true] using hc
    have hfirst : first_OrdinalRange r = .ok i := by
      simp only [first_OrdinalRange, JFieldStart.start, r, convert_self]
    have hlast : last_OrdinalRange r = .ok B.len := by
      simp only [last_OrdinalRange, JFieldStop.stop, r, convert_self]
    rw [shape_run_bind]
    simp only [hcolon, resizeLiftRange, shape_run_pure]
    unfold deleteTailRangeBody
    simp only [shape_run_bind, hfirst, hlast, resizeLiftRange, shape_run_pure,
      show i < int 1 from hneg, ite_true, shape_run_throw]
  · rw [if_neg hneg]
    let kept := (i.val - 1).toNat
    have hkeptLe : kept ≤ B.len.val.toNat := by dsimp only [kept]; have := h.2.1; omega
    have hkeptVal : (int (kept : Int)).val = (kept : Int) := packedInt_val kept (by omega)
    let r : UnitRange I64 := ⟨i, B.len⟩
    have hcolon : colon_T_T_Real i B.len = .ok r := by
      have hc := colon_unit i B.len
      have hstop : unitStop i B.len = B.len := by
        unfold unitStop
        by_cases hord : i.val ≤ B.len.val
        · simp only [hord, dite_true]
        · simp only [hord, dite_false]; apply Subtype.ext; dsimp only; omega
      simpa only [JColon2.colon, hstop] using hc
    have hfirst : first_OrdinalRange r = .ok i := by
      simp only [first_OrdinalRange, JFieldStart.start, r, convert_self]
    have hlast : last_OrdinalRange r = .ok B.len := by
      simp only [last_OrdinalRange, JFieldStop.stop, r, convert_self]
    have hcount : nativeUnitRangeLength r = (pure (B.len - int (kept : Int)) : BitMutationM I64) :=
      nativeUnitRangeLength_colon_eq i B.len (by omega) h.2.1 hle
    have htarget : B.len - (B.len - int (kept : Int)) = int (kept : Int) := by
      have hsub1 : (B.len - int (kept : Int)).val = B.len.val - (kept : Int) := by
        rw [ival_sub B.len (int (kept : Int)) (by rw [hkeptVal]; have := h.2.1; omega), hkeptVal]
      apply Subtype.ext
      rw [ival_sub _ _ (by rw [hsub1]; have := h.2.1; omega), hsub1, hkeptVal]; omega
    have hzero : B.len - B.len = int 0 := by
      apply Subtype.ext; rw [ival_sub B.len B.len (by omega), h0]; omega
    obtain ⟨mem, off, size, slots, hv⟩ := validVector_vecAt h.1
    obtain ⟨ws, hcont⟩ := contents_all_some_words h.2.2.2.2.2.2.2.2.1
    have hmem := h.2.2.2.2.2.2.2.2.2
    let k := (kept + 63) / 64
    have hroom : (B.len.val.toNat + 63) / 64 ≤ ws.length := by
      have hr := h.2.2.2.2.2.2.2.1; rw [hcont, List.length_map] at hr; exact hr
    have hkle : k ≤ ws.length := by dsimp only [k]; omega
    have hnc : numBitChunks (int (kept : Int)) = int (k : Int) := by
      have h1' := scalar_num_chunks (int (kept : Int)) (by rw [hkeptVal]; omega)
      apply Subtype.ext
      rw [h1', hkeptVal, packedInt_val k (by dsimp only [k]; omega)]
      dsimp only [k]; omega
    obtain ⟨mid, slots', hshortRun, hvMid, hcontMid, hmemMid⟩ :=
      shorten_chunks_for_delete s B.chunks mem off size slots ws k hv hcont hmem hkle
    have htakeLen : (ws.take k).length = k := by rw [List.length_take, Nat.min_eq_left hkle]
    have hnotLt : ¬ i < int 1 := by change ¬ i.val < (int 1).val; rw [h1]; exact hneg
    have hnotGt : ¬ B.len > B.len := Int.lt_irrefl _
    have hcopyZero : (copyChunks B.chunks i B.chunks (B.len + int 1) (B.len - B.len)).run s = (.ok (), s) := by
      rw [hzero, resizeCopyZero B.chunks B.chunks i (B.len + int 1)]; rfl
    by_cases hk0 : kept = 0
    · have hnotPos : ¬ int (kept : Int) > int 0 := by
        change ¬ ((int 0).val < (int (kept : Int)).val); rw [h0, hkeptVal, hk0]; exact Int.lt_irrefl 0
      have hkZero : k = 0 := by dsimp only [k]; rw [hk0]
      have hrunZero : ((do
          let r ← resizeLiftRange (colon_T_T_Real i B.len)
          deleteTailRangeBody B r) : BitMutationM BitVector).run s =
          (.ok ({ B with len := int (kept : Int) } : BitVector), mid) := by
        rw [shape_run_bind]
        simp only [hcolon, resizeLiftRange, shape_run_pure]
        exact deleteTailRangeBody_zero s mid B r i B.len (B.len - int (kept : Int)) (int (kept : Int))
          size (int (k : Int)) hfirst hlast hnotLt hnotGt hcount htarget
          (mutableLength_run s B.chunks ⟨(mem, off), size⟩ hv.1) hnc hcopyZero hshortRun hnotPos
      have hval0 : (int (kept : Int)).val = 0 := by rw [hkeptVal, hk0]; rfl
      have hcont0 : mid.contents B.chunks = [] := by rw [hcontMid, hkZero, List.take_zero, List.map_nil]
      exact ⟨mid, hrunZero, hkeptVal,
        packed_zero_with_len mid B (int (kept : Int)) hvMid.valid hval0 h.2.2.1 hcont0 hmemMid,
        fun p hp => False.elim (Nat.not_lt_zero p (hk0 ▸ hp))⟩
    · have hkPos : 0 < kept := Nat.pos_of_ne_zero hk0
      have hkeptMax : kept ≤ 9223372036854775807 := by dsimp only [kept]; omega
      have hkPosI : int (kept : Int) > int 0 := by
        change (int 0).val < (int (kept : Int)).val; rw [h0, hkeptVal]; omega
      have hckPos : 0 < k := by dsimp only [k]; omega
      have hlenMid : (mutableLength B.chunks).run mid = (.ok (int (k : Int)), mid) :=
        mutableLength_run mid B.chunks ⟨(mem, off), int (k : Int)⟩ hvMid.1
      have hlastIdx : k - 1 + 1 = k := Nat.sub_add_cancel hckPos
      have hkSubLt : k - 1 < (ws.take k).length := by rw [htakeLen]; exact Nat.sub_lt hckPos Nat.zero_lt_one
      have hgetLast := vecAt_read_word hvMid hcontMid (k - 1) hkSubLt
      rw [hlastIdx] at hgetLast
      obtain ⟨wOld, hwOld⟩ : ∃ x : U64, x = (ws.take k).getD (k - 1) (u64 0) := ⟨_, rfl⟩
      obtain ⟨wMasked, hwMasked⟩ : ∃ x : U64, x = and_int wOld (maskEnd (int (kept : Int))) := ⟨_, rfl⟩
      rw [← hwOld] at hgetLast
      obtain ⟨after, slots'', hsetLast, hvAfter, hcontAfter, hmemAfter⟩ :=
        vecAt_write_word hvMid hcontMid hmemMid (k - 1) hkSubLt wMasked
      rw [hlastIdx] at hsetLast
      have hrunAfter : ((do
          let r ← resizeLiftRange (colon_T_T_Real i B.len)
          deleteTailRangeBody B r) : BitMutationM BitVector).run s =
          (.ok ({ B with len := int (kept : Int) } : BitVector), after) := by
        rw [shape_run_bind]
        simp only [hcolon, resizeLiftRange, shape_run_pure]
        exact deleteTailRangeBody_pos s mid after B r i B.len (B.len - int (kept : Int)) (int (kept : Int))
          size (int (k : Int)) (int (k : Int)) wOld hfirst hlast hnotLt hnotGt hcount htarget
          (mutableLength_run s B.chunks ⟨(mem, off), size⟩ hv.1) hnc hcopyZero hshortRun hkPosI hlenMid hgetLast
          (hwMasked ▸ hsetLast)
      obtain ⟨hpackAfter, hbitsAfter⟩ :=
        deleteNativeTailRange_pos_post s after B h mem off (int (kept : Int)) slots'' ws kept k wOld wMasked
          hcont hkPos hkeptMax rfl hkeptVal rfl hkle hvAfter hcontAfter hmemAfter hwOld hwMasked
      exact ⟨after, hrunAfter, hkeptVal, hpackAfter, hbitsAfter⟩

/-- Strictly increasing positive `I64` list satisfies `r + 1 ≤ l[r].val`. -/
private theorem strictly_inc_lower_bound (l : List I64) (hpos : ∀ x ∈ l, 1 ≤ x.val)
    (hpair : l.Pairwise (fun a b => a.val < b.val)) :
    ∀ r (hr : r < l.length), (r : Int) + 1 ≤ (l[r]'hr).val := by
  induction l with
  | nil => intro r hr; cases hr
  | cons x xs ih =>
      intro r hr
      have hx1 : 1 ≤ x.val := hpos x List.mem_cons_self
      have hpc := List.pairwise_cons.mp hpair
      cases r with
      | zero => simpa using hx1
      | succ r' =>
          have hr' : r' < xs.length := by simpa using hr
          have aux : ∀ (m : List I64) (lo : Int),
              (∀ y ∈ m, lo < y.val) → m.Pairwise (fun a b => a.val < b.val) →
              ∀ q (hq : q < m.length), lo + (q : Int) + 1 ≤ (m[q]'hq).val := by
            intro m
            induction m with
            | nil => intro _ _ _ q hq; cases hq
            | cons a as iha =>
                intro lo hlo hp q hq
                have ha : lo < a.val := hlo a List.mem_cons_self
                have hpa := List.pairwise_cons.mp hp
                cases q with
                | zero => simp only [List.getElem_cons_zero]; omega
                | succ q' =>
                    have hq' : q' < as.length := by simpa using hq
                    have hrec := iha a.val hpa.1 hpa.2 q' hq'
                    simp only [List.getElem_cons_succ]; omega
          have h := aux xs x.val hpc.1 hpc.2 r' hr'
          simp only [List.getElem_cons_succ]; omega

/-- If `l` is strictly increasing in `[1, 2^63 - 1]` of length `2^63 - 1`, then `l[r].val = r + 1`. -/
private theorem strictly_inc_full_eq (l : List I64) (hpos : ∀ x ∈ l, 1 ≤ x.val ∧ x.val ≤ 2 ^ 63 - 1)
    (hpair : l.Pairwise (fun a b => a.val < b.val)) (hlen : l.length = 2 ^ 63 - 1) :
    ∀ r (hr : r < l.length), (l[r]'hr).val = (r : Int) + 1 := by
  have hlo := strictly_inc_lower_bound l (fun x hx => (hpos x hx).1) hpair
  have hhi : ∀ (m : List I64) (hi : Int),
      (∀ y ∈ m, y.val ≤ hi) → m.Pairwise (fun a b => a.val < b.val) →
      ∀ q (hq : q < m.length), (m[q]'hq).val + ((m.length - 1 - q : Nat) : Int) ≤ hi := by
    intro m
    induction m with
    | nil => intro _ _ _ q hq; cases hq
    | cons a as iha =>
        intro hi hhi hp q hq
        have hpa := List.pairwise_cons.mp hp
        cases q with
        | zero =>
            cases as with
            | nil => simp only [List.length_singleton, Nat.sub_self, Nat.sub_zero, List.getElem_cons_zero]
                     have := hhi a List.mem_cons_self; omega
            | cons b bs =>
                have hrec := iha hi (fun y hy => hhi y (List.mem_cons_of_mem a hy)) hpa.2 0 (by simp)
                have hab : a.val < b.val := hpa.1 b List.mem_cons_self
                simp only [List.length_cons, List.getElem_cons_zero] at hrec ⊢
                omega
        | succ q' =>
            have hq' : q' < as.length := by simpa using hq
            have hrec := iha hi (fun y hy => hhi y (List.mem_cons_of_mem a hy)) hpa.2 q' hq'
            simp only [List.length_cons, List.getElem_cons_succ] at hrec ⊢
            omega
  intro r hr
  have h1 := hlo r hr
  have h2 := hhi l (2 ^ 63 - 1) (fun x hx => (hpos x hx).2) hpair r hr
  omega

private theorem forIn_keepHeader_congr {α β : Type} (l : List α)
    (f g : α → β → KeepHeaderM' (ForInStep β))
    (hfg : ∀ a b h s, (((f a b).run h).run).run s = (((g a b).run h).run).run s) :
    ∀ (init : β) (h : BitVector) (s : Heap),
      (((forIn l init f).run h).run).run s = (((forIn l init g).run h).run).run s := by
  induction l with
  | nil => intro _ _ _; rfl
  | cons a rest ih =>
      intro init h s
      rw [List.forIn_cons, List.forIn_cons, keepHeader_bind, keepHeader_bind, hfg a init h s]
      cases (((g a init).run h).run).run s with
      | mk r1 st1 =>
          cases r1 with
          | error _ => rfl
          | ok r2 =>
              cases r2 with
              | error _ => rfl
              | ok pair =>
                  rcases pair with ⟨step, hdr1⟩
                  cases step with
                  | done _ => rfl
                  | yield nxt => exact ih nxt hdr1 st1

private theorem forIn_keepM_congr {α β : Type} (l : List α)
    (f g : α → β → KeepM' (ForInStep β))
    (hfg : ∀ a b s, ((f a b).run).run s = ((g a b).run).run s) :
    ∀ (init : β) (s : Heap),
      ((forIn l init f).run).run s = ((forIn l init g).run).run s := by
  induction l with
  | nil => intro _ _; rfl
  | cons a rest ih =>
      intro init s
      rw [List.forIn_cons, List.forIn_cons, keepM_bind, keepM_bind, hfg a init s]
      cases ((g a init).run).run s with
      | mk r1 st1 =>
          cases r1 with
          | error _ => rfl
          | ok r2 =>
              cases r2 with
              | error _ => rfl
              | ok step =>
                  cases step with
                  | done _ => rfl
                  | yield nxt => exact ih nxt st1

/-- Splitting `forIn (l1 ++ l2)` in `KeepHeaderM'` when `f` never returns `.done`. -/
private theorem forIn_keepHeader_append_yielding {α β : Type} (l1 l2 : List α) (init : β)
    (f : α → β → KeepHeaderM' (ForInStep β))
    (hyield : ∀ a b h s r h' s', (((f a b).run h).run).run s = (.ok (.ok (r, h')), s') → ∃ b', r = .yield b')
    (h0 h1 : BitVector) (s0 s1 : Heap) (mid : β)
    (hrun1 : (((forIn l1 init f).run h0).run).run s0 = (.ok (.ok (mid, h1)), s1)) :
    (((forIn (l1 ++ l2) init f).run h0).run).run s0 = (((forIn l2 mid f).run h1).run).run s1 := by
  induction l1 generalizing init h0 s0 with
  | nil =>
      rw [List.forIn_nil, keepHeader_pure] at hrun1
      rw [List.nil_append]
      cases hrun1; rfl
  | cons a rest ih =>
      rw [List.forIn_cons, keepHeader_bind] at hrun1
      rw [List.cons_append, List.forIn_cons, keepHeader_bind]
      cases hf : (((f a init).run h0).run).run s0 with
      | mk r1 st1 =>
          rw [hf] at hrun1
          cases r1 with
          | error _ => cases hrun1
          | ok r2 =>
              cases r2 with
              | error _ => cases hrun1
              | ok pair =>
                  rcases pair with ⟨step, hdr1⟩
                  obtain ⟨next, rfl⟩ := hyield a init h0 s0 step hdr1 st1 hf
                  exact ih next hdr1 st1 hrun1

/-- Splitting `forIn (l1 ++ l2)` in `KeepM'` when `f` never returns `.done`. -/
private theorem forIn_keepM_append_yielding {α β : Type} (l1 l2 : List α) (init : β)
    (f : α → β → KeepM' (ForInStep β))
    (hyield : ∀ a b s r s', ((f a b).run).run s = (.ok (.ok r), s') → ∃ b', r = .yield b')
    (s0 s1 : Heap) (mid : β)
    (hrun1 : ((forIn l1 init f).run).run s0 = (.ok (.ok mid), s1)) :
    ((forIn (l1 ++ l2) init f).run).run s0 = ((forIn l2 mid f).run).run s1 := by
  induction l1 generalizing init s0 with
  | nil =>
      rw [List.forIn_nil, keepM_pure] at hrun1
      rw [List.nil_append]
      cases hrun1; rfl
  | cons a rest ih =>
      rw [List.forIn_cons, keepM_bind] at hrun1
      rw [List.cons_append, List.forIn_cons, keepM_bind]
      cases hf : ((f a init).run).run s0 with
      | mk r1 st1 =>
          rw [hf] at hrun1
          cases r1 with
          | error _ => cases hrun1
          | ok r2 =>
              cases r2 with
              | error _ => cases hrun1
              | ok step =>
                  obtain ⟨next, rfl⟩ := hyield a init s0 step st1 hf
                  exact ih next st1 hrun1

private theorem keepFirst_eq (hdr : BitVector) :
    JuliaLean.base.abstractarray.firstindexArray
      (fun B => JuliaLean.base.abstractarray.eachindexLinearVector
        (JuliaLean.base.abstractarray.axes1
          (JuliaLean.base.abstractarray.axesDefault
            (fun (B : BitVector) => pure (bitArraySizeRanked B))
            JuliaLean.base.range.unchecked_oneto)) B)
      (fun r => pure (JuliaLean.base.range.first_OneTo r)) hdr = .ok (int 1) := rfl

private theorem keepLast_eq
    (f : JuliaLean.base.range.Exc → JuliaLean.base.abstractarray.ArrayError)
    (hdr : BitVector) :
    JuliaLean.base.abstractarray.lastindexArray
      (fun B => JuliaLean.base.abstractarray.eachindexLinearVector
        (JuliaLean.base.abstractarray.axes1
          (JuliaLean.base.abstractarray.axesDefault
            (fun (B : BitVector) => pure (bitArraySizeRanked B))
            JuliaLean.base.range.unchecked_oneto)) B)
      (fun r => (JuliaLean.base.range.last_OrdinalRange r).mapError f) hdr = .ok hdr.len := by
  have h1a : (JuliaLean.base.abstractarray.int 1).val = 1 := rfl
  simp [JuliaLean.base.abstractarray.lastindexArray, JuliaLean.base.abstractarray.eachindexLinearVector,
    JuliaLean.base.abstractarray.axes1, JuliaLean.base.abstractarray.axesDefault,
    JuliaLean.base.abstractarray.tupleGet, bitArraySizeRanked, JuliaLean.base.range.unchecked_oneto,
    JuliaLean.base.range.last_OrdinalRange, JuliaLean.base.range.JFieldStop.stop, convert_self,
    Except.mapError, h1a] <;> rfl

private theorem nextind_i64 (hdr : BitVector) (x : I64) :
    JuliaLean.base.abstractarray.nextind
      (fun y => JuliaLean.base.abstractarray.liftJulia (JuliaLean.base.int.convert .i64 y)) hdr x =
      .ok (x + int 1) := by
  simp [JuliaLean.base.abstractarray.nextind, JuliaLean.base.abstractarray.liftJulia,
    JuliaLean.base.int.convert, JInt.convert, x.property]; rfl

private theorem keepEach_eq (B mask : BitVector) (hlen : mask.len = B.len)
    (mismatch : JuliaLean.base.range.OneTo I64 → List (JuliaLean.base.range.OneTo I64) →
      JuliaLean.base.abstractarray.Result (JuliaLean.base.range.OneTo I64)) :
    (do
      let axis ← JuliaLean.base.abstractarray.eachindexLinearMany
        (A := BitVector) (n := 1) (B := fun _ => BitVector)
        (fun B => JuliaLean.base.abstractarray.eachindexLinearVector
          (JuliaLean.base.abstractarray.axes1
            (JuliaLean.base.abstractarray.axesDefault
              (fun (B : BitVector) => pure (bitArraySizeRanked B))
              JuliaLean.base.range.unchecked_oneto)) B)
        (fun _ B => JuliaLean.base.abstractarray.eachindexLinearVector
          (JuliaLean.base.abstractarray.axes1
            (JuliaLean.base.abstractarray.axesDefault
              (fun (B : BitVector) => pure (bitArraySizeRanked B))
              JuliaLean.base.range.unchecked_oneto)) B)
        (fun a b => JuliaLean.base.int.eq_int a.stop b.stop) mismatch B (fun _ => mask)
      return intRange (int 1) axis.stop : JuliaLean.base.abstractarray.Result (List I64)) =
      .ok (intRange (int 1) B.len) := by
  have heqInt : JuliaLean.base.int.eq_int B.len mask.len = true := by
    rw [hlen, eq_int_i64]; exact decide_eq_true rfl
  have h1a : (JuliaLean.base.abstractarray.int 1).val = 1 := rfl
  simp [JuliaLean.base.abstractarray.eachindexLinearMany, JuliaLean.base.abstractarray.eachindexLinearVector,
    JuliaLean.base.abstractarray.axes1, JuliaLean.base.abstractarray.axesDefault,
    JuliaLean.base.abstractarray.tupleGet, bitArraySizeRanked, JuliaLean.base.range.unchecked_oneto,
    List.finRange, h1a, heqInt]

private def nativeTupleStep (k : I64) (r : Option I64 × I64) :
    KeepHeaderM' (ForInStep (Option I64 × I64)) := do
  let prev := r.1
  let i := r.2
  if let some previous := prev then
    if !(JuliaLean.base.int.lt_BitSigned previous k) then
      throw (.julia (.argumentError "indices must be unique and sorted"))
  let header : BitVector ← get
  let value ← (fun h => do let v ← ExceptT.mk (do return .ok (← JuliaLean.base.bitarray.Models1Group16.getBit header k)); return (v, h))
  if !(JuliaLean.base.int.eq_int i k) then
    let header : BitVector ← get
    (fun h => do let v ← ExceptT.mk (do return .ok (← unsafeBitSetIndex header.chunks value i)); return (v, h))
  let header : BitVector ← get
  let i' ← (fun h => do let v ← ExceptT.mk (pure (JuliaLean.base.abstractarray.nextind
    (fun x => JuliaLean.base.abstractarray.liftJulia (JuliaLean.base.int.convert .i64 x)) header i)); return (v, h))
  return .yield (some k, i')

private theorem nativeTupleStep_run (k : I64) (prev : Option I64) (i : I64)
    (hdr : BitVector) (s : Heap) :
    (((nativeTupleStep k (prev, i)).run hdr).run).run s =
      match prev with
      | some previous =>
          if !(JuliaLean.base.int.lt_BitSigned previous k) then
            (.ok (.error (.julia (.argumentError "indices must be unique and sorted"))), s)
          else
            match (JuliaLean.base.bitarray.Models1Group16.getBit hdr k).run s with
            | (.error e, s1) => (.error e, s1)
            | (.ok value, s1) =>
                if !(JuliaLean.base.int.eq_int i k) then
                  match (unsafeBitSetIndex hdr.chunks value i).run s1 with
                  | (.error e, s2) => (.error e, s2)
                  | (.ok (), s2) => (.ok (.ok (.yield (some k, i + int 1), hdr)), s2)
                else
                  (.ok (.ok (.yield (some k, i + int 1), hdr)), s1)
      | none =>
          match (JuliaLean.base.bitarray.Models1Group16.getBit hdr k).run s with
          | (.error e, s1) => (.error e, s1)
          | (.ok value, s1) =>
              if !(JuliaLean.base.int.eq_int i k) then
                match (unsafeBitSetIndex hdr.chunks value i).run s1 with
                | (.error e, s2) => (.error e, s2)
                | (.ok (), s2) => (.ok (.ok (.yield (some k, i + int 1), hdr)), s2)
              else
                (.ok (.ok (.yield (some k, i + int 1), hdr)), s1) := by
  unfold nativeTupleStep
  dsimp only
  cases prev with
  | none =>
      simp only [keepHeader_bind, keepHeader_get, keepHeader_getThe, keepHeader_liftMut, keepHeader_pure]
      cases (JuliaLean.base.bitarray.Models1Group16.getBit hdr k).run s with
      | mk rg s1 =>
          cases rg with
          | error _ => rfl
          | ok val =>
              by_cases heq : JuliaLean.base.int.eq_int i k = true
              · simp only [heq, Bool.not_true, Bool.false_eq_true, ite_false,
                  keepHeader_bind, keepHeader_get, keepHeader_getThe, keepHeader_liftArray,
                  keepHeader_pure, nextind_i64]
              · simp only [heq, Bool.not_false, ite_true,
                  keepHeader_bind, keepHeader_get, keepHeader_getThe, keepHeader_liftMut,
                  keepHeader_liftArray, keepHeader_pure, nextind_i64]
                cases (unsafeBitSetIndex hdr.chunks val i).run s1 with
                | mk rs s2 => cases rs <;> rfl
  | some pval =>
      by_cases hlt : JuliaLean.base.int.lt_BitSigned pval k = true
      · simp only [hlt, Bool.not_true, Bool.false_eq_true, ite_false,
          keepHeader_bind, keepHeader_get, keepHeader_getThe, keepHeader_liftMut, keepHeader_pure]
        cases (JuliaLean.base.bitarray.Models1Group16.getBit hdr k).run s with
        | mk rg s1 =>
            cases rg with
            | error _ => rfl
            | ok val =>
                by_cases heq : JuliaLean.base.int.eq_int i k = true
                · simp only [heq, Bool.not_true, Bool.false_eq_true, ite_false,
                    keepHeader_bind, keepHeader_get, keepHeader_getThe, keepHeader_liftArray,
                    keepHeader_pure, nextind_i64]
                · simp only [heq, Bool.not_false, ite_true,
                    keepHeader_bind, keepHeader_get, keepHeader_getThe, keepHeader_liftMut,
                    keepHeader_liftArray, keepHeader_pure, nextind_i64]
                  cases (unsafeBitSetIndex hdr.chunks val i).run s1 with
                  | mk rs s2 => cases rs <;> rfl
      · simp only [hlt, Bool.not_false, ite_true, keepHeader_bind, keepHeader_throw]

private theorem nativeTupleStep_yield (k : I64) (b : Option I64 × I64)
    (hdr : BitVector) (s : Heap) (r : ForInStep (Option I64 × I64)) (hdr' : BitVector) (s' : Heap)
    (hr : (((nativeTupleStep k b).run hdr).run).run s = (.ok (.ok (r, hdr')), s')) :
    ∃ b', r = .yield b' := by
  rcases b with ⟨prev, i⟩
  rw [nativeTupleStep_run] at hr
  cases prev with
  | none =>
      cases hgb : (JuliaLean.base.bitarray.Models1Group16.getBit hdr k).run s with
      | mk rg s1 =>
          rw [hgb] at hr
          cases rg with
          | error _ => cases hr
          | ok val =>
              by_cases heq : JuliaLean.base.int.eq_int i k = true
              · simp only [heq, Bool.not_true, Bool.false_eq_true, ite_false] at hr
                cases hr; exact ⟨_, rfl⟩
              · simp only [heq, Bool.not_false, ite_true] at hr
                cases hsb : (unsafeBitSetIndex hdr.chunks val i).run s1 with
                | mk rs s2 =>
                    rw [hsb] at hr
                    cases rs with
                    | error _ => cases hr
                    | ok _ => cases hr; exact ⟨_, rfl⟩
  | some pval =>
      by_cases hlt : JuliaLean.base.int.lt_BitSigned pval k = true
      · simp only [hlt, Bool.not_true, Bool.false_eq_true, ite_false] at hr
        cases hgb : (JuliaLean.base.bitarray.Models1Group16.getBit hdr k).run s with
        | mk rg s1 =>
            rw [hgb] at hr
            cases rg with
            | error _ => cases hr
            | ok val =>
                by_cases heq : JuliaLean.base.int.eq_int i k = true
                · simp only [heq, Bool.not_true, Bool.false_eq_true, ite_false] at hr
                  cases hr; exact ⟨_, rfl⟩
                · simp only [heq, Bool.not_false, ite_true] at hr
                  cases hsb : (unsafeBitSetIndex hdr.chunks val i).run s1 with
                  | mk rs s2 =>
                      rw [hsb] at hr
                      cases rs with
                      | error _ => cases hr
                      | ok _ => cases hr; exact ⟨_, rfl⟩
      · simp only [hlt, Bool.not_false, ite_true] at hr; cases hr

/-- Full-tier proof of `Models1Group16.KeepNativeTupleContract`. -/
theorem keepNativeTuple_proof (s0 : Heap) (B : BitVector) (indices : List I64)
    (h : Readable s0 B) (hlen : indices.length < 2 ^ 63) :
    let result := (JuliaLean.base.bitarray.Models1Group16.keepNativeTuple B indices).run s0
    (∀ (p : Nat) (previous current : I64),
      0 < p → indices[p - 1]? = some previous → indices[p]? = some current →
      NativeTuplePrefixOK B indices p → current.val ≤ previous.val →
      result.1 = .error (.argument "indices must be unique and sorted") ∧
      MutationFrame s0 result.2 B.chunks) ∧
    (∀ (p : Nat) (current : I64),
      indices[p]? = some current → NativeTuplePrefixOK B indices p →
      (p = 0 ∨ ∃ previous, indices[p - 1]? = some previous ∧ previous.val < current.val) →
      (current.val < 1 ∨ B.len.val < current.val) →
      result.1 = .error .bounds ∧ MutationFrame s0 result.2 B.chunks) ∧
    (NativeTuplePrefixOK B indices indices.length →
      if indices.length = 2 ^ 63 - 1 then
        result.1 = .error .bounds ∧ result.2 = s0
      else
        match result.1 with
        | .ok updated =>
            updated.chunks = B.chunks ∧ updated.dims = B.dims ∧
            updated.len.val = (indices.length : Int) ∧ Packed result.2 updated ∧
            bits result.2 updated = indices.map (fun k => Models1Group16.bitAt s0 B (k.val - 1).toNat)
        | .error _ => False) := by
  dsimp only
  obtain ⟨mem, off, size, slots0, hv0⟩ := validVector_vecAt h.1
  obtain ⟨ws0, hcont0⟩ := contents_all_some_words h.2.2.2.2.2.2.2.2.1
  have hmem0 := h.2.2.2.2.2.2.2.2.2
  have hBLenBound := ival_bounds B.len
  have hBLenMax : B.len.val.toNat ≤ 9223372036854775807 := by omega
  have hroom0 : (B.len.val.toNat + 63) / 64 ≤ ws0.length := by
    have hr := h.2.2.2.2.2.2.2.1; rw [hcont0, List.length_map] at hr; exact hr
  have hunfold : (JuliaLean.base.bitarray.Models1Group16.keepNativeTuple B indices).run s0 =
      match (((forIn indices (none, int 1) nativeTupleStep).run B).run).run s0 with
      | (.error e, s1) => (.error e, s1)
      | (.ok (.error ae), s1) =>
          (.error (match ae with
            | .julia (.argumentError msg) => .argument msg
            | .julia .boundsError => .bounds
            | .julia (.inexactError _) => .inexact
            | .julia (.overflowError _) => .overflow
            | .julia .divideError => .divide
            | .julia (.domainError msg) => .argument msg
            | .julia (.methodError name) => .method name
            | .julia .eofError => .method "EOFError"
            | .dimensionMismatch msg => .dimensionMismatch msg
            | .canonicalIndex f _ => .method f
            | .errorException msg => .argument msg
            | .assertionError msg => .assertion msg
            | .showError e => .showError e), s1)
      | (.ok (.ok ((_, iFinal), hdr)), s1) =>
          ((do
            let r ← resizeLiftRange (colon_T_T_Real iFinal hdr.len)
            deleteTailRangeBody hdr r) : BitMutationM BitVector).run s1 := by
    unfold JuliaLean.base.bitarray.Models1Group16.keepNativeTuple bitVectorKeepAt
    unfoldKeepPriv keepNativeTupleBody
    unfoldKeepPriv keepRun
    unfoldKeepPriv keepError
    unfoldKeepPriv keepHeaderLift
    unfoldKeepPriv keepLiftArray
    unfoldKeepPriv keepLiftMutation
    unfoldKeepPriv keepFirstindex
    unfoldKeepPriv keepLastindex
    unfoldKeepPriv keepNextindex
    unfoldKeepPriv keepAxis
    unfoldKeepPriv keepRangeResult
    unfoldKeepPriv deleteNativeTailRange
    unfold JuliaLean.base.abstractarray.keepAtIndices
    rw [shape_run_bind, shape_run_bind]
    simp only [keepHeader_bind, keepHeader_get, keepHeader_getThe, keepHeader_pure,
      keepHeader_liftArray, keepFirst_eq]
    rw [forIn_keepHeader_congr indices _ nativeTupleStep (fun a b hdr s => by
      rcases b with ⟨prev, i⟩
      rw [nativeTupleStep_run]
      cases prev with
      | none =>
          simp only [keepHeader_bind, keepHeader_pure, keepHeader_get, keepHeader_getThe,
            keepHeader_liftMut]
          cases (JuliaLean.base.bitarray.Models1Group16.getBit hdr a).run s with
          | mk rg s1 =>
              cases rg with
              | error _ => rfl
              | ok val =>
                  by_cases heq : JuliaLean.base.int.eq_int i a = true
                  · simp only [heq, Bool.not_true, Bool.false_eq_true, ite_false,
                      keepHeader_bind, keepHeader_pure, keepHeader_get, keepHeader_getThe,
                      keepHeader_liftArray, nextind_i64]
                  · simp only [heq, Bool.not_false, ite_true,
                      keepHeader_bind, keepHeader_pure, keepHeader_get, keepHeader_getThe,
                      keepHeader_liftMut, keepHeader_liftArray, nextind_i64]
                    cases (unsafeBitSetIndex hdr.chunks val i).run s1 with
                    | mk rs s2 => cases rs <;> rfl
      | some pval =>
          by_cases hlt : JuliaLean.base.int.lt_BitSigned pval a = true
          · simp only [hlt, Bool.not_true, Bool.false_eq_true, ite_false,
              keepHeader_bind, keepHeader_pure, keepHeader_get, keepHeader_getThe,
              keepHeader_liftMut]
            cases (JuliaLean.base.bitarray.Models1Group16.getBit hdr a).run s with
            | mk rg s1 =>
                cases rg with
                | error _ => rfl
                | ok val =>
                    by_cases heq : JuliaLean.base.int.eq_int i a = true
                    · simp only [heq, Bool.not_true, Bool.false_eq_true, ite_false,
                        keepHeader_bind, keepHeader_pure, keepHeader_get, keepHeader_getThe,
                        keepHeader_liftArray, nextind_i64]
                    · simp only [heq, Bool.not_false, ite_true,
                        keepHeader_bind, keepHeader_pure, keepHeader_get, keepHeader_getThe,
                        keepHeader_liftMut, keepHeader_liftArray, nextind_i64]
                      cases (unsafeBitSetIndex hdr.chunks val i).run s1 with
                      | mk rs s2 => cases rs <;> rfl
          · simp only [hlt, Bool.not_false, ite_true, keepHeader_bind, keepHeader_pure, keepHeader_throw])]
    cases hloop : (((forIn indices (none, int 1) nativeTupleStep).run B).run).run s0 with
    | mk r1 s1 =>
        cases r1 with
        | error e => rfl
        | ok r2 =>
            cases r2 with
            | error ae => rfl
            | ok pair =>
                rcases pair with ⟨⟨prev, iFinal⟩, hdr⟩
                dsimp only
                simp only [keepHeader_bind, keepHeader_get, keepHeader_getThe, keepHeader_set,
                  keepHeader_setOf, keepHeader_pure, keepHeader_liftArray, keepHeader_liftMut,
                  keepLast_eq]
                rw [shape_run_bind]
                cases hcol : (resizeLiftRange (colon_T_T_Real iFinal hdr.len)).run s1 with
                | mk rc s2 =>
                    cases rc with
                    | error e => rfl
                    | ok rng =>
                        dsimp only
                        cases hdel : (deleteTailRangeBody hdr rng).run s2 with
                        | mk rd s3 =>
                            have hdel' : ((do
                                let iF ← resizeLiftRange (first_OrdinalRange rng)
                                let iL ← resizeLiftRange (last_OrdinalRange rng)
                                if iF < int 1 then throw .bounds
                                if iL > hdr.len then throw .bounds
                                let count ← nativeUnitRangeLength rng
                                bitVectorDeleteRange (fun _ => count) hdr ⟨iF, iL⟩) : BitMutationM BitVector).run s2 = (rd, s3) := hdel
                            rw [hdel']; cases rd <;> rfl
  let GoodState (p : Nat) (s : Heap) : Prop :=
    ∃ (slots : List (Option U64)) (ws : List U64),
      VecAt s B.chunks mem off size slots ∧
      s.contents B.chunks = ws.map some ∧
      ws.length = ws0.length ∧
      (∀ sl ∈ s.memories, sl.length < 2 ^ 60) ∧
      MutationFrame s0 s B.chunks ∧
      (∀ r (hr : r < p), ∀ k, indices[r]? = some k →
        Models1Group16.bitAt s B r = Models1Group16.bitAt s0 B (k.val - 1).toNat) ∧
      (∀ r, p ≤ r → r < B.len.val.toNat → Models1Group16.bitAt s B r = Models1Group16.bitAt s0 B r) ∧
      ((∀ r (hr : r < p), ∀ k, indices[r]? = some k → k.val = (r : Int) + 1) → s = s0)
  have hprefixRun : ∀ p, p ≤ indices.length → NativeTuplePrefixOK B indices p →
      ∃ s, GoodState p s ∧
        (((forIn (indices.take p) (none, int 1) nativeTupleStep).run B).run).run s0 =
          (.ok (.ok ((if p = 0 then none else indices[p - 1]?, int ((p + 1 : Nat) : Int)), B)), s) := by
    intro p
    induction p with
    | zero =>
        intro _ _
        refine ⟨s0, ⟨slots0, ws0, hv0, hcont0, rfl, hmem0, mutationFrame_refl s0 B.chunks,
          fun _ hr => by omega, fun _ _ _ => rfl, fun _ => rfl⟩, ?_⟩
        simp only [List.take_zero, List.forIn_nil, ite_true]; rfl
    | succ q ih =>
        intro hqLe hokSucc
        have hqLt : q < indices.length := by omega
        have htakeEq : indices.take (q + 1) = indices.take q ++ [indices[q]'hqLt] := List.take_succ_eq_append_getElem hqLt
        have hokQ : NativeTuplePrefixOK B indices q := by
          refine ⟨fun x hx => hokSucc.1 x (by rw [htakeEq]; exact List.mem_append_left _ hx), ?_⟩
          have hp := hokSucc.2; rw [htakeEq, List.pairwise_append] at hp; exact hp.1
        obtain ⟨sq, ⟨slotsQ, wsQ, hvQ, hcontQ, hlenQ, hmemQ, hframeQ, hkeptQ, hrestQ, hsameQ⟩, hrunQ⟩ :=
          ih (by omega) hokQ
        let k := indices[q]'hqLt
        have hkMem : k ∈ indices.take (q + 1) := by rw [htakeEq]; exact List.mem_append_right _ List.mem_cons_self
        have hkBounds : 1 ≤ k.val ∧ k.val ≤ B.len.val := hokSucc.1 k hkMem
        have hqBound : (q : Int) + 1 ≤ k.val := by
          have hlo := strictly_inc_lower_bound (indices.take (q + 1)) (fun x hx => (hokSucc.1 x hx).1) hokSucc.2 q
            (by rw [List.length_take, Nat.min_eq_left hqLe]; omega)
          simpa only [List.getElem_take] using hlo
        have hprevOk : match (if q = 0 then none else indices[q - 1]?) with
            | none => True
            | some prev => prev.val < k.val := by
          by_cases hq0 : q = 0
          · simp [hq0]
          · simp only [hq0, ite_false]
            have hqm : q - 1 < indices.length := by omega
            rw [List.getElem?_eq_getElem hqm]
            have hp := hokSucc.2
            rw [htakeEq, List.pairwise_append] at hp
            have hpm : indices[q - 1]'hqm ∈ indices.take q := by
              have : q - 1 < (indices.take q).length := by rw [List.length_take, Nat.min_eq_left (by omega)]; omega
              have h1 := List.getElem_mem this
              simpa only [List.getElem_take] using h1
            exact hp.2.2 _ hpm k List.mem_cons_self
        -- Step `k` on state `sq`
        let kIdx := (k.val - 1).toNat
        have hkIdxLt : kIdx < B.len.val.toNat := toNat_sub_one_lt hkBounds.1 hkBounds.2
        have hkDivLt : kIdx / 64 < wsQ.length := div64_lt_room hkIdxLt (hlenQ ▸ hroom0)
        have hkMax : kIdx + 1 ≤ 9223372036854775807 := nat_lt_max_le hkIdxLt hBLenMax
        have hkNat : k = int ((kIdx + 1 : Nat) : Int) := by
          apply Subtype.ext; rw [packedInt_val (kIdx + 1) hkMax]; dsimp only [kIdx]; omega
        have hgetBit : (JuliaLean.base.bitarray.Models1Group16.getBit B k).run sq =
            (.ok (Models1Group16.bitAt sq B kIdx), sq) := by
          unfold JuliaLean.base.bitarray.Models1Group16.getBit bitArrayGetIndex
            JuliaLean.base.bitarray.Models1Group16.checkBounds
          rw [checkindexOneTo_iff B.len k h.2.1, decide_eq_true hkBounds]
          simp only [Bool.not_true, Bool.false_eq_true, ite_false, shape_run_bind, shape_run_pure]
          rw [hkNat]
          have hread := vecAt_read_word hvQ hcontQ (kIdx / 64) hkDivLt
          have hrun := scalar_internal_read_run sq B.chunks (int ((kIdx + 1 : Nat) : Int))
            (int ((kIdx / 64 + 1 : Nat) : Int)) (int ((kIdx % 64 : Nat) : Int))
            (wsQ.getD (kIdx / 64) (u64 0)) (scalar_chunks_nat kIdx hkMax) hread
          rw [hrun, scalar_mask_test _ (kIdx % 64) (Nat.mod_lt _ (by decide))]
          have hsome : (sq.contents B.chunks)[kIdx / 64]? = some (some (wsQ.getD (kIdx / 64) (u64 0))) := by
            rw [hcontQ, List.getElem?_map, List.getElem?_eq_getElem hkDivLt, List.getElem_eq_getD]; rfl
          have hbit := bitAt_of_some (N := 1) sq B kIdx _ hsome
          exact congrArg (fun b => (Except.ok b, sq)) hbit.symm
        have hvalOld : Models1Group16.bitAt sq B kIdx = Models1Group16.bitAt s0 B kIdx := hrestQ kIdx (by dsimp only [kIdx]; omega) hkIdxLt
        have hiNext : int ((q + 1 : Nat) : Int) + int 1 = int (((q + 1) + 1 : Nat) : Int) := by
          rw [packedInt_add]; rfl
        have hstepCheck : ∀ val : Bool,
            (((nativeTupleStep k (if q = 0 then none else indices[q - 1]?, int ((q + 1 : Nat) : Int))).run B).run).run sq =
              if JuliaLean.base.int.eq_int (int ((q + 1 : Nat) : Int)) k then
                (.ok (.ok (.yield (some k, int (((q + 1) + 1 : Nat) : Int)), B)), sq)
              else
                match (unsafeBitSetIndex B.chunks (Models1Group16.bitAt s0 B kIdx) (int ((q + 1 : Nat) : Int))).run sq with
                | (.ok (), sq') => (.ok (.ok (.yield (some k, int (((q + 1) + 1 : Nat) : Int)), B)), sq')
                | (.error e, sq') => (.error e, sq') := by
          intro _
          rw [nativeTupleStep_run]
          cases hpr : (if q = 0 then none else indices[q - 1]?) with
          | none =>
              rw [hgetBit, hvalOld]
              by_cases heq : JuliaLean.base.int.eq_int (int ((q + 1 : Nat) : Int)) k = true
              · simp only [heq, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, hiNext]
              · simp only [heq, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, hiNext]
                cases (unsafeBitSetIndex B.chunks (Models1Group16.bitAt s0 B kIdx) (int ((q + 1 : Nat) : Int))).run sq with
                | mk rs ss => cases rs <;> rfl
          | some pval =>
              rw [hpr] at hprevOk
              have hlt : JuliaLean.base.int.lt_BitSigned pval k = true := by
                rw [lt_BitSigned_i64]; exact decide_eq_true hprevOk
              simp only [hlt, Bool.not_true, Bool.false_eq_true, ite_false, hgetBit, hvalOld]
              by_cases heq : JuliaLean.base.int.eq_int (int ((q + 1 : Nat) : Int)) k = true
              · simp only [heq, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, hiNext]
              · simp only [heq, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, hiNext]
                cases (unsafeBitSetIndex B.chunks (Models1Group16.bitAt s0 B kIdx) (int ((q + 1 : Nat) : Int))).run sq with
                | mk rs ss => cases rs <;> rfl
        have hqLtB : q < B.len.val.toNat := Nat.lt_of_le_of_lt (by dsimp only [kIdx]; omega) hkIdxLt
        have hqMax : q + 1 ≤ 9223372036854775807 := nat_lt_max_le hqLtB hBLenMax
        have heqIff : JuliaLean.base.int.eq_int (int ((q + 1 : Nat) : Int)) k = decide (k.val = (q : Int) + 1) := by
          rw [eq_int_i64, packedInt_val (q + 1) hqMax]
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
        have hstepDone : ∃ s', GoodState (q + 1) s' ∧
            (((nativeTupleStep k (if q = 0 then none else indices[q - 1]?, int ((q + 1 : Nat) : Int))).run B).run).run sq =
              (.ok (.ok (.yield (some k, int (((q + 1) + 1 : Nat) : Int)), B)), s') := by
          have hs0 := hstepCheck true
          rw [heqIff] at hs0
          by_cases hke : k.val = (q : Int) + 1
          · simp only [decide_eq_true hke, ite_true] at hs0
            refine ⟨sq, ⟨slotsQ, wsQ, hvQ, hcontQ, hlenQ, hmemQ, hframeQ, ?_, ?_, ?_⟩, hs0⟩
            · intro r hr kv hkv
              by_cases hrq : r < q
              · exact hkeptQ r hrq kv hkv
              · have hrEq : r = q := Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hrq) hr
                subst r
                rw [List.getElem?_eq_getElem hqLt] at hkv
                have hkEq : kv = k := Option.some.inj hkv.symm
                rw [hkEq, hrestQ q (Nat.le_refl q) hqLtB]
                exact congrArg (Models1Group16.bitAt s0 B) (by rw [hke]; omega)
            · intro r hr hrb; exact hrestQ r (Nat.le_trans (Nat.le_succ _) hr) hrb
            · intro hall; exact hsameQ (fun r hr kv hkv => hall r (Nat.lt_succ_of_lt hr) kv hkv)
          · simp only [decide_eq_false hke, Bool.false_eq_true, ite_false] at hs0
            obtain ⟨s', slots', hsetRun, hv', hcont', hmem', hframeStep, _, _, hbits'⟩ :=
              vecAt_unsafeBitSetIndex sq B mem off size slotsQ wsQ q (Models1Group16.bitAt s0 B kIdx)
                hvQ hcontQ hmemQ (div64_lt_room hqLtB (hlenQ ▸ hroom0)) hqMax
            rw [hsetRun] at hs0
            refine ⟨s', ⟨slots', _, hv', hcont', by rw [List.length_set, hlenQ], hmem',
              mutationFrame_trans hframeQ hframeStep, ?_, ?_, ?_⟩, hs0⟩
            · intro r hr kv hkv
              rw [hbits' r (div64_lt_room (Nat.lt_of_lt_of_le hr hqLtB) (hlenQ ▸ hroom0))]
              by_cases hrq : r = q
              · subst r; rw [if_pos rfl]
                rw [List.getElem?_eq_getElem hqLt] at hkv
                have hkEq : kv = k := Option.some.inj hkv.symm
                rw [hkEq]
              · rw [if_neg hrq]; exact hkeptQ r (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hr) hrq) kv hkv
            · intro r hr hrb
              rw [hbits' r (div64_lt_room hrb (hlenQ ▸ hroom0)), if_neg (Nat.ne_of_gt hr)]
              exact hrestQ r (Nat.le_trans (Nat.le_succ _) hr) hrb
            · intro hall
              exfalso
              exact hke (hall q (Nat.lt_succ_self q) k (List.getElem?_eq_getElem hqLt))
        obtain ⟨s', hgood', hstepRun⟩ := hstepDone
        refine ⟨s', hgood', ?_⟩
        rw [htakeEq, forIn_keepHeader_append_yielding _ _ _ _ nativeTupleStep_yield B B s0 sq _ hrunQ]
        rw [List.forIn_cons, keepHeader_bind, hstepRun]
        dsimp only
        rw [List.forIn_nil, keepHeader_pure]
        simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, List.getElem?_eq_getElem hqLt]; rfl
  -- Now prove all 3 conjuncts of `KeepNativeTupleContract`!
  refine ⟨?_, ?_, ?_⟩
  · -- Conjunct 1: sorted/unique error at index `p`
    intro p previous current hp hprev hcur hokP hle
    have hpLt : p < indices.length := (List.getElem?_eq_some_iff.mp hcur).choose
    have hsplit : indices = indices.take p ++ current :: indices.drop (p + 1) := by
      have h1 := List.take_append_drop p indices
      have h2 := List.drop_eq_getElem_cons hpLt
      have h3 : indices[p]'hpLt = current := Option.some.inj ((List.getElem?_eq_getElem hpLt).symm.trans hcur)
      rw [h2, h3] at h1; exact h1.symm
    obtain ⟨sp, ⟨_, _, _, _, _, _, hframeP, _, _, _⟩, hrunP⟩ := hprefixRun p (Nat.le_of_lt hpLt) hokP
    have hloopErr : (((forIn indices (none, int 1) nativeTupleStep).run B).run).run s0 =
        (.ok (.error (.julia (.argumentError "indices must be unique and sorted"))), sp) := by
      conv => lhs; rw [hsplit]
      rw [forIn_keepHeader_append_yielding _ _ _ _ nativeTupleStep_yield B B s0 sp _ hrunP]
      rw [List.forIn_cons, keepHeader_bind]
      simp only [show p ≠ 0 by omega, ite_false, hprev]
      have hltF : JuliaLean.base.int.lt_BitSigned previous current = false := by
        rw [lt_BitSigned_i64]; exact decide_eq_false (by omega)
      rw [nativeTupleStep_run]; dsimp only; rw [hltF]; rfl
    rw [hunfold, hloopErr]; exact ⟨rfl, hframeP⟩
  · -- Conjunct 2: bounds error at index `p`
    intro p current hcur hokP hord hob
    have hpLt : p < indices.length := (List.getElem?_eq_some_iff.mp hcur).choose
    have hsplit : indices = indices.take p ++ current :: indices.drop (p + 1) := by
      have h1 := List.take_append_drop p indices
      have h2 := List.drop_eq_getElem_cons hpLt
      have h3 : indices[p]'hpLt = current := Option.some.inj ((List.getElem?_eq_getElem hpLt).symm.trans hcur)
      rw [h2, h3] at h1; exact h1.symm
    obtain ⟨sp, ⟨_, _, _, _, _, _, hframeP, _, _, _⟩, hrunP⟩ := hprefixRun p (Nat.le_of_lt hpLt) hokP
    have hgetErr : (JuliaLean.base.bitarray.Models1Group16.getBit B current).run sp = (.error .bounds, sp) := by
      unfold JuliaLean.base.bitarray.Models1Group16.getBit bitArrayGetIndex
        JuliaLean.base.bitarray.Models1Group16.checkBounds
      rw [checkindexOneTo_iff B.len current h.2.1, decide_eq_false (by omega)]
      simp only [Bool.not_false, ite_true, shape_run_bind, shape_run_throw]
    have hloopErr : (((forIn indices (none, int 1) nativeTupleStep).run B).run).run s0 = (.error .bounds, sp) := by
      conv => lhs; rw [hsplit]
      rw [forIn_keepHeader_append_yielding _ _ _ _ nativeTupleStep_yield B B s0 sp _ hrunP]
      rw [List.forIn_cons, keepHeader_bind]
      rcases hord with hp0 | ⟨prev, hprev, hlt⟩
      · subst hp0
        simp only [ite_true]
        rw [nativeTupleStep_run]; dsimp only; rw [hgetErr]
      · have hpNe : p ≠ 0 := by
          intro h0; subst h0
          rw [hcur] at hprev; cases hprev; omega
        have hltT : JuliaLean.base.int.lt_BitSigned prev current = true := by
          rw [lt_BitSigned_i64]; exact decide_eq_true hlt
        simp only [hpNe, ite_false, hprev]
        rw [nativeTupleStep_run]; dsimp only
        simp only [hltT, Bool.not_true, Bool.false_eq_true, ite_false, hgetErr]
    rw [hunfold, hloopErr]; exact ⟨rfl, hframeP⟩
  · -- Conjunct 3: all indices valid
    intro hokAll
    obtain ⟨sEnd, ⟨slotsEnd, wsEnd, hvEnd, hcontEnd, hlenEnd, hmemEnd, _, hkeptEnd, _, hsameEnd⟩, hrunAll⟩ :=
      hprefixRun indices.length (Nat.le_refl _) hokAll
    rw [List.take_length] at hrunAll
    have hreadEnd : Readable sEnd B := by
      refine ⟨hvEnd.valid, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        by rw [hcontEnd, List.length_map, hlenEnd]; exact hroom0,
        by intro cell hc; rw [hcontEnd, List.mem_map] at hc; obtain ⟨_, _, rfl⟩ := hc; rfl,
        hmemEnd⟩
    have hlenLeB : indices.length ≤ B.len.val.toNat := by
      cases hne : indices.length with
      | zero => omega
      | succ m =>
          have hlo := strictly_inc_lower_bound indices
            (fun x hx => (hokAll.1 x (by rwa [List.take_length])).1)
            (by simpa only [List.take_length] using hokAll.2) m (by omega)
          have hhi := (hokAll.1 (indices[m]'(by omega)) (by rw [List.take_length]; exact List.getElem_mem _)).2
          omega
    obtain ⟨iEnd, hiEnd⟩ : ∃ x : I64, x = int ((indices.length + 1 : Nat) : Int) := ⟨_, rfl⟩
    rw [← hiEnd] at hrunAll
    by_cases hmax : indices.length = 2 ^ 63 - 1
    · rw [if_pos hmax]
      have hallEq : ∀ r (hr : r < indices.length), ∀ k, indices[r]? = some k → k.val = (r : Int) + 1 := by
        intro r hr k hk
        have hke : indices[r]'hr = k := Option.some.inj ((List.getElem?_eq_getElem hr).symm.trans hk)
        rw [← hke]
        exact strictly_inc_full_eq indices
          (fun x hx => by
            have hb := hokAll.1 x (by rwa [List.take_length])
            exact ⟨hb.1, by omega⟩)
          (by simpa only [List.take_length] using hokAll.2) hmax r hr
      have hsEq : sEnd = s0 := hsameEnd hallEq
      have hwrapNeg : iEnd.val < 1 := by
        rw [hiEnd, hmax]; decide
      have htail := deleteNativeTailRange_colon_run sEnd B iEnd hreadEnd (by have := h.2.1; omega)
      rw [if_pos hwrapNeg] at htail
      rw [hunfold, hrunAll]; dsimp only; rw [htail, hsEq]
      exact ⟨rfl, rfl⟩
    · rw [if_neg hmax]
      have hvalPos : iEnd.val = (indices.length : Int) + 1 := by
        rw [hiEnd]; exact packedInt_val (indices.length + 1) (by omega)
      have htail := deleteNativeTailRange_colon_run sEnd B iEnd hreadEnd (by rw [hvalPos]; have := h.2.1; omega)
      rw [if_neg (by omega)] at htail
      obtain ⟨after, htailRun, hkeptVal, hpack, hbitsAfter⟩ := htail
      have hkeptEq : (iEnd.val - 1).toNat = indices.length := by
        rw [hvalPos]; omega
      rw [hkeptEq] at htailRun hkeptVal hpack hbitsAfter
      rw [hunfold, hrunAll]; dsimp only; rw [htailRun]; dsimp only
      refine ⟨rfl, rfl, hkeptVal, hpack, ?_⟩
      apply List.ext_getElem
      · simp only [Models1Group16.bits, List.length_map, List.length_range, hkeptVal, Int.toNat_natCast]
      · intro r hr1 hr2
        have hrl : r < indices.length := by simpa only [List.length_map] using hr2
        simp only [Models1Group16.bits, List.getElem_map, List.getElem_range]
        rw [hbitsAfter r hrl]
        exact hkeptEnd r hrl (indices[r]'hrl) (List.getElem?_eq_getElem hrl)

private def maskStepDef (B mask : BitVector) (idx j : I64) : KeepM' (ForInStep I64) := do
  let mBit ← ExceptT.mk (do return .ok (← unsafeBitGetIndex mask.chunks idx))
  if mBit then
    if idx != j then
      let v ← ExceptT.mk (do return .ok (← unsafeBitGetIndex B.chunks idx))
      ExceptT.mk (do return .ok (← unsafeBitSetIndex B.chunks v j))
    let j' ← ExceptT.mk (pure (JuliaLean.base.abstractarray.nextind
      (fun x => JuliaLean.base.abstractarray.liftJulia (JuliaLean.base.int.convert .i64 x)) B j))
    return .yield j'
  else return .yield j

private theorem maskStepDef_run (B mask : BitVector) (idx j : I64) (s : Heap) :
    ((maskStepDef B mask idx j).run).run s =
      match (unsafeBitGetIndex mask.chunks idx).run s with
      | (.error e, s1) => (.error e, s1)
      | (.ok false, s1) => (.ok (.ok (.yield j)), s1)
      | (.ok true, s1) =>
          if idx != j then
            match (unsafeBitGetIndex B.chunks idx).run s1 with
            | (.error e, s2) => (.error e, s2)
            | (.ok v, s2) =>
                match (unsafeBitSetIndex B.chunks v j).run s2 with
                | (.error e, s3) => (.error e, s3)
                | (.ok (), s3) => (.ok (.ok (.yield (j + int 1))), s3)
          else
            (.ok (.ok (.yield (j + int 1))), s1) := by
  unfold maskStepDef
  rw [keepM_bind, keepM_liftMut]
  cases (unsafeBitGetIndex mask.chunks idx).run s with
  | mk rm s1 =>
      cases rm with
      | error e => rfl
      | ok mb =>
          cases mb with
          | false => rfl
          | true =>
              by_cases hne : (idx != j) = true
              · simp only [hne, ite_true, keepM_bind, keepM_liftMut, keepM_liftArray,
                  keepM_pure, nextind_i64]
                cases (unsafeBitGetIndex B.chunks idx).run s1 with
                | mk rg s2 =>
                    cases rg with
                    | error e => rfl
                    | ok v =>
                        dsimp only
                        cases (unsafeBitSetIndex B.chunks v j).run s2 with
                        | mk rs s3 => cases rs <;> rfl
              · simp only [hne, ite_true, Bool.false_eq_true, ite_false, keepM_bind, keepM_liftArray,
                  keepM_pure, nextind_i64]

private theorem maskStepDef_yield (B mask : BitVector) (idx j : I64) (s : Heap)
    (r : ForInStep I64) (s' : Heap)
    (hr : ((maskStepDef B mask idx j).run).run s = (.ok (.ok r), s')) :
    ∃ j', r = .yield j' := by
  rw [maskStepDef_run] at hr
  cases hm : (unsafeBitGetIndex mask.chunks idx).run s with
  | mk rm s1 =>
      rw [hm] at hr
      cases rm with
      | error _ => cases hr
      | ok mb =>
          cases mb with
          | false => cases hr; exact ⟨_, rfl⟩
          | true =>
              by_cases hne : (idx != j) = true
              · simp only [hne, ite_true] at hr
                cases hgb : (unsafeBitGetIndex B.chunks idx).run s1 with
                | mk rg s2 =>
                    rw [hgb] at hr
                    cases rg with
                    | error _ => cases hr
                    | ok v =>
                        dsimp only at hr
                        cases hsb : (unsafeBitSetIndex B.chunks v j).run s2 with
                        | mk rs s3 =>
                            rw [hsb] at hr
                            cases rs with
                            | error _ => cases hr
                            | ok _ => cases hr; exact ⟨_, rfl⟩
              · simp only [hne, Bool.false_eq_true, ite_false] at hr; cases hr; exact ⟨_, rfl⟩

/-- Full-tier proof of `Models1Group16.KeepBitMaskContract`. -/
theorem keepBitMask_proof (s0 : Heap) (B mask : BitVector)
    (hB : Readable s0 B) (hM : Readable s0 mask) :
    let result := (JuliaLean.base.bitarray.Models1Group16.keepBitMask B mask).run s0
    if mask.len ≠ B.len then
      result.1 = .error .bounds ∧ result.2 = s0
    else if B.len.val = (2 : Int)^63 - 1 ∧ (bits s0 mask).all id = true then
      result.1 = .error .bounds ∧ result.2 = s0
    else
      match result.1 with
      | .ok updated =>
          updated.chunks = B.chunks ∧ updated.dims = B.dims ∧
          updated.len.val.toNat ≤ B.len.val.toNat ∧ Packed result.2 updated ∧
          (bits result.2 updated).Sublist (bits s0 B) ∧
          (SnapshotSafe s0 B mask → bits result.2 updated = MaskSelected s0 B mask)
      | .error _ => False := by
  dsimp only
  by_cases hlenNe : mask.len ≠ B.len
  · rw [if_pos hlenNe]
    have hvalNe : (mask.len.val != B.len.val) = true := by
      apply bne_iff_ne.mpr
      intro he; exact hlenNe (Subtype.ext he)
    unfold JuliaLean.base.bitarray.Models1Group16.keepBitMask bitVectorKeepAtMask
    unfoldKeepPriv keepBitMaskBody
    unfoldKeepPriv keepRun
    unfoldKeepPriv keepError
    unfold JuliaLean.base.abstractarray.keepAtMask
    rw [shape_run_bind]
    simp only [keepM_bind, keepM_pure, hvalNe, ite_true, keepM_throw, shape_run_throw, and_self]
  · rw [if_neg hlenNe]
    have hlenEq : mask.len = B.len := Classical.not_not.mp hlenNe
    have hvalEq : (mask.len.val != B.len.val) = false := by rw [hlenEq]; exact bne_self_eq_false _
    obtain ⟨memB, offB, sizeB, slotsB0, hvB0⟩ := validVector_vecAt hB.1
    obtain ⟨memM, offM, sizeM, slotsM0, hvM0⟩ := validVector_vecAt hM.1
    obtain ⟨wsB0, hcontB0⟩ := contents_all_some_words hB.2.2.2.2.2.2.2.2.1
    obtain ⟨wsM0, hcontM0⟩ := contents_all_some_words hM.2.2.2.2.2.2.2.2.1
    have hmem0 := hB.2.2.2.2.2.2.2.2.2
    have hBLenBound := ival_bounds B.len
    let n := B.len.val.toNat
    have hnMax : n ≤ 9223372036854775807 := by dsimp only [n]; omega
    have hroomB : (n + 63) / 64 ≤ wsB0.length := by
      have hr := hB.2.2.2.2.2.2.2.1; rw [hcontB0, List.length_map] at hr; exact hr
    have hroomM : (n + 63) / 64 ≤ wsM0.length := by
      have hr := hM.2.2.2.2.2.2.2.1; rw [hcontM0, List.length_map, hlenEq] at hr; exact hr
    have hrangeN : intRange (int 1) B.len = (List.range n).map (fun k => int ((k + 1 : Nat) : Int)) := by
      have hBeq : B.len = int (n : Int) := by
        apply Subtype.ext; rw [packedInt_val n (by dsimp only [n]; omega)]; dsimp only [n]; have := hB.2.1; omega
      rw [hBeq]
      exact packedObserve_intRange n (by dsimp only [n]; omega)
    have hunfold : (JuliaLean.base.bitarray.Models1Group16.keepBitMask B mask).run s0 =
        match ((forIn (intRange (int 1) B.len) (int 1) (maskStepDef B mask)).run).run s0 with
        | (.error e, s1) => (.error e, s1)
        | (.ok (.error ae), s1) =>
            (.error (match ae with
              | .julia (.argumentError msg) => .argument msg | .julia .boundsError => .bounds
              | .julia (.inexactError _) => .inexact | .julia (.overflowError _) => .overflow
              | .julia .divideError => .divide | .julia (.domainError msg) => .argument msg
              | .julia (.methodError name) => .method name | .julia .eofError => .method "EOFError"
              | .dimensionMismatch msg => .dimensionMismatch msg | .canonicalIndex f _ => .method f
              | .errorException msg => .argument msg | .assertionError msg => .assertion msg
              | .showError e => .showError e), s1)
        | (.ok (.ok jFinal), s1) =>
            ((do
              let r ← resizeLiftRange (colon_T_T_Real jFinal B.len)
              deleteTailRangeBody B r) : BitMutationM BitVector).run s1 := by
      unfold JuliaLean.base.bitarray.Models1Group16.keepBitMask bitVectorKeepAtMask
      unfoldKeepPriv keepBitMaskBody
      unfoldKeepPriv keepRun
      unfoldKeepPriv keepError
      unfoldKeepPriv keepLiftArray
      unfoldKeepPriv keepLiftMutation
      unfoldKeepPriv keepFirstindex
      unfoldKeepPriv keepLastindex
      unfoldKeepPriv keepNextindex
      unfoldKeepPriv keepEachindex
      unfoldKeepPriv keepAxis
      unfoldKeepPriv keepRangeResult
      unfoldKeepPriv deleteNativeTailRange
      unfold JuliaLean.base.abstractarray.keepAtMask
      rw [shape_run_bind]
      simp only [keepM_bind, keepM_pure, keepM_liftArray, hvalEq, Bool.false_eq_true, ite_false,
        keepFirst_eq, keepEach_eq B mask hlenEq]
      rw [forIn_keepM_congr (intRange (int 1) B.len) _ (maskStepDef B mask) (fun a b s => by
        rw [maskStepDef_run, keepM_bind, keepM_liftMut]
        cases (unsafeBitGetIndex mask.chunks a).run s with
        | mk rm s1 =>
            cases rm with
            | error _ => rfl
            | ok mb =>
                cases mb with
                | false => rfl
                | true =>
                    by_cases heq : a = b
                    · subst heq
                      simp only [bne_self_eq_false, Bool.false_eq_true, ite_true, ite_false, keepM_bind,
                        keepM_liftArray, keepM_pure, nextind_i64]
                    · simp only [bne_iff_ne, ne_eq, eq_true heq, ite_true, keepM_bind, keepM_liftMut,
                        keepM_liftArray, keepM_pure, nextind_i64]
                      cases (unsafeBitGetIndex B.chunks a).run s1 with
                      | mk rg s2 =>
                          cases rg with
                          | error _ => rfl
                          | ok v =>
                              dsimp only
                              cases (unsafeBitSetIndex B.chunks v b).run s2 with
                              | mk rs s3 => cases rs <;> rfl)]
      cases hloop : ((forIn (intRange (int 1) B.len) (int 1) (maskStepDef B mask)).run).run s0 with
      | mk r1 s1 =>
          cases r1 with
          | error e => rfl
          | ok r2 =>
              cases r2 with
              | error ae => rfl
              | ok jFinal =>
                  dsimp only
                  simp only [keepM_bind, keepM_liftArray, keepM_liftMut, keepLast_eq]
                  rw [shape_run_bind]
                  cases hcol : (resizeLiftRange (colon_T_T_Real jFinal B.len)).run s1 with
                  | mk rc s2 =>
                      cases rc with
                      | error e => rfl
                      | ok rng =>
                          dsimp only
                          cases hdel : (deleteTailRangeBody B rng).run s2 with
                          | mk rd s3 =>
                              have hdel' : ((do
                                  let iF ← resizeLiftRange (first_OrdinalRange rng)
                                  let iL ← resizeLiftRange (last_OrdinalRange rng)
                                  if iF < int 1 then throw .bounds
                                  if iL > B.len then throw .bounds
                                  let count ← nativeUnitRangeLength rng
                                  bitVectorDeleteRange (fun _ => count) B ⟨iF, iL⟩) : BitMutationM BitVector).run s2 = (rd, s3) := hdel
                              rw [hdel']; cases rd <;> rfl
    -- Loop invariant across `p ∈ [0, n]`
    let MaskInv (p : Nat) (j : I64) (s : Heap) : Prop :=
      ∃ (slotsB : List (Option U64)) (wsB : List U64)
        (slotsM : List (Option U64)) (wsM : List U64) (kept : List Bool),
        VecAt s B.chunks memB offB sizeB slotsB ∧
        VecAt s mask.chunks memM offM sizeM slotsM ∧
        s.contents B.chunks = wsB.map some ∧
        s.contents mask.chunks = wsM.map some ∧
        wsB.length = wsB0.length ∧
        wsM.length = wsM0.length ∧
        (∀ sl ∈ s.memories, sl.length < 2 ^ 60) ∧
        MutationFrame s0 s B.chunks ∧
        (∀ m : Nat, (s.memories[m]?.getD []).length = (s0.memories[m]?.getD []).length) ∧
        (∀ (m c : Nat), ((s0.memories[m]?.getD [])[c]?.getD none).isSome = true →
          ((s.memories[m]?.getD [])[c]?.getD none).isSome = true) ∧
        kept.length ≤ p ∧
        j = int ((kept.length + 1 : Nat) : Int) ∧
        kept.Sublist ((bits s0 B).take p) ∧
        (∀ r (hr : r < kept.length), Models1Group16.bitAt s B r = kept[r]'hr) ∧
        (∀ r, kept.length ≤ r → r < n → Models1Group16.bitAt s B r = Models1Group16.bitAt s0 B r) ∧
        (kept.length = p → s = s0 ∧ ∀ r < p, Models1Group16.bitAt s0 mask r = true) ∧
        ((∀ r < p, Models1Group16.bitAt s0 mask r = true) → kept.length = p) ∧
        (SnapshotSafe s0 B mask → kept = (((bits s0 B).take p).zip ((bits s0 mask).take p)).filterMap
          (fun pair => if pair.2 then some pair.1 else none))
    have hloopRange : ∀ p, p ≤ n → ∃ j s,
        ((forIn ((List.range p).map (fun k => int ((k + 1 : Nat) : Int))) (int 1) (maskStepDef B mask)).run).run s0 =
          (.ok (.ok j), s) ∧ MaskInv p j s := by
      intro p
      induction p with
      | zero =>
          intro _
          refine ⟨int 1, s0, rfl, slotsB0, wsB0, slotsM0, wsM0, [], hvB0, hvM0, hcontB0, hcontM0,
            rfl, rfl, hmem0, mutationFrame_refl s0 B.chunks, fun _ => rfl, fun _ _ h => h,
            Nat.zero_le 0, rfl, List.nil_sublist _, (fun _ hr => by cases hr), fun _ _ _ => rfl,
            fun _ => ⟨rfl, fun _ hr => by omega⟩, fun _ => rfl, fun _ => rfl⟩
      | succ p ih =>
          intro hpLe
          obtain ⟨j, s, hrunP, slotsB, wsB, slotsM, wsM, kept, hvB, hvM, hcontB, hcontM,
            hlenB, hlenM, hmemS, hframeS, hmemLens, hsomeS, hkeptLe, hjEq, hsub, hkeptBits,
            hrestBits, hallKeep, hallKeepRev, hsnap⟩ := ih (Nat.le_of_succ_le hpLe)
          have hpLt : p < n := Nat.lt_of_succ_le hpLe
          have hpMax : p + 1 ≤ 9223372036854775807 := nat_lt_max_le hpLt hnMax
          have hsnoc : (List.range (p + 1)).map (fun k => int ((k + 1 : Nat) : Int)) =
              (List.range p).map (fun k => int ((k + 1 : Nat) : Int)) ++ [int ((p + 1 : Nat) : Int)] := by
            rw [List.range_succ, List.map_append, List.map_singleton]
          -- Evaluate `unsafeBitGetIndex mask.chunks (p + 1)`
          have hpM : p / 64 < wsM.length := div64_lt_room hpLt (hlenM ▸ hroomM)
          have hgetM : (unsafeBitGetIndex mask.chunks (int ((p + 1 : Nat) : Int))).run s =
              (.ok (Models1Group16.bitAt s mask p), s) := by
            have hread := vecAt_read_word hvM hcontM (p / 64) hpM
            have hrun := scalar_internal_read_run s mask.chunks (int ((p + 1 : Nat) : Int))
              (int ((p / 64 + 1 : Nat) : Int)) (int ((p % 64 : Nat) : Int))
              (wsM.getD (p / 64) (u64 0)) (scalar_chunks_nat p hpMax) hread
            rw [hrun, scalar_mask_test _ (p % 64) (Nat.mod_lt _ (by decide))]
            have hsome : (s.contents mask.chunks)[p / 64]? = some (some (wsM.getD (p / 64) (u64 0))) := by
              rw [hcontM, List.getElem?_map, List.getElem?_eq_getElem hpM, List.getElem_eq_getD]; rfl
            have hbit := bitAt_of_some (N := 1) s mask p _ hsome
            exact congrArg (fun b => (Except.ok b, s)) hbit.symm
          -- SnapshotSafe implies live mask[p] = initial mask[p]
          have hsnapBit : SnapshotSafe s0 B mask → Models1Group16.bitAt s mask p = Models1Group16.bitAt s0 mask p := by
            intro hss
            unfold SnapshotSafe at hss
            rw [hvB0.1, hvM0.1] at hss
            dsimp only at hss
            have hcellM : (s.contents mask.chunks)[p / 64]? = (s0.contents mask.chunks)[p / 64]? ∨
                Models1Group16.bitAt s mask p = Models1Group16.bitAt s0 mask p := by
              rcases hss with hneMem | hdisj1 | hdisj2 | ⟨hoffEq, _⟩
              · left
                have hnotIn : ¬ InChunkWindow s0 B.chunks memM ((offM.val - 1).toNat + p / 64) := by
                  intro ⟨hdr, ha, hm, _, _⟩
                  rw [hvB0.1] at ha; cases ha; exact hneMem hm
                have h1 := hframeS.2.2 memM ((offM.val - 1).toNat + p / 64) hnotIn
                rw [hvM.contents, hvM0.contents]
                simp only [vwWindow, List.getElem?_take, List.getElem?_drop]
                have hltS : p / 64 < sizeM.val.toNat := by
                  have h1 := congrArg List.length hcontM0
                  rw [hvM0.contents, vwWindow_length hvM0, List.length_map] at h1; omega
                rw [if_pos hltS, if_pos hltS]
                simpa only [hvM.2.1, hvM0.2.1, Option.getD_some] using h1
              · left
                have hnotIn : ¬ InChunkWindow s0 B.chunks memM ((offM.val - 1).toNat + p / 64) := by
                  intro ⟨hdr, ha, hm, h1, h2⟩
                  rw [hvB0.1] at ha; cases ha; dsimp only at h1 h2; have := hvM0.2.2.1; omega
                have h1 := hframeS.2.2 memM ((offM.val - 1).toNat + p / 64) hnotIn
                rw [hvM.contents, hvM0.contents]
                simp only [vwWindow, List.getElem?_take, List.getElem?_drop]
                have hltS : p / 64 < sizeM.val.toNat := by
                  have h1 := congrArg List.length hcontM0
                  rw [hvM0.contents, vwWindow_length hvM0, List.length_map] at h1; omega
                rw [if_pos hltS, if_pos hltS]
                simpa only [hvM.2.1, hvM0.2.1, Option.getD_some] using h1
              · left
                have hnotIn : ¬ InChunkWindow s0 B.chunks memM ((offM.val - 1).toNat + p / 64) := by
                  intro ⟨hdr, ha, hm, h1, h2⟩
                  rw [hvB0.1] at ha; cases ha; dsimp only at h1 h2
                  have hltS : p / 64 < sizeM.val.toNat := by
                    have h1 := congrArg List.length hcontM0
                    rw [hvM0.contents, vwWindow_length hvM0, List.length_map] at h1; omega
                  have := hvM0.2.2.1; have := hvM0.2.2.2.1; omega
                have h1 := hframeS.2.2 memM ((offM.val - 1).toNat + p / 64) hnotIn
                rw [hvM.contents, hvM0.contents]
                simp only [vwWindow, List.getElem?_take, List.getElem?_drop]
                have hltS : p / 64 < sizeM.val.toNat := by
                  have h1 := congrArg List.length hcontM0
                  rw [hvM0.contents, vwWindow_length hvM0, List.length_map] at h1; omega
                rw [if_pos hltS, if_pos hltS]
                simpa only [hvM.2.1, hvM0.2.1, Option.getD_some] using h1
              · right
                by_cases hmemEq : memB = memM
                · subst hmemEq
                  have hsameCell (st : Heap) (slB slM : List (Option U64))
                      (hvb : VecAt st B.chunks memB offB sizeB slB)
                      (hvm : VecAt st mask.chunks memB offM sizeM slM) :
                      (st.contents mask.chunks)[p / 64]? = (st.contents B.chunks)[p / 64]? := by
                    have hsl : slB = slM := by
                      have h1 := hvb.2.1; have h2 := hvm.2.1; rw [h1] at h2; exact Option.some.inj h2
                    subst hsl
                    have hltB : p / 64 < sizeB.val.toNat := by
                      have h1 := congrArg List.length hcontB0
                      rw [hvB0.contents, vwWindow_length hvB0, List.length_map] at h1
                      exact div64_lt_room hpLt (h1 ▸ hroomB)
                    have hltM : p / 64 < sizeM.val.toNat := by
                      have h1 := congrArg List.length hcontM0
                      rw [hvM0.contents, vwWindow_length hvM0, List.length_map] at h1
                      exact div64_lt_room hpLt (h1 ▸ hroomM)
                    rw [hvm.contents, hvb.contents]
                    simp only [vwWindow, List.getElem?_take, List.getElem?_drop, if_pos hltM, if_pos hltB, hoffEq]
                  have h1 : Models1Group16.bitAt s mask p = Models1Group16.bitAt s B p := by
                    unfold Models1Group16.bitAt; rw [hsameCell s slotsB slotsM hvB hvM]
                  have h2 : Models1Group16.bitAt s0 mask p = Models1Group16.bitAt s0 B p := by
                    unfold Models1Group16.bitAt; rw [hsameCell s0 slotsB0 slotsM0 hvB0 hvM0]
                  rw [h1, h2, hrestBits p hkeptLe hpLt]
                · have hnotIn : ¬ InChunkWindow s0 B.chunks memM ((offM.val - 1).toNat + p / 64) := by
                    intro ⟨hdr, ha, hm, _, _⟩
                    rw [hvB0.1] at ha; cases ha; exact hmemEq hm
                  have h1 := hframeS.2.2 memM ((offM.val - 1).toNat + p / 64) hnotIn
                  unfold Models1Group16.bitAt
                  rw [hvM.contents, hvM0.contents]
                  simp only [vwWindow, List.getElem?_take, List.getElem?_drop]
                  have hltS : p / 64 < sizeM.val.toNat := by
                    have h1 := congrArg List.length hcontM0
                    rw [hvM0.contents, vwWindow_length hvM0, List.length_map] at h1; omega
                  rw [if_pos hltS, if_pos hltS]
                  have hcell : slotsM[(offM.val - 1).toNat + p / 64]? = slotsM0[(offM.val - 1).toNat + p / 64]? := by
                    simpa only [hvM.2.1, hvM0.2.1, Option.getD_some] using h1
                  rw [hcell]
            rcases hcellM with hcellEq | hbitEq
            · unfold Models1Group16.bitAt; rw [hcellEq]
            · exact hbitEq
          have htakeSuccB : (bits s0 B).take (p + 1) = (bits s0 B).take p ++ [Models1Group16.bitAt s0 B p] := by
            have hlt : p < (bits s0 B).length := by
              simp only [Models1Group16.bits, List.length_map, List.length_range]; exact hpLt
            rw [List.take_succ_eq_append_getElem hlt]
            simp [Models1Group16.bits]
          have htakeSuccM : (bits s0 mask).take (p + 1) = (bits s0 mask).take p ++ [Models1Group16.bitAt s0 mask p] := by
            have hlt : p < (bits s0 mask).length := by
              simp only [Models1Group16.bits, List.length_map, List.length_range, hlenEq]; exact hpLt
            rw [List.take_succ_eq_append_getElem hlt]
            simp [Models1Group16.bits]
          have hzipSucc : ((bits s0 B).take (p + 1)).zip ((bits s0 mask).take (p + 1)) =
              ((bits s0 B).take p).zip ((bits s0 mask).take p) ++ [(Models1Group16.bitAt s0 B p, Models1Group16.bitAt s0 mask p)] := by
            rw [htakeSuccB, htakeSuccM, List.zip_append]
            · rfl
            · simp only [Models1Group16.bits, List.length_take, List.length_map, List.length_range, hlenEq]
          cases hmb : Models1Group16.bitAt s mask p with
          | false =>
              have hstepF : ((maskStepDef B mask (int ((p + 1 : Nat) : Int)) j).run).run s = (.ok (.ok (.yield j)), s) := by
                rw [maskStepDef_run, hgetM, hmb]
              refine ⟨j, s, ?_, slotsB, wsB, slotsM, wsM, kept, hvB, hvM, hcontB, hcontM,
                hlenB, hlenM, hmemS, hframeS, hmemLens, hsomeS, Nat.le_succ_of_le hkeptLe, hjEq, ?_, hkeptBits,
                hrestBits, fun h => False.elim (Nat.not_lt_of_ge hkeptLe (h ▸ Nat.lt_succ_self p)), ?_, ?_⟩
              · rw [hsnoc, forIn_keepM_append_yielding _ _ (int 1) _ (maskStepDef_yield B mask) s0 s j hrunP]
                rw [List.forIn_cons, keepM_bind, hstepF]; dsimp only
                rw [List.forIn_nil, keepM_pure]
              · rw [htakeSuccB]
                simpa only [List.append_nil] using List.Sublist.append hsub (List.nil_sublist _)
              · intro hall
                have hkp := hallKeepRev (fun r hr => hall r (Nat.lt_succ_of_lt hr))
                obtain ⟨hsEq, _⟩ := hallKeep hkp
                rw [hsEq] at hmb
                have ht := hall p (Nat.lt_succ_self p)
                rw [ht] at hmb; cases hmb
              · intro hss
                rw [hzipSucc, List.filterMap_append, ← hsnapBit hss, hmb]
                simpa only [List.filterMap_cons, List.filterMap_nil, Bool.false_eq_true, ite_false,
                  List.append_nil] using hsnap hss
          | true =>
              have hkeptMax : kept.length + 1 ≤ 9223372036854775807 :=
                nat_lt_max_le (Nat.lt_of_le_of_lt hkeptLe hpLt) hnMax
              have hjNext : j + int 1 = int (((kept.length + 1) + 1 : Nat) : Int) := by
                rw [hjEq, packedInt_add]; rfl
              have hneIff : (int ((p + 1 : Nat) : Int) != j) = decide (kept.length ≠ p) := by
                rw [hjEq]
                apply Bool.eq_iff_iff.mpr
                rw [bne_iff_ne, decide_eq_true_eq]
                constructor
                · intro hne he; exact hne (by rw [he])
                · intro hne he
                  have hv := congrArg Subtype.val he
                  rw [packedInt_val (p + 1) hpMax, packedInt_val (kept.length + 1) hkeptMax] at hv
                  exact hne (nat_ne_of_add1_eq hv)
              by_cases hke : kept.length = p
              · have hstepSame : ((maskStepDef B mask (int ((p + 1 : Nat) : Int)) j).run).run s =
                    (.ok (.ok (.yield (int (((kept.length + 1) + 1 : Nat) : Int)))), s) := by
                  rw [maskStepDef_run, hgetM, hmb, hneIff]
                  simp only [hke, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, hjNext]
                obtain ⟨hsEq, hallPrev⟩ := hallKeep hke
                refine ⟨int (((kept.length + 1) + 1 : Nat) : Int), s, ?_,
                  slotsB, wsB, slotsM, wsM, kept ++ [Models1Group16.bitAt s0 B p], hvB, hvM, hcontB, hcontM,
                  hlenB, hlenM, hmemS, hframeS, hmemLens, hsomeS,
                  by simp only [List.length_append, List.length_singleton]; exact Nat.succ_le_succ hkeptLe,
                  by simp only [List.length_append, List.length_singleton], ?_, ?_, ?_, ?_, ?_, ?_⟩
                · rw [hsnoc, forIn_keepM_append_yielding _ _ (int 1) _ (maskStepDef_yield B mask) s0 s j hrunP]
                  rw [List.forIn_cons, keepM_bind, hstepSame]; dsimp only
                  rw [List.forIn_nil, keepM_pure]
                · rw [htakeSuccB]; exact List.Sublist.append hsub (List.Sublist.refl _)
                · intro r hr
                  by_cases hrk : r < kept.length
                  · rw [List.getElem_append_left hrk]; exact hkeptBits r hrk
                  · have hlt : r < kept.length + 1 := by
                      simpa only [List.length_append, List.length_singleton] using hr
                    have hreq : r = p := (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hrk) hlt).trans hke
                    subst r
                    simp only [List.getElem_append_right (Nat.le_of_eq hke), hke, Nat.sub_self,
                      List.getElem_singleton]
                    exact congrArg (fun st => Models1Group16.bitAt st B p) hsEq
                · intro r hr hrb
                  have hrGe : kept.length + 1 ≤ r := by
                    simpa only [List.length_append, List.length_singleton] using hr
                  exact hrestBits r (Nat.le_trans (Nat.le_succ _) hrGe) hrb
                · intro _; refine ⟨hsEq, fun r hr => ?_⟩
                  by_cases hrp : r < p
                  · exact hallPrev r hrp
                  · have hreq : r = p := Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hrp) hr
                    subst r
                    exact Eq.subst (motive := fun st => Models1Group16.bitAt st mask p = true) hsEq hmb
                · intro _; simp only [List.length_append, List.length_singleton, hke]
                · intro hss
                  rw [hzipSucc, List.filterMap_append, ← hsnapBit hss, hmb]
                  simp only [List.filterMap_cons, List.filterMap_nil, ite_true, hsnap hss]
              · have hpB : p / 64 < wsB.length := div64_lt_room hpLt (hlenB ▸ hroomB)
                have hgetB : (unsafeBitGetIndex B.chunks (int ((p + 1 : Nat) : Int))).run s =
                    (.ok (Models1Group16.bitAt s0 B p), s) := by
                  have hread := vecAt_read_word hvB hcontB (p / 64) hpB
                  have hrun := scalar_internal_read_run s B.chunks (int ((p + 1 : Nat) : Int))
                    (int ((p / 64 + 1 : Nat) : Int)) (int ((p % 64 : Nat) : Int))
                    (wsB.getD (p / 64) (u64 0)) (scalar_chunks_nat p hpMax) hread
                  rw [hrun, scalar_mask_test _ (p % 64) (Nat.mod_lt _ (by decide))]
                  have hsome : (s.contents B.chunks)[p / 64]? = some (some (wsB.getD (p / 64) (u64 0))) := by
                    rw [hcontB, List.getElem?_map, List.getElem?_eq_getElem hpB, List.getElem_eq_getD]; rfl
                  have hbit := bitAt_of_some (N := 1) s B p _ hsome
                  have hbitEq : packedBit (wsB.getD (p / 64) (u64 0)) (p % 64) = Models1Group16.bitAt s0 B p :=
                    hbit.symm.trans (hrestBits p hkeptLe hpLt)
                  exact congrArg (fun b => (Except.ok b, s)) hbitEq
                obtain ⟨s', slotsB', hsetRun, hvB', hcontB', hmemS', hframeStep, hmemLensStep, hsomeStep, hbits'⟩ :=
                  vecAt_unsafeBitSetIndex s B memB offB sizeB slotsB wsB kept.length (Models1Group16.bitAt s0 B p)
                    hvB hcontB hmemS (div64_lt_room (Nat.lt_of_le_of_lt hkeptLe hpLt) (hlenB ▸ hroomB)) hkeptMax
                have hstepWrite : ((maskStepDef B mask (int ((p + 1 : Nat) : Int)) j).run).run s =
                    (.ok (.ok (.yield (int (((kept.length + 1) + 1 : Nat) : Int)))), s') := by
                  rw [maskStepDef_run, hgetM, hmb, hneIff]
                  simp only [hke, ne_eq, not_false_eq_true, decide_true, ite_true, hgetB, hjEq, hsetRun]
                  rw [packedInt_add]; rfl
                -- Reconstruct VecAt and contents for `mask` in `s'`
                have hvM' : ∃ slotsM', VecAt s' mask.chunks memM offM sizeM slotsM' := by
                  have hml : memM < s'.memories.length := by
                    rw [hframeStep.2.1]; exact (List.getElem?_eq_some_iff.mp hvM.2.1).choose
                  refine ⟨(s'.memories)[memM]'hml, ?_⟩
                  have hlenEqM : ((s'.memories)[memM]'hml).length = slotsM.length := by
                    have h1 := hmemLensStep memM
                    simp only [List.getElem?_eq_getElem hml, hvM.2.1, Option.getD_some] at h1
                    exact h1
                  exact ⟨by rw [hframeStep.1]; exact hvM.1, List.getElem?_eq_getElem hml,
                    hvM.2.2.1, hvM.2.2.2.1, by rw [hlenEqM]; exact hvM.2.2.2.2.1,
                    by rw [hlenEqM]; exact hvM.2.2.2.2.2⟩
                obtain ⟨slotsM', hvM'⟩ := hvM'
                have hallSomeM' : ∀ cell ∈ s'.contents mask.chunks, cell.isSome = true := by
                  intro cell hcell
                  rw [hvM'.contents] at hcell
                  obtain ⟨cIdx, hcIdx, rfl⟩ := List.mem_iff_getElem.mp hcell
                  have hcLt : cIdx < sizeM.val.toNat := by rw [vwWindow_length hvM'] at hcIdx; exact hcIdx
                  have hposEq : (vwWindow slotsM' offM sizeM)[cIdx]'hcIdx =
                      (s'.memories[memM]?.getD [])[(offM.val - 1).toNat + cIdx]?.getD none := by
                    have hltSl : (offM.val - 1).toNat + cIdx < slotsM'.length := by
                      have := hvM'.2.2.1; have := hvM'.2.2.2.2.1; omega
                    simp only [vwWindow, List.getElem_take, List.getElem_drop, hvM'.2.1, Option.getD_some,
                      List.getElem?_eq_getElem hltSl, Option.getD_some]
                  rw [hposEq]
                  apply hsomeStep memM ((offM.val - 1).toNat + cIdx)
                  have hltSl0 : (offM.val - 1).toNat + cIdx < slotsM.length := by
                    have := hvM.2.2.1; have := hvM.2.2.2.2.1; omega
                  have hcell0 : ((s.memories[memM]?.getD [])[(offM.val - 1).toNat + cIdx]?.getD none) =
                      (s.contents mask.chunks)[cIdx]'(by rw [hvM.contents, vwWindow_length hvM]; exact hcLt) := by
                    simp only [hvM.contents, vwWindow, List.getElem_take, List.getElem_drop, hvM.2.1,
                      Option.getD_some, List.getElem?_eq_getElem hltSl0, Option.getD_some]
                  rw [hcell0]
                  have hmemC : (s.contents mask.chunks)[cIdx]'(by rw [hvM.contents, vwWindow_length hvM]; exact hcLt) ∈ wsM.map some :=
                    Eq.subst
                      (motive := fun l => (s.contents mask.chunks)[cIdx]'(by rw [hvM.contents, vwWindow_length hvM]; exact hcLt) ∈ l)
                      hcontM
                      (List.getElem_mem (l := s.contents mask.chunks) (n := cIdx) (by rw [hvM.contents, vwWindow_length hvM]; exact hcLt))
                  rw [List.mem_map] at hmemC
                  obtain ⟨_, _, hce⟩ := hmemC; rw [← hce]; rfl
                obtain ⟨wsM', hcontM'⟩ := contents_all_some_words hallSomeM'
                have hlenM' : wsM'.length = wsM0.length := by
                  have h1 := congrArg List.length hcontM'
                  have h2 := congrArg List.length hcontM0
                  rw [hvM'.contents, vwWindow_length hvM', List.length_map] at h1
                  rw [hvM0.contents, vwWindow_length hvM0, List.length_map] at h2
                  exact h1.symm.trans h2
                refine ⟨int (((kept.length + 1) + 1 : Nat) : Int), s', ?_,
                  slotsB', _, slotsM', wsM', kept ++ [Models1Group16.bitAt s0 B p], hvB', hvM', hcontB', hcontM',
                  by rw [List.length_set, hlenB], hlenM', hmemS',
                  mutationFrame_trans hframeS hframeStep,
                  fun m => (hmemLensStep m).trans (hmemLens m),
                  fun m c hc => hsomeStep m c (hsomeS m c hc),
                  by simp only [List.length_append, List.length_singleton]; exact Nat.succ_le_succ hkeptLe,
                  by simp only [List.length_append, List.length_singleton], ?_, ?_, ?_,
                  fun h => False.elim (hke (Nat.succ.inj (by simpa only [List.length_append, List.length_singleton] using h))),
                  ?_, ?_⟩
                · rw [hsnoc, forIn_keepM_append_yielding _ _ (int 1) _ (maskStepDef_yield B mask) s0 s j hrunP]
                  rw [List.forIn_cons, keepM_bind, hstepWrite]; dsimp only
                  rw [List.forIn_nil, keepM_pure]
                · rw [htakeSuccB]; exact List.Sublist.append hsub (List.Sublist.refl _)
                · intro r hr
                  have hrLtSucc : r < kept.length + 1 := by
                    simpa only [List.length_append, List.length_singleton] using hr
                  rw [hbits' r (div64_lt_room (Nat.lt_of_lt_of_le hrLtSucc (Nat.le_trans (Nat.succ_le_succ hkeptLe) hpLe)) (hlenB ▸ hroomB))]
                  by_cases hrk : r = kept.length
                  · subst r; simp only [ite_true, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
                  · have hrLt : r < kept.length := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hrLtSucc) hrk
                    rw [if_neg hrk, List.getElem_append_left hrLt]
                    exact hkeptBits r hrLt
                · intro r hr hrb
                  have hrGe : kept.length + 1 ≤ r := by
                    simpa only [List.length_append, List.length_singleton] using hr
                  rw [hbits' r (div64_lt_room hrb (hlenB ▸ hroomB)), if_neg (Nat.ne_of_gt hrGe)]
                  exact hrestBits r (Nat.le_trans (Nat.le_succ _) hrGe) hrb
                · intro hall
                  exfalso; exact hke (hallKeepRev (fun r hr => hall r (Nat.lt_succ_of_lt hr)))
                · intro hss
                  rw [hzipSucc, List.filterMap_append, ← hsnapBit hss, hmb]
                  simp only [List.filterMap_cons, List.filterMap_nil, ite_true, hsnap hss]
    -- Complete the loop at `p = n`
    obtain ⟨jFinal, sEnd, hrunAll, slotsB, wsB, slotsM, wsM, kept, hvB, hvM, hcontB, hcontM,
      hlenB, hlenM, hmemEnd, _, _, _, hkeptLe, hjEq, hsub, hkeptBits, _, hallKeep, hallKeepRev, hsnap⟩ :=
      hloopRange n (Nat.le_refl n)
    rw [← hrangeN] at hrunAll
    have hreadEnd : Readable sEnd B := by
      refine ⟨hvB.valid, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.1,
        by rw [hcontB, List.length_map, hlenB]; exact hroomB,
        by intro cell hc; rw [hcontB, List.mem_map] at hc; obtain ⟨_, _, rfl⟩ := hc; rfl,
        hmemEnd⟩
    have hallIff : ((bits s0 mask).all id = true) ↔ (∀ r < n, Models1Group16.bitAt s0 mask r = true) := by
      rw [List.all_eq_true]
      simp only [Models1Group16.bits, id_eq, List.mem_map, List.mem_range, hlenEq]
      constructor
      · intro h r hr; exact h _ ⟨r, hr, rfl⟩
      · rintro h _ ⟨r, hr, rfl⟩; exact h r hr
    by_cases hov : B.len.val = (2 : Int)^63 - 1 ∧ (bits s0 mask).all id = true
    · rw [if_pos hov]
      have hkeptN : kept.length = n := hallKeepRev (hallIff.mp hov.2)
      have hsEq : sEnd = s0 := (hallKeep hkeptN).1
      have hwrapNeg : jFinal.val < 1 := by
        rw [hjEq, hkeptN]; dsimp only [n]; rw [hov.1]; decide
      have htail := deleteNativeTailRange_colon_run sEnd B jFinal hreadEnd (by have := hB.2.1; omega)
      rw [if_pos hwrapNeg] at htail
      rw [hunfold, hrunAll]; dsimp only; rw [htail, hsEq]; exact ⟨rfl, rfl⟩
    · rw [if_neg hov]
      have hkeptLtMax : kept.length < 2 ^ 63 - 1 := by
        by_cases hlenMax : B.len.val = (2 : Int)^63 - 1
        · have hnotAll : ¬ (∀ r < n, Models1Group16.bitAt s0 mask r = true) :=
            fun ha => hov ⟨hlenMax, hallIff.mpr ha⟩
          have hne : kept.length ≠ n := fun hkeptN => hnotAll (hallKeep hkeptN).2
          dsimp only [n] at *; omega
        · dsimp only [n] at *; omega
      have hjVal : jFinal.val = (kept.length : Int) + 1 := by
        rw [hjEq]; exact packedInt_val (kept.length + 1) (by omega)
      have htail := deleteNativeTailRange_colon_run sEnd B jFinal hreadEnd
        (by rw [hjVal]; dsimp only [n] at *; have := hB.2.1; omega)
      rw [if_neg (by omega)] at htail
      obtain ⟨after, htailRun, hkeptVal, hpack, hbitsAfter⟩ := htail
      have hkeptEq : (jFinal.val - 1).toNat = kept.length := by rw [hjVal]; omega
      rw [hkeptEq] at htailRun hkeptVal hpack hbitsAfter
      rw [hunfold, hrunAll]; dsimp only; rw [htailRun]; dsimp only
      have hbitsEq : bits after ({ B with len := int (kept.length : Int) } : BitVector) = kept := by
        apply List.ext_getElem
        · simp only [Models1Group16.bits, List.length_map, List.length_range, hkeptVal, Int.toNat_natCast]
        · intro r hr1 hr2
          simp only [Models1Group16.bits, List.getElem_map, List.getElem_range]
          rw [hbitsAfter r hr2]
          exact hkeptBits r hr2
      refine ⟨rfl, rfl, by change (int (kept.length : Int)).val.toNat ≤ n; rw [hkeptVal, Int.toNat_natCast]; exact hkeptLe,
        hpack, ?_, ?_⟩
      · rw [hbitsEq]
        have htakeAll : (bits s0 B).take n = bits s0 B := by
          apply List.take_of_length_le
          simp only [Models1Group16.bits, List.length_map, List.length_range]; exact Nat.le_refl _
        rwa [htakeAll] at hsub
      · intro hss
        rw [hbitsEq, hsnap hss]
        have htakeB : (bits s0 B).take n = bits s0 B := by
          apply List.take_of_length_le
          simp only [Models1Group16.bits, List.length_map, List.length_range]; exact Nat.le_refl _
        have htakeM : (bits s0 mask).take n = bits s0 mask := by
          apply List.take_of_length_le
          simp only [Models1Group16.bits, List.length_map, List.length_range, hlenEq]; exact Nat.le_refl _
        rw [htakeB, htakeM]

end JuliaLean.Proofs.base.bitarray.PushProofHelpersKeep
