import JuliaLean.Proofs.base.intfuncs.DecimalArithmetic

namespace JuliaLean.Proofs.base.intfuncs.holdRestated

open JuliaLean JuliaLean.base.intfuncs
open JuliaLean.Derived.Topic4.Group12

private theorem decimalLitVal (x : Int) (hlo : -9223372036854775808 ≤ x)
    (hhi : x ≤ 9223372036854775807) : (JuliaLean.base.int.lit .i64 x).val = x :=
  wrapInt_of_inRange .i64 x ⟨hlo, hhi⟩

private theorem appendPair_arithmetic (m n fuel : Nat) (hpair : n + 2 = m) (hbudget : m < fuel + 1) :
    n < fuel ∧ m / 2 + 1 = (n / 2 + 1) + 1 ∧ ¬ (m : Int) < 2 ∧ (m : Int) - 2 = n := by
  omega

private theorem appendPair_positions (p n : Int) (hn : ¬ n < 2) :
    (p ≤ p + n - 2 ∧ p + n - 2 < p + n) ∧ (p ≤ p + n - 1 ∧ p + n - 1 < p + n) := by
  omega

private theorem appendPair_extend (p n d q : Int) (h : n - 2 = d) (hq : q < p + d) :
    q < p + n := by omega

private theorem split_last_pair (l : List Nat) (h : 2 ≤ l.length) :
    ∃ pre a b, l = pre ++ [a, b] ∧ pre.length + 2 = l.length := by
  let k := l.length - 2
  have hl : (l.drop k).length = 2 := by simp only [List.length_drop, k]; omega
  rcases hd : l.drop k with _ | ⟨a, tail⟩
  · simp [hd] at hl
  · rw [hd] at hl
    cases tail with
    | nil => simp at hl
    | cons b rest =>
      have hr : rest = [] := by
        apply List.length_eq_zero_iff.mp
        simpa only [List.length_cons, Nat.succ.injEq] using hl
      subst rest
      refine ⟨l.take k, a, b, ?_, ?_⟩
      · simpa only [hd] using (List.take_append_drop k l).symm
      · rw [List.length_take, Nat.min_eq_left (by omega)]
        omega

private theorem appendC_map {U : Type} (value : U → Int) (divrem : U → Nat → Jl (U × Nat))
    (len : JInt64) (digits : U) (buf : Buffer) (pos : JInt64) :
    appendCDigits value divrem len digits buf pos =
      (appendLoop value divrem (len.val.toNat / 2 + 1) len.val digits buf pos.val).map (fun s =>
        (if s.1 = 1 then store s.2.2 pos.val (48 + (value s.2.1).toNat % 10) else s.2.2,
          JuliaLean.base.int.add pos len)) := by
  unfold appendCDigits
  generalize appendLoop value divrem (len.val.toNat / 2 + 1) len.val digits buf pos.val = r
  rcases r with error | ⟨i, x, b⟩ <;> rfl

private theorem appendC_pair_step {U : Type} (value : U → Int)
    (divrem : U → Nat → Jl (U × Nat)) (len len' pos : JInt64) (x q : U)
    (before : Buffer) (r v : Nat)
    (hfuel : len.val.toNat / 2 + 1 = (len'.val.toNat / 2 + 1) + 1)
    (hlen : ¬ len.val < 2) (hdiff : len.val - 2 = len'.val)
    (hdiv : divrem x 100 = .ok (q, r)) (hv : decimalPair r = .ok v)
    (hi : wrapInt .i64 (pos.val + len.val - 2) = pos.val + len.val - 2)
    (hj : wrapInt .i64 (pos.val + len.val - 1) = pos.val + len.val - 1) :
    let next := store (store (readTable before (r + 1) 100) (pos.val + len.val - 2) (v % 256))
      (pos.val + len.val - 1) (v / 256 % 256)
    appendCDigits value divrem len x before pos =
      (appendCDigits value divrem len' q next pos).map
        (fun result => (result.1, JuliaLean.base.int.add pos len)) := by
  dsimp only
  rw [appendC_map, appendC_map, hfuel, appendLoop]
  simp only [hlen, ite_false, hdiv, hv, Bind.bind, Except.bind, hi, hj]
  rw [hdiff]
  generalize appendLoop value divrem (len'.val.toNat / 2 + 1) len'.val q _ pos.val = result
  cases result <;> rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
open FormatWork HexFormatWork in
private theorem append_decimal_frame_fuel (fuel : Nat) {t : IntTy} (x : JInt t) (hu : t.signed = false)
    (len pos : JInt64) (before : Buffer) (pre mid rest : List Nat)
    (hbytes : before.bytes = pre ++ mid ++ rest) (hlen : len.val = (mid.length : Int))
    (hpos : pos.val = (pre.length : Int) + 1)
    (hmax : (before.bytes.length : Int) ≤ 9223372036854775807)
    (hbudget : mid.length < fuel) :
    ∃ out, appendCDigits Subtype.val unsignedDivrem len x before pos =
        .ok (out, JuliaLean.base.int.add pos len) ∧
      out.bytes = pre ++ writtenDigits 10 false mid.length x.val ++ rest ∧
      ∃ stores, out.writes = before.writes ++ stores ∧
        ∀ i ∈ stores, pos.val ≤ i ∧ i < pos.val + len.val := by
  induction fuel generalizing x len pos before pre mid rest
  case zero => omega
  rename_i fuel ih
  have hx := JuliaLean.Proofs.base.int.nonneg_of_unsigned hu x
  have hk : len.val.toNat = mid.length := by rw [hlen, Int.toNat_natCast]
  cases hm : mid.length with
  | zero =>
    have hmid : mid = [] := List.length_eq_zero_iff.mp hm
    have hl0 : len.val = 0 := by rw [hlen, hm]; rfl
    refine ⟨before, ?_, by simpa only [hmid, List.length_nil, writtenDigits] using hbytes,
      [], by simp, by simp⟩
    simp [appendCDigits, hk, hm, appendLoop, hl0, Pure.pure, Except.pure, Bind.bind, Except.bind]
  | succ k =>
    by_cases h0 : k = 0
    · have hmid : ∃ a, mid = [a] := List.length_eq_one_iff.mp (by omega)
      obtain ⟨a, rfl⟩ := hmid
      subst k
      have h1 : len.val = 1 := hlen
      have hr : x.val.toNat % 10 = (x.val % 10).toNat := by omega
      let d := 48 + x.val.toNat % 10
      refine ⟨store before pos.val d, ?_, ?_, [pos.val], rfl, ?_⟩
      · simp [appendCDigits, appendLoop, h1, d, Pure.pure, Except.pure, Bind.bind, Except.bind]
      · have he := store_at_append before pre a rest d
          (by simpa only [List.append_assoc, List.singleton_append] using hbytes) (by dsimp [d]; omega)
        simpa only [hpos, List.length_singleton, writtenDigits, List.nil_append, List.append_assoc,
          List.singleton_append, asciiDigit, show (x.val % 10).toNat < 10 by omega,
          ite_true, d, hr] using he
      · intro i hi
        simp only [List.mem_singleton] at hi
        subst i
        rw [h1]
        omega
    · obtain ⟨mid', a, b, hmid, hk'⟩ := split_last_pair mid (by omega)
      let r := (x.val % 100).toNat
      obtain ⟨q, hdiv, hq⟩ := unsignedDivrem_eq x 100 (by decide) hu
      have hr : r < 100 := by dsimp [r]; omega
      obtain ⟨v, hv, hv1, hv2⟩ := append_decimal_pair r hr
      let i := pos.val + len.val - 2
      let j := pos.val + len.val - 1
      let after := store (store (readTable before (r + 1) 100) i (v % 256))
        j (v / 256 % 256)
      have hi : i = ((pre ++ mid').length : Int) + 1 := by
        simp only [i, hpos, hlen, List.length_append, Int.natCast_add]; omega
      have hj : j = ((pre ++ mid' ++ [v % 256]).length : Int) + 1 := by
        simp only [j, hpos, hlen, List.length_append, List.length_singleton,
          Int.natCast_add, Int.natCast_one]; omega
      have htot : (pre.length : Int) + mid.length + rest.length ≤ 9223372036854775807 := by
        simpa only [hbytes, List.length_append, Int.natCast_add] using hmax
      have hiw : wrapInt .i64 i = i := decimalLitVal _ (by dsimp [i]; omega) (by dsimp [i]; omega)
      have hjw : wrapInt .i64 j = j := decimalLitVal _ (by dsimp [j]; omega) (by dsimp [j]; omega)
      have hfirst : (store (readTable before (r + 1) 100) i (v % 256)).bytes =
          (pre ++ mid') ++ v % 256 :: b :: rest := by
        rw [hi]
        apply store_at_append
        · change before.bytes = _
          simpa only [hmid, List.append_assoc, List.cons_append, List.nil_append] using hbytes
        · omega
      have hafter : after.bytes = pre ++ mid' ++ (v % 256 :: (v / 256 % 256) :: rest) := by
        dsimp only [after]
        rw [hj]
        have h := store_at_append (store (readTable before (r + 1) 100) i (v % 256))
          (pre ++ mid' ++ [v % 256]) b rest (v / 256 % 256)
          (by simpa only [List.append_assoc, List.singleton_append] using hfirst) (by omega)
        simpa only [List.append_assoc, List.singleton_append] using h
      let len' := JuliaLean.base.int.lit .i64 (mid'.length : Int)
      have hlen' : len'.val = (mid'.length : Int) := decimalLitVal _ (by omega) (by omega)
      have hmax' : (after.bytes.length : Int) ≤ 9223372036854775807 := by
        simp only [hafter, List.length_append, List.length_cons, Int.natCast_add, Int.natCast_one]
        omega
      obtain ⟨hbudget', hfu, hl, hd⟩ := appendPair_arithmetic mid.length mid'.length fuel hk' hbudget
      have hfuel : len.val.toNat / 2 + 1 = (len'.val.toNat / 2 + 1) + 1 := by
        simpa only [hk, hlen', Int.toNat_natCast] using hfu
      have hl2 : ¬ len.val < 2 := by rw [hlen]; exact hl
      have hdiff : len.val - 2 = len'.val := by rw [hlen, hlen']; exact hd
      obtain ⟨out, hout, hstr, sw, hw, hsw⟩ := ih q len' pos after
        pre mid' (v % 256 :: (v / 256 % 256) :: rest) hafter hlen' hpos hmax' hbudget'
      refine ⟨out, ?_, ?_, i :: j :: sw, ?_, ?_⟩
      · have step := appendC_pair_step Subtype.val unsignedDivrem len len' pos x q before r v
          hfuel hl2 hdiff hdiv hv hiw hjw
        change appendCDigits Subtype.val unsignedDivrem len x before pos =
          (appendCDigits Subtype.val unsignedDivrem len' q after pos).map
            (fun result => (result.1, JuliaLean.base.int.add pos len)) at step
        rw [step, hout]
        rfl
      · rw [hstr, ← hm, ← hk', written_decimal_pair _ _ r rfl, hq, hv1, hv2]
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.singleton_append,
          show ((100 : Nat) : Int) = 100 from rfl]
      · simpa only [after, store, readTable, List.append_assoc, List.singleton_append,
          List.cons_append, List.nil_append] using hw
      · intro p hp
        simp only [List.mem_cons] at hp
        obtain ⟨hi', hj'⟩ := appendPair_positions pos.val len.val hl2
        rcases hp with h | h | hp
        · rw [h]; exact hi'
        · rw [h]; exact hj'
        · obtain ⟨hlo, hhi⟩ := hsw _ hp
          exact ⟨hlo, appendPair_extend pos.val len.val len'.val p hdiff hhi⟩

open FormatWork in
private theorem append_decimal_frame {t : IntTy} (x : JInt t) (hu : t.signed = false)
    (len pos : JInt64) (before : Buffer) (pre mid rest : List Nat)
    (hbytes : before.bytes = pre ++ mid ++ rest) (hlen : len.val = (mid.length : Int))
    (hpos : pos.val = (pre.length : Int) + 1)
    (hmax : (before.bytes.length : Int) ≤ 9223372036854775807) :
    ∃ out, appendCDigits Subtype.val unsignedDivrem len x before pos =
        .ok (out, JuliaLean.base.int.add pos len) ∧
      out.bytes = pre ++ writtenDigits 10 false mid.length x.val ++ rest ∧
      ∃ stores, out.writes = before.writes ++ stores ∧
        ∀ i ∈ stores, pos.val ≤ i ∧ i < pos.val + len.val :=
  append_decimal_frame_fuel (mid.length + 1) x hu len pos before pre mid rest
    hbytes hlen hpos hmax (Nat.lt_succ_self _)

open FormatWork in
private theorem appendResult_of_frame (n length pos : Int) (before : Buffer)
    (result : Jl (Buffer × JInt64)) (hx : 0 ≤ n)
    (hlen : 0 ≤ length) (hpos : 1 ≤ pos)
    (hspan : pos + length - 1 ≤ before.bytes.length) (hcount : n < 10 ^ length.toNat)
    (frame : ∀ pre mid rest : List Nat, before.bytes = pre ++ mid ++ rest →
      (mid.length : Int) = length → (pre.length : Int) + 1 = pos →
      ∃ out next, result = .ok (out, next) ∧ next.val = wrapInt .i64 (pos + length) ∧
        out.bytes = pre ++ writtenDigits 10 false mid.length n ++ rest ∧
        ∃ stores, out.writes = before.writes ++ stores ∧
          ∀ i ∈ stores, pos ≤ i ∧ i < pos + length) :
    DecimalAppendResult n length pos before result := by
  let p := (pos - 1).toNat
  let k := length.toNat
  let pre := before.bytes.take p
  let mid := (before.bytes.drop p).take k
  let rest := (before.bytes.drop p).drop k
  have hp : (p : Int) = pos - 1 := Int.toNat_of_nonneg (by omega)
  have hk : (k : Int) = length := Int.toNat_of_nonneg hlen
  have hpk : p + k ≤ before.bytes.length := by omega
  have hpre : pre.length = p := by
    dsimp only [pre]
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have hmid : mid.length = k := by
    dsimp only [mid]
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have hbytes : before.bytes = pre ++ mid ++ rest := by
    simp only [List.append_assoc, pre, mid, rest, List.take_append_drop]
  obtain ⟨out, next, hrun, hnext, hstr, stores, hstores, hwithin⟩ :=
    frame pre mid rest hbytes (by rw [hmid, hk]) (by rw [hpre]; omega)
  rw [hmid] at hstr
  have hdlen := writtenDigits_length 10 false k n
  refine ⟨out, next, hrun, hnext, ?_, ?_, ?_, ?_⟩
  · simp only [hstr, hbytes, List.length_append, hmid, hdlen]
  · change decodeNumeral 10 ((out.bytes.drop p).take k) = some n
    rw [hstr, List.append_assoc, List.drop_left' hpre, List.take_left' hdlen]
    exact writtenDigits_numeral 10 (by decide) (by decide) k n hx hcount
  · simpa only [hstores, List.drop_left] using hwithin
  · intro j hj he
    rw [hstr, hbytes]
    rcases he with hl | hh
    · have hj' : j < pre.length := by omega
      simp only [List.append_assoc, List.getElem?_append_left hj']
    · have hj' : (pre ++ mid).length ≤ j := by simp [hpre, hmid]; omega
      have hj'' : (pre ++ writtenDigits 10 false k n).length ≤ j := by
        simpa only [List.length_append, hdlen, hmid] using hj'
      rw [List.getElem?_append_right hj', List.getElem?_append_right hj'']
      simp only [List.length_append, hdlen, hmid]

theorem appendDecimalDigits_proven : AppendDecimalDigits := by
  intro t x len pos before hu hlen hpos hspan hmax hcount
  apply appendResult_of_frame _ _ _ _ _
    (JuliaLean.Proofs.base.int.nonneg_of_unsigned hu x) hlen hpos hspan hcount
  intro pre mid rest hbytes hm hp
  obtain ⟨out, hrun, hstr, stores, hstores, hwithin⟩ :=
    append_decimal_frame x hu len pos before pre mid rest hbytes hm.symm hp.symm hmax
  exact ⟨out, JuliaLean.base.int.add pos len, hrun, JuliaLean.Proofs.base.int.add_int_val pos len,
    hstr, stores, hstores, hwithin⟩

private def storeZero (s : Buffer × JInt64) (_ : Nat) : Buffer × JInt64 :=
  (store s.1 s.2.val 48, JuliaLean.base.int.add s.2 (JuliaLean.base.int.lit .i64 1))

open HexFormatWork in
private theorem zero_decimal_frame (fuel : List Nat) (before : Buffer) (pos : JInt64)
    (pre mid rest : List Nat) (hbytes : before.bytes = pre ++ mid ++ rest)
    (hlen : mid.length = fuel.length) (hpos : pos.val = (pre.length : Int) + 1)
    (hmax : (before.bytes.length : Int) ≤ 9223372036854775807) :
    let result := fuel.foldl storeZero (before, pos)
    result.1.bytes = pre ++ List.replicate fuel.length 48 ++ rest ∧
    result.2.val = wrapInt .i64 (pos.val + (fuel.length : Int)) ∧
    ∃ stores, result.1.writes = before.writes ++ stores ∧
      ∀ i ∈ stores, pos.val ≤ i ∧ i < pos.val + (fuel.length : Int) := by
  induction fuel generalizing before pos pre mid with
  | nil =>
    have hm : mid = [] := List.length_eq_zero_iff.mp hlen
    simpa only [List.foldl_nil, List.length_nil, Int.natCast_zero, Int.add_zero,
      List.replicate_zero, hm, JuliaLean.Proofs.base.int.wrapInt_val] using
      (show before.bytes = pre ++ [] ++ rest ∧ pos.val = pos.val ∧
        ∃ stores : List Int, before.writes = before.writes ++ stores ∧
          ∀ i ∈ stores, pos.val ≤ i ∧ i < pos.val from
          ⟨by simpa only [hm] using hbytes, rfl, [], by simp, by simp⟩)
  | cons unused fuel ih =>
    cases mid with
    | nil => simp at hlen
    | cons first mid =>
      let after := store before pos.val 48
      let next := JuliaLean.base.int.add pos (JuliaLean.base.int.lit .i64 1)
      have he : after.bytes = (pre ++ [48]) ++ mid ++ rest := by
        have e := store_at_append before pre first (mid ++ rest) 48
          (by simpa only [List.append_assoc, List.cons_append] using hbytes) (by decide)
        simpa only [after, hpos, List.append_assoc, List.singleton_append, List.cons_append,
          List.nil_append] using e
      have hnwrap : next.val = wrapInt .i64 (pos.val + 1) :=
        JuliaLean.Proofs.base.int.add_int_val _ _
      by_cases hnil : fuel = []
      · subst fuel
        have hmid : mid = [] := List.length_eq_zero_iff.mp
          (by simpa only [List.length_cons, List.length_nil, Nat.succ.injEq] using hlen)
        subst mid
        change after.bytes = _ ∧ next.val = _ ∧ _
        refine ⟨?_, hnwrap, [pos.val], rfl, ?_⟩
        · simpa only [List.append_nil, List.length_singleton, List.replicate_one] using he
        · intro j hj
          simp only [List.mem_singleton] at hj
          subst j
          simp only [List.length_singleton, Int.natCast_one]
          omega
      · have hml : mid.length = fuel.length := by simpa only [List.length_cons, Nat.succ.injEq] using hlen
        have hpositive : 0 < mid.length := by
          rw [hml]
          exact List.length_pos_iff.mpr hnil
        have htotal : (pre.length : Int) + (mid.length : Int) + (rest.length : Int) + 1 ≤ 9223372036854775807 := by
          simp only [hbytes, List.length_append, List.length_cons, Int.natCast_add, Int.natCast_one] at hmax
          omega
        have hnext : next.val = pos.val + 1 :=
          hnwrap.trans (decimalLitVal _ (by omega) (by omega))
        have hafter : (after.bytes.length : Int) ≤ 9223372036854775807 := by
          simp only [he, List.length_append, List.length_singleton, Int.natCast_add, Int.natCast_one]
          omega
        obtain ⟨hstr, hv, stores, hstores, hwithin⟩ := ih after next (pre ++ [48]) mid he hml
          (by simp only [hnext, hpos, List.length_append, List.length_singleton, Int.natCast_add, Int.natCast_one]) hafter
        change (fuel.foldl storeZero (after, next)).1.bytes = _ ∧
          (fuel.foldl storeZero (after, next)).2.val = _ ∧
          ∃ ws, (fuel.foldl storeZero (after, next)).1.writes = before.writes ++ ws ∧ _
        refine ⟨?_, ?_, pos.val :: stores, ?_, ?_⟩
        · rw [hstr]
          simp only [List.length_cons, List.replicate_succ, List.append_assoc, List.singleton_append]
        · rw [hv, hnext]
          congr 1
          simp only [List.length_cons, Int.natCast_add, Int.natCast_one]
          omega
        · simpa only [after, store, List.append_assoc, List.singleton_append] using hstores
        · intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · simp only [List.length_cons, Int.natCast_add, Int.natCast_one]
            omega
          · have h := hwithin _ hi
            simp only [hnext, List.length_cons, Int.natCast_add, Int.natCast_one] at h ⊢
            omega

open FormatWork in
private theorem written_decimal_zero (k : Nat) : writtenDigits 10 false k 0 = List.replicate k 48 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [writtenDigits, Int.zero_ediv, Int.zero_emod, Int.toNat_zero, ih]
    rw [List.replicate_succ']
    rfl

open FormatWork in
private theorem append_nine_frame {t : IntTy} (x : JInt t) (hu : t.signed = false)
    (pos : JInt64) (before : Buffer) (pre mid rest : List Nat)
    (hbytes : before.bytes = pre ++ mid ++ rest) (hlen : mid.length = 9)
    (hpos : pos.val = (pre.length : Int) + 1)
    (hmax : (before.bytes.length : Int) ≤ 9223372036854775807) :
    ∃ out next, appendNineDigits Subtype.val (appendCDigits Subtype.val unsignedDivrem) x before pos =
        .ok (out, next) ∧ next.val = wrapInt .i64 (pos.val + 9) ∧
      out.bytes = pre ++ writtenDigits 10 false 9 x.val ++ rest ∧
      ∃ stores, out.writes = before.writes ++ stores ∧
        ∀ i ∈ stores, pos.val ≤ i ∧ i < pos.val + 9 := by
  by_cases hz : x.val = 0
  · let r := (List.range 9).foldl storeZero (before, pos)
    have hrun : appendNineDigits Subtype.val (appendCDigits Subtype.val unsignedDivrem) x before pos =
        .ok r := by
      simp only [appendNineDigits, hz, ite_true]
      generalize hr : (List.range 9).foldl storeZero (before, pos) = v
      cases v <;> rfl
    obtain ⟨he, hv, stores, hw, hs⟩ := zero_decimal_frame (List.range 9) before pos pre mid rest
      hbytes (by simpa only [List.length_range] using hlen) hpos hmax
    exact ⟨r.1, r.2, hrun, by simpa only [List.length_range, r, show ((9 : Nat) : Int) = 9 from rfl] using hv,
      by simpa only [hz, written_decimal_zero, List.length_range, r] using he,
      stores, hw, by simpa only [List.length_range, show ((9 : Nat) : Int) = 9 from rfl] using hs⟩
  · let len := JuliaLean.base.int.lit .i64 9
    have he : len.val = (mid.length : Int) := by rw [hlen]; rfl
    obtain ⟨out, hrun, he', stores, hw, hs⟩ :=
      append_decimal_frame x hu len pos before pre mid rest hbytes he hpos hmax
    refine ⟨out, JuliaLean.base.int.add pos len, ?_, ?_, by simpa only [hlen] using he', stores, hw, ?_⟩
    · simpa only [appendNineDigits, hz, ite_false] using hrun
    · exact JuliaLean.Proofs.base.int.add_int_val _ _
    · simpa only [he, hlen, show ((9 : Nat) : Int) = 9 from rfl] using hs

theorem appendNineDigitsSpec_proven : AppendNineDigitsSpec := by
  intro t x pos before hu hx hp hspan hmax
  apply appendResult_of_frame _ 9 _ _ _
    (JuliaLean.Proofs.base.int.nonneg_of_unsigned hu x) (by decide) hp (by omega) hx
  intro pre mid rest hbytes hm hpre
  have hl : mid.length = 9 := by omega
  simpa only [hl] using append_nine_frame x hu pos before pre mid rest hbytes hl hpre.symm hmax

private def fastDecimalStep {t : IntTy} (pos : JInt64) (s : Int × JInt t × Buffer) :
    Jl (Int × JInt t × Buffer) := do
  let (i, digits, buf) := s
  if i > 9 ∧ digits.val > IntTy.max .u64 then
    let (q, r) ← unsignedDivrem digits 1000000000
    let (buf, _) ← appendNineDigits Subtype.val (appendCDigits Subtype.val unsignedDivrem)
      (JuliaLean.base.int.lit .u32 r) buf (JuliaLean.base.int.lit .i64 (pos.val + i - 9))
    pure (i - 9, q, buf)
  else pure s

private def fastDecimalRun {t : IntTy} (pos : JInt64) (fuel : Nat) (i : Int) (x : JInt t)
    (before : Buffer) : Jl Buffer := do
  let (i, y, b) ← repeatM fuel (fastDecimalStep pos) (i, x, before)
  let (out, _) ← appendCDigits Subtype.val unsignedDivrem (JuliaLean.base.int.lit .i64 i)
    (JuliaLean.base.int.remT .u64 y) b pos
  pure out

private theorem fastDecimalRun_succ {t : IntTy} (pos : JInt64) (fuel : Nat)
    (state next : Int × JInt t × Buffer) (h : fastDecimalStep pos state = .ok next) :
    fastDecimalRun pos (fuel + 1) state.1 state.2.1 state.2.2 =
      fastDecimalRun pos fuel next.1 next.2.1 next.2.2 := by
  unfold fastDecimalRun
  rw [decimalRepeatSucc, h]
  rfl

private theorem fastDecimalRun_fixed {t : IntTy} (pos : JInt64) (fuel : Nat)
    (i : Int) (x : JInt t) (before out : Buffer) (next : JInt64)
    (hstep : fastDecimalStep pos (i, x, before) = .ok (i, x, before))
    (hrun : appendCDigits Subtype.val unsignedDivrem (JuliaLean.base.int.lit .i64 i)
      (JuliaLean.base.int.remT .u64 x) before pos = .ok (out, next)) :
    fastDecimalRun pos fuel i x before = .ok out := by
  unfold fastDecimalRun
  rw [decimalRepeatFixed _ _ hstep]
  simp only [Bind.bind, Except.bind, hrun, Pure.pure, Except.pure]

private theorem fastDecimalRun_eq {t : IntTy} (pos : JInt64) (len : JInt64) (x : JInt t)
    (before : Buffer) :
    appendCDigitsFast Subtype.val unsignedDivrem (JuliaLean.base.int.remT .u64)
        (appendCDigits Subtype.val unsignedDivrem)
        (appendNineDigits Subtype.val (appendCDigits Subtype.val unsignedDivrem)) len x before pos =
      (fastDecimalRun pos (len.val.toNat / 9 + 1) len.val x before).map
        (fun out => (out, JuliaLean.base.int.add pos len)) := by
  unfold appendCDigitsFast fastDecimalRun
  change (repeatM (len.val.toNat / 9 + 1) (fastDecimalStep pos) (len.val, x, before) >>= _) = _
  generalize repeatM (len.val.toNat / 9 + 1) (fastDecimalStep pos) (len.val, x, before) = r
  rcases r with error | ⟨i, y, b⟩
  · rfl
  · simp only [Bind.bind, Except.bind]
    generalize appendCDigits Subtype.val unsignedDivrem (JuliaLean.base.int.lit .i64 i)
      (JuliaLean.base.int.remT .u64 y) b pos = result
    rcases result with error | ⟨out, next⟩ <;> rfl

open FormatWork in
private theorem fast_decimal_frame {t : IntTy} (x : JInt t) (hu : t.signed = false)
    (fuel : Nat) (pos : JInt64) (before : Buffer) (pre mid rest : List Nat)
    (hbytes : before.bytes = pre ++ mid ++ rest) (hpos : pos.val = (pre.length : Int) + 1)
    (hmax : (before.bytes.length : Int) ≤ 9223372036854775807)
    (hx : x.val < 10 ^ mid.length) (hf : mid.length / 9 + 1 ≤ fuel) :
    ∃ out, fastDecimalRun pos fuel mid.length x before = .ok out ∧
      out.bytes = pre ++ writtenDigits 10 false mid.length x.val ++ rest ∧
      ∃ stores, out.writes = before.writes ++ stores ∧
        ∀ i ∈ stores, pos.val ≤ i ∧ i < pos.val + mid.length := by
  induction fuel generalizing x before pre mid rest
  case zero => omega
  rename_i fuel ih
  have x0 := JuliaLean.Proofs.base.int.nonneg_of_unsigned hu x
  have hspan : (pre.length : Int) + mid.length + rest.length ≤ 9223372036854775807 := by
    simpa only [hbytes, List.length_append, Int.natCast_add] using hmax
  by_cases hstep : ((mid.length : Int) > 9 ∧ x.val > IntTy.max .u64)
  · let k := mid.length - 9
    let first := mid.take k
    let last := mid.drop k
    have hfirst : first.length = k := by simp [first, k]
    have hlast : last.length = 9 := by simp only [last, List.length_drop, k]; omega
    have hsplit : first ++ last = mid := List.take_append_drop _ _
    have h9 : first.length + 9 = mid.length := by omega
    have hwhole : before.bytes = (pre ++ first) ++ last ++ rest := by
      calc
        before.bytes = pre ++ (first ++ last) ++ rest := by rw [hsplit]; exact hbytes
        _ = _ := by simp only [List.append_assoc]
    let p := JuliaLean.base.int.lit .i64 (pos.val + mid.length - 9)
    have hp : p.val = pos.val + mid.length - 9 :=
      decimalLitVal _ (by omega) (by omega)
    have hpn : p.val = ((pre ++ first).length : Int) + 1 := by
      simp only [hp, hpos, List.length_append, Int.natCast_add]; omega
    obtain ⟨q, hdiv, hq⟩ := unsignedDivrem_eq x 1000000000 (by decide) hu
    let r := (x.val % 1000000000).toNat
    let tail := JuliaLean.base.int.lit .u32 r
    have hr := Int.emod_nonneg x.val (by decide : (1000000000 : Int) ≠ 0)
    have hrmax := Int.emod_lt_of_pos x.val (by decide : (0 : Int) < 1000000000)
    have htail : tail.val = x.val % 1000000000 := by
      change (JuliaLean.base.int.lit .u32 (r : Int)).val = _
      rw [JuliaLean.Proofs.base.int.lit_of_fits (show fits .u32 (r : Int) from by
        change (0 : Int) ≤ (r : Int) ∧ (r : Int) ≤ 4294967295
        dsimp [r]
        omega)]
      dsimp only [r]; omega
    obtain ⟨chunked, next, h9run, _, h9str, written, hwritten, h9within⟩ :=
      append_nine_frame tail rfl p before (pre ++ first) last rest hwhole hlast hpn hmax
    let suffix := writtenDigits 10 false 9 tail.val ++ rest
    have hchunk : chunked.bytes = pre ++ first ++ suffix := by
      simpa only [suffix, List.append_assoc] using h9str
    have hcmax : (chunked.bytes.length : Int) ≤ 9223372036854775807 := by
      simp only [hchunk, suffix, List.length_append, writtenDigits_length, Int.natCast_add]
      omega
    have hqx : q.val < (10 : Int) ^ first.length := by
      rw [hq, show ((1000000000 : Nat) : Int) = 1000000000 from rfl,
        Int.ediv_lt_iff_lt_mul (by decide : (0 : Int) < 1000000000),
        ← show (10 : Int) ^ 9 = 1000000000 from rfl, ← Int.pow_add, h9]
      exact hx
    have hf' : first.length / 9 + 1 ≤ fuel := by omega
    obtain ⟨out, hrun, hstr, more, hm, hmore⟩ :=
      ih q chunked pre first suffix hchunk hpos hcmax hqx hf'
    refine ⟨out, ?_, ?_, written ++ more, ?_, ?_⟩
    · have hstep' : fastDecimalStep pos ((mid.length : Int), x, before) =
          .ok ((first.length : Int), q, chunked) := by
        change (if (mid.length : Int) > 9 ∧ x.val > IntTy.max .u64 then _ else _) = _
        rw [if_pos hstep]
        simp only [hdiv, Bind.bind, Except.bind]
        change (appendNineDigits Subtype.val (appendCDigits Subtype.val unsignedDivrem) tail before p).bind _ = _
        rw [h9run]
        change Except.ok (ε := JlError) ((mid.length : Int) - 9, q, chunked) = _
        rw [show ((mid.length : Int) - 9) = first.length by omega]
      exact (fastDecimalRun_succ pos fuel _ _ hstep').trans hrun
    · rw [hstr, ← h9, written_decimal_split, hq]
      simp only [suffix, htail, show ((1000000000 : Nat) : Int) = 1000000000 from rfl,
        show (1000000000 : Int) = 10 ^ 9 from rfl, written_decimal_mod, List.append_assoc]
    · rw [hm, hwritten, List.append_assoc]
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · have h := h9within _ hi
        omega
      · have h := hmore _ hi
        omega
  · have hfit : fits .u64 x.val := by
      refine ⟨x0, ?_⟩
      by_cases hn : x.val ≤ IntTy.max .u64
      · exact hn
      · have hk : mid.length ≤ 9 := by omega
        have h := decimalPowMonotone hk
        have hc : (10 : Int) ^ 9 ≤ IntTy.max .u64 := by decide
        omega
    have hval : (JuliaLean.base.int.remT .u64 x).val = x.val := by
      rw [JuliaLean.Proofs.base.int.remT_val, wrapInt_of_inRange _ _ hfit]
    let len := JuliaLean.base.int.lit .i64 (mid.length : Int)
    have hlen : len.val = (mid.length : Int) := decimalLitVal _ (by omega) (by omega)
    obtain ⟨out, hrun, hstr, stores, hw, hs⟩ :=
      append_decimal_frame (JuliaLean.base.int.remT .u64 x) rfl len pos before pre mid rest hbytes hlen hpos hmax
    have hfixed : fastDecimalStep pos ((mid.length : Int), x, before) =
        .ok ((mid.length : Int), x, before) := if_neg hstep
    exact ⟨out, fastDecimalRun_fixed pos (fuel + 1) _ x before out _ hfixed hrun,
      by simpa only [hval] using hstr, stores, hw, by simpa only [hlen] using hs⟩

theorem appendFastSpec_proven : AppendFastSpec := by
  intro t x len pos before hu hlen hx hpos hspan hmax
  apply appendResult_of_frame _ _ _ _ _
    (JuliaLean.Proofs.base.int.nonneg_of_unsigned hu x) hlen hpos hspan hx
  intro pre mid rest hbytes hm hp
  have hn : len.val.toNat = mid.length := by rw [← hm, Int.toNat_natCast]
  obtain ⟨out, hrun, hstr, stores, hw, hs⟩ :=
    fast_decimal_frame x hu (mid.length / 9 + 1) pos before pre mid rest hbytes hp.symm hmax
      (by rwa [hn] at hx) (Nat.le_refl _)
  refine ⟨out, JuliaLean.base.int.add pos len, ?_, JuliaLean.Proofs.base.int.add_int_val pos len,
    hstr, stores, hw, by simpa only [hm] using hs⟩
  rw [fastDecimalRun_eq, hn, ← hm, hrun]
  rfl

end JuliaLean.Proofs.base.intfuncs.holdRestated
