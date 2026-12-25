import JuliaLean.Proofs.base.intfuncs.integer_printing
import JuliaLean.Proofs.base.intfuncs.RTierHelpers
import JuliaLean.Reasonable.Array

namespace JuliaLean.Proofs.base.intfuncs.DigitsRTierHelpers

open JuliaLean JuliaLean.base.intfuncs JuliaLean.Reasonable
open JuliaLean.ParsePrint.IntPrint (horner divremDigits negDigits pow2Digits)
open JuliaLean.Proofs.base.int

private theorem store_append {A : Type} (v : Vector A) (pre : List A) (x : A) (tail : List A)
    (h : v.values = pre ++ x :: tail) (d : A) :
    (vectorStore v (v.first + (pre.length : Int)) d).values = (pre ++ [d]) ++ tail := by
  have set_middle : (pre ++ x :: tail).set pre.length d = pre ++ d :: tail := by
    induction pre <;> simp_all [List.set]
  simp only [vectorStore, show v.first + (pre.length : Int) - v.first = pre.length by omega,
    Int.toNat_natCast, h, set_middle, List.append_assoc, List.singleton_append]

private def slots {A S : Type} (step : Nat → S → Jl (S × A)) (offset : Nat)
    (s : Vector A × S) (j : Nat) : Jl (Vector A × S) := do
  let (q, d) ← step (offset + j) s.2
  pure (vectorStore s.1 (s.1.first + (offset + j : Nat)) d, q)

private def rows (step : Nat → Int → Int × Int) (offset : Nat) : Nat → Int → List Int
  | 0, _ => []
  | k + 1, z => (step offset z).2 :: rows step (offset + 1) k (step offset z).1

private theorem fold_slots {A S : Type} (step : Nat → S → Jl (S × A))
    (math : Nat → Int → Int × Int) (sv : S → Int) (av : A → Int)
    (k : Nat) (v : Vector A) (s : S) (pre tail : List A)
    (hv : v.values = pre ++ tail) (hk : tail.length = k)
    (sound : ∀ j, pre.length ≤ j → j < pre.length + k → ∀ x q d,
      step j x = .ok (q, d) → (sv q, av d) = math j (sv x))
    (out : Vector A × S)
    (hrun : (List.range k).foldlM (slots step pre.length) (v, s) = .ok out) :
    out.1.first = v.first ∧ out.1.values.length = v.values.length ∧
      out.1.values.map av = pre.map av ++ rows math pre.length k (sv s) := by
  induction k generalizing v s pre tail out with
  | zero =>
    have ht := List.length_eq_zero_iff.mp hk
    subst tail
    change Except.ok (v, s) = .ok out at hrun
    cases hrun
    simp [hv, rows]
  | succ k ih =>
    cases tail with
    | nil => simp at hk
    | cons x tail =>
      cases hs : step pre.length s with
      | error e => simp [List.range_succ_eq_map, slots, hs, Bind.bind, Except.bind] at hrun
      | ok pair =>
        obtain ⟨q, d⟩ := pair
        let next := vectorStore v (v.first + (pre.length : Int)) d
        have hh : (sv q, av d) = math pre.length (sv s) := sound _ (by omega) (by omega) _ _ _ hs
        have hrun' : (List.range k).foldlM (slots step (pre ++ [d]).length) (next, q) = .ok out := by
          rw [List.range_succ_eq_map, List.foldlM_cons] at hrun
          simp only [slots, Nat.add_zero, hs, Bind.bind, Except.bind, Pure.pure, Except.pure,
            List.foldlM_map, Function.comp_def] at hrun
          simp only [List.length_append, List.length_singleton]
          unfold slots
          simpa only [next, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1,
            Bind.bind, Except.bind, Pure.pure, Except.pure] using hrun
        have hp : (pre ++ [d]).length = pre.length + 1 := by simp
        obtain ⟨hf, hl, hm⟩ := ih next q (pre ++ [d]) tail (store_append v pre x tail hv d)
          (by simpa using hk) (fun j hj hj' x q d hh => sound j (by omega) (by omega) x q d hh) out hrun'
        refine ⟨hf, hl.trans (by simp [next, vectorStore]), ?_⟩
        have hq := congrArg Prod.fst hh
        have hd := congrArg Prod.snd hh
        simpa [List.map_append, rows, ← hq, ← hd, List.append_assoc] using hm

private theorem rows_div (b : Int) (j k : Nat) (n : Int) :
    rows (fun _ z => (z.tdiv b, z.tmod b)) j k n = divremDigits b k n := by
  induction k generalizing j n <;> simp [rows, divremDigits, *]

private theorem rows_neg (b : Int) (j k : Nat) (n : Int) :
    rows (fun _ z => (-(z / (-b)), z % (-b))) j k n = negDigits b k n := by
  induction k generalizing j n with
  | zero => rfl
  | succ k ih =>
    change n % (-b) :: rows _ (j + 1) k (-(n / (-b))) =
      n % (-b) :: negDigits b k (-(n / (-b)))
    rw [ih]

private theorem rows_indices (f : Nat → Int) (j k : Nat) :
    rows (fun i (_ : Int) => (0, f i)) j k 0 = (List.range k).map (fun i => f (j + i)) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp [rows, ih, List.range_succ_eq_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

private theorem direct_slots {A : Type} (f : Nat → Jl A) (js : List Nat) (v : Vector A) :
    js.foldlM (slots (fun j (_ : Int) => (f j).map (fun d => ((0 : Int), d))) 0) (v, 0) =
      (js.foldlM (fun a j => do let d ← f j; pure (vectorStore a (a.first + j) d)) v).map
        (fun a => (a, 0)) := by
  induction js generalizing v with
  | nil => rfl
  | cons j js ih =>
    cases h : f j with
    | error e => simp [List.foldlM_cons, slots, h, Bind.bind, Except.bind, Except.map]
    | ok d => simpa [List.foldlM_cons, slots, h, Bind.bind, Except.bind, Pure.pure, Except.pure,
        Except.map] using ih (vectorStore v (v.first + j) d)

private theorem bind_slots {A S Q : Type} (f : S → Jl (Q × Int)) (convert : Int → Jl A)
    (next : Q → S) (offset : Nat) (s : Vector A × S) (j : Nat) :
    slots (fun _ x => do let (q, d) ← f x; let d ← convert d; pure (next q, d)) offset s j =
      (do let (q, d) ← f s.2
          let d ← convert d
          pure (vectorStore s.1 (s.1.first + (offset + j : Nat)) d, next q)) := by
  cases hf : f s.2 with
  | error e => simp [slots, hf, Bind.bind, Except.bind]
  | ok p =>
    obtain ⟨q, d⟩ := p
    cases hc : convert d <;> simp [slots, hf, hc, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem projection {A S : Type} (r : Jl (Vector A × S)) (v : Vector A)
    (h : (do let (a, _) ← r; pure a) = .ok v) : ∃ s, r = .ok (v, s) := by
  cases r with
  | error e => cases h
  | ok p => exact ⟨p.2, congrArg Except.ok (Prod.ext (Except.ok.inj h) rfl)⟩

/-- The fill branches preserve the axis and implement the mathematical digit recursions
whenever their primitive operations give the indicated values. -/
theorem fill_values {N B S A : Type} (nv : N → Int) (bo : IntegerOps B)
    (hasMax : Bool) (elementMax : Int) (isBits : Bool) (toInt : B → Jl JInt64)
    (tz : JInt64 → Nat) (mask : N → Nat → Int → Int)
    (divrem fld : N → B → Jl (N × Int)) (signed : N → S) (neg : S → S)
    (fldRest : S → B → Jl (S × Int)) (convert : Int → Jl A) (av : A → Int) (sv : S → Int)
    (n : N) (base : B) (v out : Vector A)
    (valid : ¬ bo.value (bo.abs base) < 2 → bo.value base ≠ 0)
    (co : ∀ d a, convert d = .ok a → av a = d)
    (trunc : 0 < bo.value base → ∀ x q d, divrem x base = .ok (q, d) →
      (nv q, d) = ((nv x).tdiv (bo.value base), (nv x).tmod (bo.value base)))
    (floor : ¬ bo.value (bo.abs base) < 2 → bo.value base < 0 → ∀ q d, fld n (bo.neg base) = .ok (q, d) →
      (sv (neg (signed q)), d) = (-(nv n / (-bo.value base)), nv n % (-bo.value base)))
    (floorRest : ¬ bo.value (bo.abs base) < 2 → bo.value base < 0 → ∀ x q d, fldRest x (bo.neg base) = .ok (q, d) →
      (sv (neg q), d) = (-(sv x / (-bo.value base)), sv x % (-bo.value base)))
    (fast : (ispow2_Integer bo.value bo.countOnes base && decide (nv n ≥ 0) && isBits &&
        decide (bo.value base ≤ IntTy.max .i64)) = true →
      ∀ b, toInt base = .ok b → ∃ e : Nat, 0 ≤ nv n ∧ bo.value base = 2 ^ e ∧
        ∀ j < v.values.length, mask n (tz b * j) (b.val - 1) = nv n / (2 : Int) ^ (e * j) % 2 ^ e)
    (run : digitsBang nv bo hasMax elementMax isBits toInt tz mask divrem fld signed neg
      fldRest convert v n base = .ok out) :
    out.first = v.first ∧ out.values.length = v.values.length ∧
      out.values.map av = if 0 < bo.value base then divremDigits (bo.value base) v.values.length (nv n)
        else negDigits (bo.value base) v.values.length (nv n) := by
  unfold digitsBang at run
  split at run
  · cases run
  rename_i hab
  split at run
  · cases run
  split at run
  · rename_i he
    have hnil := List.isEmpty_iff.mp he
    cases run
    simp [hnil, divremDigits, negDigits]
  rename_i he
  have hposlen : 0 < v.values.length := List.length_pos_iff.mpr (fun h => he (List.isEmpty_iff.mpr h))
  split at run
  · rename_i hp
    rw [if_pos hp]
    split at run
    · rename_i hf
      cases hb : toInt base with
      | error e => simp [hb, Bind.bind, Except.bind] at run
      | ok b =>
        obtain ⟨e, hn, hbase, had⟩ := fast hf b hb
        let f := fun j => convert (mask n (tz b * j) (b.val - 1))
        have hh : (List.range v.values.length).foldlM
            (fun a j => do let d ← f j; pure (vectorStore a (a.first + j) d)) v = .ok out := by
          simpa only [hb, Bind.bind, Except.bind, f] using run
        have hr := direct_slots f (List.range v.values.length) v
        rw [hh] at hr
        have hg := fold_slots (fun j (_ : Int) => (f j).map (fun d => ((0 : Int), d)))
          (fun j _ => (0, nv n / (2 : Int) ^ (e * j) % 2 ^ e)) id av
          v.values.length v 0 [] v.values (by simp) rfl ?_ (out, 0) hr
        · simp only [id_eq, List.length_nil, List.map_nil, List.nil_append, Prod.fst] at hg
          rw [rows_indices] at hg
          simpa only [Nat.zero_add, hbase, ← JuliaLean.ParsePrint.IntPrint.pow2Digits_eq e _ _ hn,
            pow2Digits] using hg
        · intro j _ hj x q d hjd
          cases hc : f j with
          | error err => simp [hc, Except.map] at hjd
          | ok a =>
            simp only [hc, Except.map, Except.ok.injEq, Prod.mk.injEq] at hjd
            rcases hjd with ⟨rfl, rfl⟩
            exact Prod.ext rfl ((co _ _ hc).trans (had _ (by simpa using hj)))
    · let step : Nat → N → Jl (N × A) := fun _ x => do
        let (q, d) ← divrem x base
        let d ← convert d
        pure (q, d)
      have hr : (do let (a, _) ← (List.range v.values.length).foldlM (slots step 0) (v, n); pure a) = .ok out := by
        have eq : slots step 0 = (fun s j => do
            let (q, d) ← divrem s.2 base
            let d ← convert d
            pure (vectorStore s.1 (s.1.first + j) d, q)) := by
          funext s j
          simpa only [step, Nat.zero_add, id_eq] using
            bind_slots (fun x => divrem x base) convert id 0 s j
        rwa [eq]
      obtain ⟨q, hq⟩ := projection _ out hr
      have hs : ∀ j x q d, step j x = .ok (q, d) →
          (nv q, av d) = ((nv x).tdiv (bo.value base), (nv x).tmod (bo.value base)) := by
        intro j x q a h
        cases hd : divrem x base with
        | error err => simp [step, hd, Bind.bind, Except.bind] at h
        | ok pair =>
          obtain ⟨q', d⟩ := pair
          cases hc : convert d with
          | error err => simp [step, hd, hc, Bind.bind, Except.bind] at h
          | ok a' =>
            simp only [step, hd, hc, Bind.bind, Except.bind, Pure.pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            rw [co _ _ hc]
            exact trunc hp _ _ _ hd
      simpa only [List.length_nil, List.map_nil, List.nil_append, rows_div] using
        fold_slots step (fun _ z => (z.tdiv (bo.value base), z.tmod (bo.value base))) nv av
          v.values.length v n [] v.values (by simp) rfl (fun j _ _ => hs j) (out, q) hq
  · rename_i hp
    have hb : bo.value base < 0 := by have := valid hab; omega
    rw [if_neg hp]
    cases hv : v.values with
    | nil => simp [hv] at hposlen
    | cons x tail =>
      cases hf : fld n (bo.neg base) with
      | error err => simp [hf, Bind.bind, Except.bind] at run
      | ok pair =>
        obtain ⟨q, d⟩ := pair
        cases hc : convert d with
        | error err => simp [hf, hc, Bind.bind, Except.bind] at run
        | ok first =>
          let w := vectorStore v v.first first
          have hw : w.values = [first] ++ tail := by simp [w, vectorStore, hv]
          have hlen : w.values.length - 1 = tail.length := by simp [hw]
          let step : Nat → S → Jl (S × A) := fun _ x => do
            let (q, d) ← fldRest x (bo.neg base)
            let d ← convert d
            pure (neg q, d)
          have eq : slots step 1 = (fun s j => do
              let (q, d) ← fldRest s.2 (bo.neg base)
              let d ← convert d
              pure (vectorStore s.1 (s.1.first + ((j : Int) + 1)) d, neg q)) := by
            funext s j
            simpa only [step, Nat.add_comm 1, Int.natCast_add, Int.natCast_one] using
              bind_slots (fun x => fldRest x (bo.neg base)) convert neg 1 s j
          have hr : (do
              let (a, _) ← (List.range tail.length).foldlM (slots step 1) (w, neg (signed q))
              pure a) = .ok out := by
            rw [eq]
            simpa only [hf, hc, Bind.bind, Except.bind, w, hlen] using run
          obtain ⟨q', hq'⟩ := projection _ out hr
          have hs : ∀ j x q d, step j x = .ok (q, d) →
              (sv q, av d) = (-(sv x / (-bo.value base)), sv x % (-bo.value base)) := by
            intro j x q a h
            cases hd : fldRest x (bo.neg base) with
            | error err => simp [step, hd, Bind.bind, Except.bind] at h
            | ok pair =>
              obtain ⟨qq, d⟩ := pair
              cases hh : convert d with
              | error err => simp [step, hd, hh, Bind.bind, Except.bind] at h
              | ok aa =>
                simp only [step, hd, hh, Bind.bind, Except.bind, Pure.pure, Except.pure,
                  Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                rw [co _ _ hh]
                exact floorRest hab hb _ _ _ hd
          obtain ⟨hfirst, hlength, hvalues⟩ :=
            fold_slots step (fun _ z => (-(z / (-bo.value base)), z % (-bo.value base))) sv av
              tail.length w (neg (signed q)) [first] tail hw rfl (fun j _ _ => hs j) (out, q') hq'
          have hh := floor hab hb q d hf
          have hq : sv (neg (signed q)) = -(nv n / (-bo.value base)) := congrArg Prod.fst hh
          have hd : av first = nv n % (-bo.value base) := (co _ _ hc).trans (congrArg Prod.snd hh)
          exact ⟨hfirst, hlength.trans (by simp [w, vectorStore, hv]),
            by simpa only [rows_neg, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
              hd, hq, hv, List.length_cons, negDigits] using hvalues⟩

open JuliaLean.base.int (lit abs neg band shr_Int cttz_int)

theorem abs_radix {b : IntTy} (x : JInt b)
    (h : ¬ (abs x).val < 2) : (abs x).val = (x.val.natAbs : Int) := by
  rw [abs_val, if_neg]
  intro he
  exact h (by
    rw [abs_val, if_pos he]
    cases b <;> decide)

theorem neg_radix {b : IntTy} (x : JInt b)
    (h : ¬ (abs x).val < 2) (hn : x.val < 0) : (neg x).val = -x.val := by
  have he : (abs x).val = -x.val := by rw [abs_radix x h]; omega
  have hb := (abs x).property
  rw [he] at hb
  change (JuliaLean.base.int.neg_int x).val = _
  rw [neg_int_val, wrapInt_of_inRange _ _ hb]

theorem convert_exact {t : IntTy} {z : Int} {x : JInt t} {name : String}
    (h : JInt.convert name t z = .ok x) : x.val = z := by
  unfold JInt.convert at h
  split at h
  · exact (congrArg Subtype.val (Except.ok.inj h)).symm
  · cases h

theorem convert_ok {t : IntTy} (name : String) (z : Int) (hz : fits t z) :
    JInt.convert name t z = .ok (lit t z) := by
  rw [JInt.convert, dif_pos (show t.min ≤ z ∧ z ≤ t.max from hz)]
  exact congrArg Except.ok (Subtype.ext (lit_of_fits hz).symm)

theorem floor_bounds {t : IntTy} (x : JInt t) (b : Int) (hb : 2 ≤ b) :
    fits t (x.val / b) ∧ fits t.toSigned (x.val / b) := by
  have h₀ : (0 ≤ x.val → 0 ≤ x.val / b ∧ x.val / b ≤ x.val) ∧
      (x.val < 0 → x.val ≤ x.val / b ∧ x.val / b ≤ 0) :=
    ⟨fun hn => ⟨Int.ediv_nonneg hn (by omega), Int.ediv_le_self b hn⟩,
      fun hn => ⟨Int.self_le_ediv_of_nonpos_of_nonneg (by omega) (by omega),
        Int.ediv_nonpos_of_nonpos_of_neg (by omega) (by omega)⟩⟩
  have ht := fits_between x h₀
  refine ⟨ht, ?_⟩
  cases hs : t.signed
  · have hq := (h₀.1 (nonneg_of_unsigned hs x)).1
    have h := Int.le_trans (Int.mul_le_mul_of_nonneg_left hb hq) (Int.ediv_mul_le x.val (by omega))
    have hx := x.property.2
    cases t <;> simp_all [fits, IntTy.signed, IntTy.min, IntTy.max, IntTy.bits, IntTy.toSigned] <;> omega
  · have ht' : t.toSigned = t := by cases t <;> simp_all [IntTy.signed, IntTy.toSigned]
    simpa only [ht'] using ht

private theorem mask_value {t : IntTy} (x : JInt t) (hx : 0 ≤ x.val) (e : Nat) :
    (band x (lit t ((2 : Int) ^ e - 1))).val = x.val % (2 : Int) ^ e := by
  let p : Nat := 2 ^ t.bits
  let m : Nat := 2 ^ e - 1
  have hm : (m : Int) = (2 : Int) ^ e - 1 := by
    dsimp only [m]
    rw [Int.natCast_sub (show 1 ≤ (2 : Nat) ^ e from Nat.one_le_two_pow), Int.natCast_pow]
    rfl
  have hpat : pattern (lit t ((2 : Int) ^ e - 1)) = m % p := by
    rw [pattern_of_cong _ _ rfl, ← hm]
    change ((m : Int) % (p : Int)).toNat = _
    rw [Int.toNat_emod (show 0 ≤ (m : Int) from Int.natCast_nonneg _)
      (show 0 ≤ (p : Int) from Int.natCast_nonneg _), Int.toNat_natCast, Int.toNat_natCast]
  have hlt : x.val.toNat < p := by simpa only [pattern_of_nonneg x hx] using pattern_lt x
  have hAnd : x.val.toNat &&& m % p = x.val.toNat % 2 ^ e := by
    calc
      x.val.toNat &&& m % p = x.val.toNat % p &&& m % p := by rw [Nat.mod_eq_of_lt hlt]
      _ = (x.val.toNat &&& m) % p :=
        (Nat.and_mod_two_pow (a := x.val.toNat) (b := m) (n := t.bits)).symm
      _ = (x.val.toNat % 2 ^ e) % p := by
        rw [show m = 2 ^ e - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      _ = x.val.toNat % 2 ^ e := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) hlt)
  have hv : (pattern (band x (lit t ((2 : Int) ^ e - 1))) : Int) =
      x.val % (2 : Int) ^ e := by
    rw [pattern_band, hpat, pattern_of_nonneg x hx, hAnd, Int.natCast_emod,
      Int.toNat_of_nonneg hx, Int.natCast_pow]
    rfl
  rw [val_eq_wrap_pattern, hv]
  apply wrapInt_of_inRange
  have hx' := x.property
  have hlo := Int.emod_nonneg x.val (Int.ne_of_gt (Int.pow_pos (by decide) : 0 < (2 : Int) ^ e))
  have hhi := Nat.mod_le x.val.toNat (2 ^ e)
  have hc : ((x.val.toNat % ((2 : Nat) ^ e) : Nat) : Int) = x.val % (2 : Int) ^ e := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hx, Int.natCast_pow]
    rfl
  have hmn : t.min ≤ 0 := by cases t <;> decide
  omega

theorem shift_mask {t : IntTy} (x : JInt t) (hx : 0 ≤ x.val) (e j : Nat)
    (he : e < 64) (hj : j ≤ 2 ^ 34) :
    (band (shr_Int x (lit .i64 (e * j : Nat))) (lit t ((2 : Int) ^ e - 1))).val =
      x.val / (2 : Int) ^ (e * j) % 2 ^ e := by
  have hp : e * j ≤ 64 * 2 ^ 34 := Nat.mul_le_mul (Nat.le_of_lt he) hj
  have hl : (lit .i64 (e * j : Nat)).val = (e * j : Nat) := by
    apply lit_of_fits
    change -9223372036854775808 ≤ ((e * j : Nat) : Int) ∧
      ((e * j : Nat) : Int) ≤ 9223372036854775807
    omega
  have hs := (shiftIntCount_proven t x (lit .i64 (e * j : Nat))).1
  rw [hl, ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast] at hs
  rw [mask_value _ (by rw [hs]; exact Int.ediv_nonneg hx (Int.pow_nonneg (by decide))) e, hs]

abbrev PowerRadix : Prop :=
  ∀ {b : IntTy} (base : JInt b), 1 < base.val → fits .i64 base.val → ispow2Bits base = true →
    ∃ e : Nat, base.val = (2 : Int) ^ e ∧
      (cttz_int (lit .i64 base.val)).val.toNat = e ∧ e < 64

theorem native_values (power : PowerRadix)
    {t b e : IntTy} (n : JInt t) (base : JInt b) (v out : Vector (JInt e))
    (hlen : v.values.length ≤ 2 ^ 34) (run : digitsBangBits v n base = .ok out) :
    out.first = v.first ∧ out.values.length = v.values.length ∧
      out.values.map Subtype.val = if 0 < base.val then divremDigits base.val v.values.length n.val
        else negDigits base.val v.values.length n.val := by
  unfold digitsBangBits at run
  apply fill_values _ _ _ _ _ _ _ _ _ _ _ _ _ _ Subtype.val id n base v out
    (run := run)
  · intro h hz
    change ¬ (abs base).val < 2 at h
    change base.val = 0 at hz
    exact h (by rw [abs_radix base h, hz]; decide)
  · intro d x h
    exact convert_exact h
  · intro hp x q d h
    change 0 < base.val at hp
    simp only [show base.val ≠ 0 by omega, ite_false, Pure.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact Prod.ext (lit_of_fits (fits_between x (tdiv_between x.val base.val hp))) rfl
  · intro hab hb q d h
    change ¬ (abs base).val < 2 at hab
    change base.val < 0 at hb
    have hn := neg_radix base hab hb
    have hrad := abs_radix base hab
    have hbound : 2 ≤ -base.val := by omega
    change (if (neg base).val = 0 then Except.error JlError.divideError else
      Except.ok (lit t (n.val / (neg base).val), n.val % (neg base).val)) = .ok (q, d) at h
    simp only [hn, show -base.val ≠ 0 by omega, ite_false, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨ht, hS⟩ := floor_bounds n (-base.val) hbound
    simp only [id, signed_val, lit_of_fits ht, wrapInt_of_inRange _ _ hS]
    rfl
  · intro hab hb x q d h
    change base.val < 0 at hb
    have hn := neg_radix base hab hb
    change (if (neg base).val = 0 then Except.error JlError.divideError else
      Except.ok (x / (neg base).val, x % (neg base).val)) = .ok (q, d) at h
    simp only [hn, show -base.val ≠ 0 by omega, ite_false, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  · intro h k hk
    change (ispow2Bits base && decide (0 ≤ n.val) && true &&
      decide (base.val ≤ IntTy.max .i64)) = true at h
    simp only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have hkval : k.val = base.val := convert_exact hk
    have hkfit : fits .i64 base.val := hkval ▸ k.property
    have heq : k = lit .i64 base.val := Subtype.ext (hkval.trans (lit_of_fits hkfit).symm)
    have hp2 : 1 < base.val := by
      have hh := h.1.1
      simp only [ispow2Bits, ispow2_Integer, Bool.and_eq_true, decide_eq_true_eq] at hh
      have hn := hh.1
      have hdom : ¬ (abs base).val < 2 := by
        unfold digitsBang at run
        by_cases hdom : (abs base).val < 2
        · simp only [bitsOps, bitOps, hdom, ite_true] at run
          cases run
        · exact hdom
      have hval := abs_radix base hdom
      omega
    obtain ⟨z, hz, htz, hbound⟩ := power base hp2 hkfit h.1.1
    refine ⟨z, h.1.2, hz, fun j hj => ?_⟩
    change (band (shr_Int n (lit .i64 (((cttz_int k).val.toNat * j : Nat) : Int)))
      (lit t (k.val - 1))).val = _
    rw [show (cttz_int k).val.toNat = z by rwa [heq], hkval, hz]
    exact shift_mask n h.1.2 z j hbound (by omega)

def digitRange (n b : Int) (ds : List Int) : Prop :=
  ∀ d ∈ ds, d.natAbs < b.natAbs ∧ (b < 0 → 0 ≤ d) ∧ (b > 0 → (n < 0 → d ≤ 0) ∧ (0 ≤ n → 0 ≤ d))

private theorem trunc_range (b : Int) (hb : 0 < b) (k : Nat) (n : Int) :
    digitRange n b (divremDigits b k n) := by
  induction k generalizing n with
  | zero => simp [digitRange, divremDigits]
  | succ k ih =>
    intro d hd
    simp only [divremDigits, List.mem_cons] at hd
    have ht := tdiv_between n b hb
    have hrem := tmod_between n b
    rcases hd with rfl | hd
    · exact ⟨by rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by omega), fun h => by omega,
        fun _ => ⟨fun h => (hrem.2 h).2, fun h => (hrem.1 h).1⟩⟩
    · obtain ⟨hr, _, hs⟩ := ih (n.tdiv b) d hd
      refine ⟨hr, fun h => by omega, fun _ => ⟨?_, fun h => (hs hb).2 ((ht.1 h).1)⟩⟩
      intro h
      by_cases hq : n.tdiv b < 0
      · exact (hs hb).1 hq
      · have hz : n.tdiv b = 0 := by have := (ht.2 h).2; omega
        have hzeros (l : Nat) : divremDigits b l 0 = List.replicate l 0 := by
          induction l <;> simp_all [divremDigits, List.replicate_succ]
        rw [hz, hzeros] at hd
        simp [List.eq_of_mem_replicate hd]

theorem lowOrder (n b : Int) (k : Nat) (hb : b ≠ 0)
    (ds : List Int) (hds : ds = if 0 < b then divremDigits b k n else negDigits b k n) :
    (∃ q : Int, horner b ds + b ^ k * q = n) ∧ digitRange n b ds := by
  subst ds
  split
  · rename_i hp
    obtain ⟨q, he, _, _⟩ := JuliaLean.ParsePrint.IntPrint.divremDigits_inv b hp k n
    exact ⟨⟨q, he⟩, trunc_range b hp k n⟩
  · rename_i hp
    have hn : b < 0 := by omega
    obtain ⟨q, he, _, hr⟩ := JuliaLean.ParsePrint.IntPrint.negDigits_inv b hn k n
    refine ⟨⟨q, he⟩, fun d hi => ?_⟩
    obtain ⟨h₀, h₁⟩ := hr d hi
    exact ⟨by omega, fun _ => h₀, fun h => by omega⟩

def bigFill (v : Vector Int) (n b : Int) : Jl (Vector Int) :=
  digitsBang id bigOps false 0 false (JInt.convert IntTy.i64.name .i64)
    (fun x => (cttz_int x).val.toNat) (fun _ _ _ => 0)
    (fun x b => if b = 0 then .error .divideError else pure (x.tdiv b, x.tmod b))
    (fun x b => if b = 0 then .error .divideError else pure (x / b, x % b))
    id Int.neg (fun x b => if b = 0 then .error .divideError else pure (x / b, x % b))
    pure v n b

theorem big_values (n b : Int) (v out : Vector Int) (run : bigFill v n b = .ok out) :
    out.first = v.first ∧ out.values.length = v.values.length ∧
      out.values = if 0 < b then divremDigits b v.values.length n else negDigits b v.values.length n := by
  unfold bigFill at run
  have valid : ¬ (bigOps.value (bigOps.abs b) < 2) → bigOps.value b ≠ 0 := by
    change ¬ (b.natAbs : Int) < 2 → b ≠ 0
    omega
  have h := fill_values _ _ _ _ _ _ _ _ _ _ _ _ _ _ id id n b v out valid
    (run := run)
  have hh := h
    (fun _ _ he => (Except.ok.inj he).symm)
    (by
      intro hp x q d he
      change 0 < b at hp
      simp only [show b ≠ 0 by omega, ite_false, Pure.pure, Except.pure, Except.ok.injEq] at he
      cases he
      rfl)
    (by
      intro _ hb q d he
      change b < 0 at hb
      change (if -b = 0 then Except.error JlError.divideError else Except.ok (n / (-b), n % (-b))) =
        .ok (q, d) at he
      simp only [show -b ≠ 0 by omega, ite_false, Except.ok.injEq] at he
      cases he
      rfl)
    (by
      intro _ hb x q d he
      change b < 0 at hb
      change (if -b = 0 then Except.error JlError.divideError else Except.ok (x / (-b), x % (-b))) =
        .ok (q, d) at he
      simp only [show -b ≠ 0 by omega, ite_false, Except.ok.injEq] at he
      cases he
      rfl)
    (by simp)
  refine ⟨hh.1, hh.2.1, ?_⟩
  have hvals := hh.2.2
  rw [List.map_id] at hvals
  change out.values = (if 0 < b then divremDigits b v.values.length n
    else negDigits b v.values.length n) at hvals
  exact hvals

theorem nonzero_radix_native {t b e : IntTy} (n : JInt t) (base : JInt b)
    (v out : Vector (JInt e)) (run : digitsBangBits v n base = .ok out) : base.val ≠ 0 := by
  intro hz
  have ha : (abs base).val = 0 := by
    rw [abs_val]
    split
    · rename_i h
      omega
    · simp [hz]
  simp only [digitsBangBits, digitsBang, bitsOps, bitOps, ha, show (0 : Int) < 2 by decide, ite_true] at run
  cases run

theorem nonzero_radix_big (n b : Int) (v out : Vector Int)
    (run : bigFill v n b = .ok out) : b ≠ 0 := by
  intro he
  subst b
  simp [bigFill, digitsBang, bigOps] at run

private theorem fold_total {A B : Type} (f : A → B → Jl A) (P : A → Prop) (xs : List B)
    (h : ∀ a x, P a → x ∈ xs → ∃ out, f a x = .ok out ∧ P out)
    (a : A) (ha : P a) : ∃ out, xs.foldlM f a = .ok out := by
  induction xs generalizing a with
  | nil => exact ⟨a, rfl⟩
  | cons x xs ih =>
    obtain ⟨mid, hm, hmid⟩ := h a x ha (by simp)
    obtain ⟨out, ho⟩ := ih (fun a y ha hy => h a y ha (by simp [hy])) mid hmid
    exact ⟨out, by simpa only [List.foldlM_cons, Bind.bind, Except.bind, hm] using ho⟩

/-- Conditions for a successful fill, separated by the actual dispatch branches. -/
theorem fill_total {N B S A : Type} (nv : N → Int) (bo : IntegerOps B)
    (hasMax : Bool) (elementMax : Int) (isBits : Bool) (toInt : B → Jl JInt64)
    (tz : JInt64 → Nat) (mask : N → Nat → Int → Int)
    (divrem fld : N → B → Jl (N × Int)) (signed : N → S) (neg : S → S)
    (fldRest : S → B → Jl (S × Int)) (convert : Int → Jl A)
    (n : N) (base : B) (v : Vector A)
    (valid : ¬ bo.value (bo.abs base) < 2)
    (maxOK : (hasMax && decide (bo.value (bo.sub (bo.abs base) (bo.ofInt 1)) > elementMax)) = false)
    (P : N → Prop) (hn : P n)
    (trunc : 0 < bo.value base → ∀ x, P x → ∃ q d a,
      divrem x base = .ok (q, d) ∧ convert d = .ok a ∧ P q)
    (floor : ¬ 0 < bo.value base → ∃ q d a, fld n (bo.neg base) = .ok (q, d) ∧ convert d = .ok a)
    (floorRest : ¬ 0 < bo.value base → ∀ x, ∃ q d a,
      fldRest x (bo.neg base) = .ok (q, d) ∧ convert d = .ok a)
    (fast : (ispow2_Integer bo.value bo.countOnes base && decide (nv n ≥ 0) && isBits &&
        decide (bo.value base ≤ IntTy.max .i64)) = true →
      ∃ b, toInt base = .ok b ∧ ∀ j < v.values.length, ∃ a,
        convert (mask n (tz b * j) (b.val - 1)) = .ok a) :
    ∃ out, digitsBang nv bo hasMax elementMax isBits toInt tz mask divrem fld signed neg
      fldRest convert v n base = .ok out := by
  unfold digitsBang
  simp only [valid, maxOK, Bool.false_eq_true, ite_false]
  split
  · exact ⟨v, rfl⟩
  split
  · rename_i hp
    split
    · rename_i hf
      obtain ⟨b, hb, hm⟩ := fast hf
      simp only [hb, Bind.bind, Except.bind]
      apply fold_total _ (fun _ => True) _ ?_ v trivial
      intro a j _ hj
      obtain ⟨d, hd⟩ := hm j (List.mem_range.mp hj)
      exact ⟨vectorStore a (a.first + j) d,
        by simp only [hd, Bind.bind, Except.bind, Pure.pure, Except.pure], trivial⟩
    · let f := fun (s : Vector A × N) (j : Nat) => do
        let (q, d) ← divrem s.2 base
        let a ← convert d
        pure (vectorStore s.1 (s.1.first + j) a, q)
      obtain ⟨out, ho⟩ := fold_total f (fun s => P s.2) (List.range v.values.length)
        (fun s j hs _ => by
          obtain ⟨q, d, a, hq, ha, hP⟩ := trunc hp s.2 hs
          exact ⟨(vectorStore s.1 (s.1.first + j) a, q),
            by simp only [f, hq, ha, Bind.bind, Except.bind, Pure.pure, Except.pure], hP⟩)
        (v, n) hn
      refine ⟨out.1, ?_⟩
      change (do let p ← (List.range v.values.length).foldlM f (v, n); pure p.1) = .ok out.1
      rw [ho]
      rfl
  · rename_i hp
    obtain ⟨q, d, a, hq, ha⟩ := floor hp
    simp only [hq, ha, Bind.bind, Except.bind]
    let w := vectorStore v v.first a
    let f := fun (s : Vector A × S) (j : Nat) => do
      let (q, d) ← fldRest s.2 (bo.neg base)
      let a ← convert d
      pure (vectorStore s.1 (s.1.first + ((j : Int) + 1)) a, neg q)
    obtain ⟨out, ho⟩ := fold_total f (fun _ => True) (List.range (w.values.length - 1))
      (fun s j _ _ => by
        obtain ⟨q, d, a, hq, ha⟩ := floorRest hp s.2
        exact ⟨(vectorStore s.1 (s.1.first + ((j : Int) + 1)) a, neg q),
          by simp only [f, hq, ha, Bind.bind, Except.bind, Pure.pure, Except.pure], trivial⟩)
      (w, neg (signed q)) trivial
    refine ⟨out.1, ?_⟩
    change (do let p ← (List.range (w.values.length - 1)).foldlM f (w, neg (signed q)); pure p.1) = .ok out.1
    rw [ho]
    rfl

theorem fitted_trunc_digit {e : IntTy} (n b : Int) (hb : 0 < b)
    (hem : b - 1 ≤ e.max) (he : n < 0 → e.signed = true) : fits e (n.tmod b) := by
  have hu := Int.tmod_lt_of_pos n hb
  have hl := Int.lt_tmod_of_pos n hb
  have hm : e.min ≤ 0 := by cases e <;> decide
  have hs : e.signed = true → e.min ≤ -e.max := by cases e <;> decide
  have hr := tmod_between n b
  change e.min ≤ n.tmod b ∧ n.tmod b ≤ e.max
  by_cases h : n < 0
  · have := hs (he h)
    omega
  · have := (hr.1 (by omega)).1
    omega

theorem fitted_floor_digit {e : IntTy} (n b : Int) (hb : 0 < b) (he : b - 1 ≤ e.max) :
    fits e (n % b) := by
  have hu := Int.emod_lt_of_pos n hb
  have hl := Int.emod_nonneg n (by omega : b ≠ 0)
  have hm : e.min ≤ 0 := by cases e <;> decide
  change e.min ≤ n % b ∧ n % b ≤ e.max
  omega

theorem domain_guard {b : IntTy} (base : JInt b) (hb : 2 ≤ base.val.natAbs)
    (hne : ¬ (b.signed = true ∧ base.val = b.min)) : ¬ (abs base).val < 2 := by
  rw [abs_val, if_neg hne]
  omega

theorem element_guard {b e : IntTy} (base : JInt b) (hb : ¬ (abs base).val < 2)
    (he : (base.val.natAbs : Int) - 1 ≤ e.max) :
    (hasTypeMax true true && decide ((bitsOps b).value
      ((bitsOps b).sub ((bitsOps b).abs base) ((bitsOps b).ofInt 1)) > e.max)) = false := by
  have hval := abs_radix base hb
  have hone : (lit b 1).val = 1 := by cases b <;> decide
  have hmin : b.min ≤ 0 := by cases b <;> decide
  have hmax := (abs base).property.2
  have hf : fits b ((base.val.natAbs : Int) - 1) := by
    change b.min ≤ _ ∧ _ ≤ b.max
    omega
  change (true && decide ((JuliaLean.base.int.sub_int (abs base) (lit b 1)).val > e.max)) = false
  rw [sub_int_val, hval, hone, wrapInt_of_inRange _ _ hf]
  simp [show ¬ e.max < (base.val.natAbs : Int) - 1 by omega]

theorem native_total (power : PowerRadix)
    {t b e : IntTy} (n : JInt t) (base : JInt b) (v : Vector (JInt e))
    (hlen : v.values.length ≤ 2 ^ 34) (hb : 2 ≤ base.val.natAbs)
    (hne : ¬ (b.signed = true ∧ base.val = b.min))
    (he : (base.val.natAbs : Int) - 1 ≤ e.max)
    (hes : 0 < base.val → n.val < 0 → e.signed = true) :
    ∃ out, digitsBangBits v n base = .ok out := by
  have hdom := domain_guard base hb hne
  unfold digitsBangBits
  apply fill_total _ _ _ _ _ _ _ _ _ _ _ _ _ _ n base v hdom (element_guard base hdom he)
    (fun x : JInt t => x.val < 0 → n.val < 0) (fun h => h)
  · intro hp x hx
    change 0 < base.val at hp
    have hc := fitted_trunc_digit (e := e) x.val base.val hp (by omega) (fun h => hes hp (hx h))
    let q := lit t (x.val.tdiv base.val)
    have hq : q.val = x.val.tdiv base.val := lit_of_fits (fits_between x (tdiv_between _ _ hp))
    refine ⟨q, x.val.tmod base.val, _, ?_, convert_ok _ _ hc, ?_⟩
    · simp [q, show base.val ≠ 0 by omega, Pure.pure, Except.pure]
    · rw [hq]
      intro h
      by_cases hp0 : 0 ≤ x.val
      · have := (tdiv_between x.val base.val hp).1 hp0
        omega
      · exact hx (by omega)
  · intro h
    change ¬ 0 < base.val at h
    have hn := neg_radix base hdom (by omega)
    have hc := fitted_floor_digit (e := e) n.val (-base.val) (by omega) (by omega)
    refine ⟨lit t (n.val / (-base.val)), n.val % (-base.val), _, ?_, convert_ok _ _ hc⟩
    change (if (neg base).val = 0 then Except.error JlError.divideError else
      Except.ok (lit t (n.val / (neg base).val), n.val % (neg base).val)) = _
    simp [hn, show -base.val ≠ 0 by omega]
  · intro h x
    change ¬ 0 < base.val at h
    have hn := neg_radix base hdom (by omega)
    have hc := fitted_floor_digit (e := e) x (-base.val) (by omega) (by omega)
    refine ⟨x / (-base.val), x % (-base.val), _, ?_, convert_ok _ _ hc⟩
    change (if (neg base).val = 0 then Except.error JlError.divideError else
      Except.ok (x / (neg base).val, x % (neg base).val)) = _
    simp [hn, show -base.val ≠ 0 by omega]
  · intro h
    change (ispow2Bits base && decide (0 ≤ n.val) && true &&
      decide (base.val ≤ IntTy.max .i64)) = true at h
    simp only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := h.1.1
    simp only [ispow2Bits, ispow2_Integer, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hf : fits .i64 base.val := ⟨by change -9223372036854775808 ≤ base.val; omega, h.2⟩
    obtain ⟨k, hk, ht, hl⟩ := power base (by omega) hf h.1.1
    refine ⟨lit .i64 base.val, convert_ok _ _ hf, fun j hj => ?_⟩
    change ∃ a, JInt.convert e.name e (band
      (shr_Int n (lit .i64 (((cttz_int (lit .i64 base.val)).val.toNat * j : Nat) : Int)))
      (lit t ((lit .i64 base.val).val - 1))).val = .ok a
    rw [ht, lit_of_fits hf, hk, shift_mask n h.1.2 k j hl (by omega), ← hk]
    exact ⟨_, convert_ok _ _ (fitted_floor_digit _ _ hp.1 (by omega))⟩

def digitCount (n b pad count : Int) : Prop :=
  0 ≤ count ∧ pad ≤ count ∧
  if 0 < b then
    (n = 0 → count = max pad 0) ∧
    (n ≠ 0 → 1 ≤ count ∧ (n.natAbs : Int) < b ^ count.toNat ∧
      (pad < count → b ^ (count.toNat - 1) ≤ (n.natAbs : Int)))
  else
    ∃ ds : List Int, (ds.length : Int) = count ∧ horner b ds = n ∧
      digitRange n b ds ∧ (pad < count → ds.getLast? ≠ some 0)

private theorem positive_complete (b : Int) (hb : 0 < b) (k : Nat) (n : Int)
    (h : (n.natAbs : Int) < b ^ k) : horner b (divremDigits b k n) = n := by
  induction k generalizing n with
  | zero =>
    rw [Int.pow_zero] at h
    have hn : n = 0 := by omega
    simp [divremDigits, horner, hn]
  | succ k ih =>
    have hq : ((n.tdiv b).natAbs : Int) < b ^ k := by
      have hcast : (b.natAbs : Int) = b := Int.natAbs_of_nonneg (by omega)
      have h' : (n.natAbs : Int) / b < b ^ k :=
        (Int.ediv_lt_iff_lt_mul hb).mpr (by simpa only [Int.pow_succ] using h)
      rw [Int.natAbs_tdiv]
      change ((n.natAbs / b.natAbs : Nat) : Int) < _
      rw [Int.natCast_ediv, hcast]
      exact h'
    simp only [divremDigits, horner, ih _ hq]
    exact Int.tmod_add_mul_tdiv n b

private theorem negative_complete (b : Int) (hb : b < 0) (ds : List Int)
    (h : ∀ d ∈ ds, 0 ≤ d ∧ d < -b) :
    negDigits b ds.length (horner b ds) = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨hd0, hdb⟩ := h d (by simp)
    have hq := ih (fun a ha => h a (by simp [ha]))
    change (d + b * horner b ds) % (-b) ::
      negDigits b ds.length (-((d + b * horner b ds) / (-b))) = d :: ds
    rw [show d + b * horner b ds = d + (-b) * (-horner b ds) by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]]
    have hn : 0 < -b := by omega
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hd0 hdb,
      Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt hd0 hdb,
      Int.zero_add, Int.neg_neg, hq]

theorem expansion_complete (n b pad : Int) (k : Nat) (hb : b ≠ 0)
    (hc : digitCount n b pad (k : Int)) :
    let ds := if 0 < b then divremDigits b k n else negDigits b k n
    horner b ds = n ∧ digitRange n b ds := by
  dsimp only
  by_cases hp : 0 < b
  · rw [if_pos hp]
    have hh := hc.2.2
    rw [if_pos hp] at hh
    have hz : (n.natAbs : Int) < b ^ k := by
      by_cases hn : n = 0
      · simpa [hn] using (Int.pow_pos hp : 0 < b ^ k)
      · simpa only [Int.toNat_natCast] using (hh.2 hn).2.1
    exact ⟨positive_complete b hp k n hz, trunc_range b hp k n⟩
  · rw [if_neg hp]
    have hn : b < 0 := by omega
    have hh := hc.2.2
    rw [if_neg hp] at hh
    obtain ⟨ds, hl, hv, hr, _⟩ := hh
    have h := negative_complete b hn ds (by
      intro d hd
      obtain ⟨habs, h0, _⟩ := hr d hd
      exact ⟨h0 hn, by omega⟩)
    rw [show ds.length = k by omega, hv] at h
    rw [h]
    exact ⟨hv, hr⟩

theorem bounded_zeros {A : Type} (zero : A) (k : Nat) (hk : k ≤ 2 ^ 34) :
    zerosVector zero (k : Int) = .ok (⟨1, List.replicate k zero, []⟩ : Vector A) := by
  have hf : fits .i64 (k : Int) := by
    change -9223372036854775808 ≤ (k : Int) ∧ (k : Int) ≤ 9223372036854775807
    omega
  simp [zerosVector, convert_ok _ _ hf, lit_of_fits hf, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem roundtrip_of_plan {N B P A : Type}
    (nv : N → Int) (bv : B → Int) (pv : P → Int) (av : A → Int) (zero : A)
    (count : N → B → P → Jl Int) (fill : Vector A → N → B → Jl (Vector A))
    (n : N) (b : B) (p : P) (k : Nat) (hb : bv b ≠ 0) (hk : k ≤ 2 ^ 34)
    (hc : count n b p = .ok (k : Int))
    (hm : digitCount (nv n) (bv b) (pv p) (k : Int))
    (hfill : ∃ out, fill ⟨1, List.replicate k zero, []⟩ n b = .ok out ∧
      out.values.length = k ∧ out.values.map av =
      if 0 < bv b then divremDigits (bv b) k (nv n) else negDigits (bv b) k (nv n)) :
    ∃ out, digits_Type (zerosVector zero) count fill n b p = .ok out ∧
      horner (bv b) (out.values.map av) = nv n ∧
      digitCount (nv n) (bv b) (pv p) out.values.length ∧
      digitRange (nv n) (bv b) (out.values.map av) := by
  obtain ⟨out, he, hl, hv⟩ := hfill
  obtain ⟨hp, hr⟩ := expansion_complete _ _ _ k hb hm
  refine ⟨out, ?_, by rwa [hv], by rwa [hl], by rwa [hv]⟩
  simp only [digits_Type, hc, bounded_zeros zero k hk, he, Bind.bind, Except.bind]

theorem reasonable_fits (x : Int) (h : ReasonableInt x) : fits .i64 x := by
  change x.natAbs ≤ 2147483648 at h
  change -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807
  omega

theorem pow_mono {b : Int} (hb : 1 ≤ b) {i j : Nat} (h : i ≤ j) : b ^ i ≤ b ^ j := by
  rw [← Int.toNat_of_nonneg (show 0 ≤ b by omega)]
  exact_mod_cast Nat.pow_le_pow_right (show 0 < b.toNat by omega) h

private theorem first_power (b q : Int) (hb : 2 ≤ b) (hq : 0 ≤ q) :
    ∃ j : Nat, j ≤ q.natAbs + 1 ∧ (∀ i < j, b ^ i ≤ q) ∧ q < b ^ j := by
  have exists_below (k : Nat) (h : q < b ^ k) :
      ∃ j ≤ k, (∀ i < j, b ^ i ≤ q) ∧ q < b ^ j := by
    induction k with
    | zero => exact ⟨0, by omega, fun _ hh => False.elim (by omega), h⟩
    | succ k ih =>
      by_cases hk : q < b ^ k
      · obtain ⟨j, hj, hl, hu⟩ := ih hk
        exact ⟨j, by omega, hl, hu⟩
      · exact ⟨k + 1, Nat.le_refl _, fun i hi =>
          Int.le_trans (pow_mono (b := b) (j := k) (by omega) (by omega)) (by omega), h⟩
  apply exists_below (q.natAbs + 1)
  have hpow : q.natAbs < (2 : Nat) ^ (q.natAbs + 1) :=
    Nat.lt_trans (Nat.lt_two_pow_self (n := q.natAbs))
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hh := Nat.lt_of_lt_of_le hpow (Nat.pow_le_pow_left (show 2 ≤ b.toNat by omega) _)
  have hh' : (q.natAbs : Int) < ((b.toNat : Int) ^ (q.natAbs + 1)) := by exact_mod_cast hh
  rwa [Int.toNat_of_nonneg (show 0 ≤ b by omega), Int.natAbs_of_nonneg hq] at hh'

private def positiveStep (b : JInt64) (q : Int) (s : JInt64 × JInt64) : JInt64 × JInt64 :=
  if s.1.val ≤ q then
    (JuliaLean.base.int.mul s.1 b, JuliaLean.base.int.add s.2 (lit .i64 1)) else s

private theorem lit64_nat (n : Nat) (hn : n ≤ 2 ^ 34) : (lit .i64 n).val = n := by
  apply lit_of_fits
  change -9223372036854775808 ≤ (n : Int) ∧ (n : Int) ≤ 9223372036854775807
  omega

private theorem positive_fold (b : JInt64) (q : Int) (j : Nat)
    (hb : 2 ≤ b.val) (hj : j ≤ 2 ^ 31 + 1) (hpow : b.val ^ j ≤ 2 ^ 31)
    (hl : ∀ i < j, b.val ^ i ≤ q) (hu : q < b.val ^ j)
    (xs : List Nat) (i : Nat) (hi : i ≤ j) (hf : j - i ≤ xs.length) :
    xs.foldl (fun s _ => positiveStep b q s)
      (lit .i64 (b.val ^ i), lit .i64 (i + 1 : Nat)) =
      (lit .i64 (b.val ^ j), lit .i64 (j + 1 : Nat)) := by
  have hp (k : Nat) (hk : k ≤ j) : (lit .i64 (b.val ^ k)).val = b.val ^ k := by
    have hle := pow_mono (by omega : 1 ≤ b.val) hk
    have hge : 0 < b.val ^ k := Int.pow_pos (show 0 < b.val by omega)
    apply lit_of_fits
    change -9223372036854775808 ≤ b.val ^ k ∧ b.val ^ k ≤ 9223372036854775807
    omega
  induction xs generalizing i with
  | nil =>
    have he : i = j := by simp at hf; omega
    subst i
    rfl
  | cons x xs ih =>
    by_cases h : i < j
    · have hmul : JuliaLean.base.int.mul (lit .i64 (b.val ^ i)) b =
          lit .i64 (b.val ^ (i + 1)) := by
        apply Subtype.ext
        change (JuliaLean.base.int.mul_int _ _).val = _
        rw [mul_int_val, hp i hi, Int.pow_succ]
        rfl
      have hadd : JuliaLean.base.int.add (lit .i64 (i + 1 : Nat)) (lit .i64 1) =
          lit .i64 (i + 1 + 1 : Nat) := by
        apply Subtype.ext
        change (JuliaLean.base.int.add_int _ _).val = _
        rw [add_int_val, lit64_nat _ (by omega)]
        rfl
      simp only [List.foldl_cons, positiveStep, hp i hi, hl i h, ite_true, hmul, hadd]
      exact ih (i + 1) (by omega) (by simp at hf; omega)
    · have heq : i = j := by omega
      subst i
      simp only [List.foldl_cons, positiveStep, hp j (Nat.le_refl _),
        show ¬ b.val ^ j ≤ q by omega, ite_false]
      exact ih j (Nat.le_refl _) (by omega)

private theorem constant_fold {S : Type} (step : S → Jl S) (js : List Nat) (s : S)
    (h : step s = .ok s) : js.foldlM (fun s _ => step s) s = .ok s := by
  induction js with
  | nil => rfl
  | cons j js ih => simpa only [List.foldlM_cons, Bind.bind, Except.bind, h] using ih

theorem positive_fallback {U : Type} (value : U → Int) (divide : U → JInt64 → Jl U)
    (u : U) (b : JInt64) (hn : 0 < value u) (hsmall : value u ≤ 2 ^ 31) (hb : 2 ≤ b.val)
    (hdiv : ∃ q, divide u b = .ok q ∧ value q = value u / b.val) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ 2 ^ 31 + 1 ∧
      b.val ^ (k - 1) ≤ value u ∧ value u < b.val ^ k ∧
      (do
        let (u', d) ← repeatM ((value u).natAbs + 1)
          (fun s : U × JInt64 => if value s.1 > IntTy.max .i64 then do
            pure (← divide s.1 b, JuliaLean.base.int.add s.2 (lit .i64 1))
          else pure s) (u, lit .i64 0)
        let q ← divide u' b
        let d := JuliaLean.base.int.add d (lit .i64 1)
        pure ((List.range ((value q).natAbs + 1)).foldl
          (fun s _ => positiveStep b (value q) s) (lit .i64 1, d)).2) =
        .ok (lit .i64 k) := by
  obtain ⟨q, hq, hqv⟩ := hdiv
  have hq0 : 0 ≤ value q := by rw [hqv]; exact Int.ediv_nonneg (by omega) (by omega)
  have hqu : value q * b.val ≤ value u := by rw [hqv]; exact Int.ediv_mul_le _ (by omega)
  have hhalf := Int.le_trans (Int.mul_le_mul_of_nonneg_left hb hq0) hqu
  obtain ⟨j, hj, hl, hu⟩ := first_power b.val (value q) hb hq0
  have hpow : b.val ^ j ≤ value u := by
    cases j with
    | zero => simp; omega
    | succ j =>
      rw [Int.pow_succ]
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (hl j (Nat.lt_succ_self _)) (by omega)) hqu
  have hjb : j ≤ 2 ^ 31 := by omega
  have hbig : value u < b.val ^ (j + 1) := by
    rw [Int.pow_succ]
    apply (Int.ediv_lt_iff_lt_mul (by omega)).mp
    rwa [hqv] at hu
  refine ⟨j + 1, by omega, by omega, by simpa using hpow, hbig, ?_⟩
  have hrun :
      repeatM ((value u).natAbs + 1) (fun s : U × JInt64 =>
        if value s.1 > IntTy.max .i64 then do
          pure (← divide s.1 b, JuliaLean.base.int.add s.2 (lit .i64 1))
        else pure s) (u, lit .i64 0) = .ok (u, lit .i64 0) := by
    have h : ¬ value u > IntTy.max .i64 := by change ¬ 9223372036854775807 < value u; omega
    apply constant_fold
    simp [h, Pure.pure, Except.pure]
  have hf := positive_fold b (value q) j hb (by omega) (by omega) hl hu
    (List.range ((value q).natAbs + 1)) 0 (by omega) (by simpa using hj)
  simp only [Int.pow_zero, Nat.zero_add, Int.natCast_one] at hf
  rw [hrun]
  simp only [hq, Bind.bind, Except.bind, Pure.pure, Except.pure,
    show JuliaLean.base.int.add (lit .i64 0) (lit .i64 1) = lit .i64 1 by decide]
  rw [hf]

private def negMeasure (z : Int) : Nat := 2 * z.natAbs + if z < 0 then 1 else 0

private theorem neg_measure_lt (z b : Int) (hb : 2 ≤ b) (hn : z ≠ 0) :
    negMeasure (-(z / b)) < negMeasure z := by
  let q := z / b
  change negMeasure (-q) < negMeasure z
  by_cases hz : z < 0
  · have hq : q < 0 := Int.ediv_neg_of_neg_of_pos hz (by omega)
    have h : z < (q + 1) * b :=
      (Int.ediv_lt_iff_lt_mul (by omega)).mp (by change q < q + 1; omega)
    have hm := Int.mul_le_mul_of_nonpos_left (show q + 1 ≤ 0 by omega) hb
    simp only [negMeasure, hz, ite_true, show ¬ -q < 0 by omega, ite_false, Int.natAbs_neg]
    omega
  · have hq : 0 ≤ q := Int.ediv_nonneg (by omega) (by omega)
    have h : q * b ≤ z := Int.ediv_mul_le z (by omega)
    have hm := Int.mul_le_mul_of_nonneg_left hb hq
    by_cases hqz : q = 0
    · simp [negMeasure, hqz, hz]
      omega
    · simp only [negMeasure, hz, ite_false, show -q < 0 by omega, ite_true, Int.natAbs_neg]
      omega

def negativeCore (b : Int) : Nat → Int → List Int
  | 0, _ => []
  | fuel + 1, z => if z = 0 then [] else z % b :: negativeCore b fuel (-(z / b))

theorem negativeCore_length (b : Int) (fuel : Nat) (z : Int) :
    (negativeCore b fuel z).length ≤ fuel := by
  induction fuel generalizing z with
  | zero => simp [negativeCore]
  | succ fuel ih =>
    by_cases hz : z = 0
    · simp [negativeCore, hz]
    · simpa only [negativeCore, hz, ite_false, List.length_cons, Nat.add_le_add_iff_right] using
        ih (-(z / b))

theorem negativeCore_spec (b : Int) (hb : 2 ≤ b) (fuel : Nat) (z : Int)
    (hf : negMeasure z ≤ fuel) :
    let ds := negativeCore b fuel z
    horner (-b) ds = z ∧ digitRange z (-b) ds ∧ ds.getLast? ≠ some 0 := by
  induction fuel generalizing z with
  | zero =>
    have hz : z = 0 := by unfold negMeasure at hf; split at hf <;> omega
    simp [negativeCore, horner, digitRange, hz]
  | succ fuel ih =>
    by_cases hz : z = 0
    · simp [negativeCore, horner, digitRange, hz]
    · have hstep := neg_measure_lt z b hb hz
      obtain ⟨hpoly, hrange, hlast⟩ := ih (-(z / b)) (by omega)
      simp only [negativeCore, hz, ite_false]
      refine ⟨?_, ?_, ?_⟩
      · simp only [horner, hpoly, Int.neg_mul, Int.mul_neg, Int.neg_neg]
        exact Int.emod_add_mul_ediv z b
      · intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · have h0 := Int.emod_nonneg z (by omega : b ≠ 0)
          have h1 := Int.emod_lt_of_pos z (by omega : 0 < b)
          exact ⟨by omega, fun _ => h0, fun h => by omega⟩
        · have h := hrange d hd
          exact ⟨h.1, h.2.1, fun h => by omega⟩
      · cases he : negativeCore b fuel (-(z / b)) with
        | nil =>
          rw [he] at hpoly
          change (0 : Int) = -(z / b) at hpoly
          have he : z % b = z := by
            have h := Int.emod_add_mul_ediv z b
            rw [show z / b = 0 by omega, Int.mul_zero, Int.add_zero] at h
            exact h
          simp [he, hz]
        | cons d ds => simpa [he] using hlast

theorem negativeCore_ready (b : Int) (hb : 2 ≤ b) (z : Int) :
    let ds := negativeCore b (2 * z.natAbs + 3) z
    horner (-b) ds = z ∧ digitRange z (-b) ds ∧ ds.getLast? ≠ some 0 :=
  negativeCore_spec b hb _ z (by unfold negMeasure; split <;> omega)

theorem negative_next_small (z b : Int) (hb : 2 ≤ b) (hz : ReasonableInt z) :
    ReasonableInt (-(z / b)) := by
  by_cases h : z = 0
  · simp [h, ReasonableInt]
  have ht := neg_measure_lt z b hb h
  unfold ReasonableInt at hz ⊢
  unfold negMeasure at ht
  split at ht <;> split at ht <;> omega

private def negCountStep (cld : Int → Jl Int) (s : Int × JInt64) : Jl (Int × JInt64) := do
  if s.1 = 0 then pure s else
    pure (← cld s.1, JuliaLean.base.int.add s.2 (lit .i64 1))

private theorem neg_count_loop (b : Int) (cld : Int → Jl Int) (P : Int → Prop)
    (hcld : ∀ z, P z → cld z = .ok (-(z / b)) ∧ P (-(z / b)))
    (fuel : Nat) (z : Int) (offset : Nat) (hz : P z) (hsize : offset + fuel ≤ 2 ^ 34) :
    ∃ final, repeatM fuel (negCountStep cld) (z, lit .i64 offset) =
      .ok (final, lit .i64 (offset + (negativeCore b fuel z).length : Nat)) := by
  induction fuel generalizing z offset with
  | zero => exact ⟨z, rfl⟩
  | succ fuel ih =>
    by_cases hn : z = 0
    · subst z
      refine ⟨0, ?_⟩
      rw [show negativeCore b (fuel + 1) 0 = [] by simp [negativeCore]]
      simp only [List.length_nil, Nat.add_zero]
      apply constant_fold
      rfl
    · obtain ⟨hc, hnext⟩ := hcld z hz
      obtain ⟨f, hf⟩ := ih (-(z / b)) (offset + 1) hnext (by omega)
      have hadd : JuliaLean.base.int.add (lit .i64 offset) (lit .i64 1) =
          lit .i64 (offset + 1 : Nat) := by
        apply Subtype.ext
        change (JuliaLean.base.int.add_int _ _).val = _
        rw [add_int_val, lit64_nat _ (by omega)]
        rfl
      refine ⟨f, ?_⟩
      unfold JuliaLean.base.intfuncs.repeatM at hf ⊢
      rw [List.range_succ_eq_map, List.foldlM_cons]
      have hs : negCountStep cld (z, lit .i64 offset) = .ok (-(z / b), lit .i64 (offset + 1 : Nat)) := by
        simp [negCountStep, hn, hc, hadd, Bind.bind, Except.bind, Pure.pure, Except.pure]
      simp only [hs, Bind.bind, Except.bind, List.foldlM_map, Function.comp_def, hf,
        negativeCore, hn, ite_false, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

theorem negative_count {I B : Type} (value : I → Int) (u : Bool)
    (negBase : B → B) (floor : I → B → Jl I) (asSigned : I → Int)
    (lift : I → Int) (cld : Int → B → Jl Int) (x : I) (base : B)
    (b z : Int) (offset : Nat) (hsmall : ReasonableInt z) (hoff : offset ≤ 1)
    (P : Int → Prop) (hz : P z)
    (hcld : ∀ q, P q → cld q base = .ok (-(q / b)) ∧ P (-(q / b)))
    (hstart : (if u then do
        let q ← floor x (negBase base)
        pure (-(asSigned q), lit .i64 (if value x = 0 then 0 else 1))
      else pure (lift x, lit .i64 0)) = .ok (z, lit .i64 offset)) :
    let k := offset + (negativeCore b (2 * z.natAbs + 3) z).length
    k ≤ 2 ^ 34 ∧ ndigitsNegative value u negBase floor asSigned Int.neg lift id cld x base =
      .ok (lit .i64 k) := by
  have hsz : z.natAbs ≤ 2 ^ 31 := hsmall
  obtain ⟨last, hr⟩ := neg_count_loop b (fun q => cld q base) P hcld
    (2 * z.natAbs + 3) z offset hz (by omega)
  refine ⟨by have := negativeCore_length b (2 * z.natAbs + 3) z; omega, ?_⟩
  let start : Jl (Int × JInt64) := if u then do
      let q ← floor x (negBase base)
      pure (-(asSigned q), lit .i64 (if value x = 0 then 0 else 1))
    else pure (lift x, lit .i64 0)
  let finish (s : Int × JInt64) : Jl JInt64 :=
    (JuliaLean.base.intfuncs.repeatM (2 * s.1.natAbs + 3) (negCountStep (fun q => cld q base)) s).map Prod.snd
  have he : ndigitsNegative value u negBase floor asSigned Int.neg lift id cld x base =
      start.bind finish := by
    cases u
    · rfl
    · cases h : floor x (negBase base) <;>
        simp only [ndigitsNegative, start, finish, negCountStep, h, ite_true, Bind.bind, Except.bind,
          Pure.pure, Except.pure, Except.map, id_eq]
        <;> rfl
  rw [he, show start = .ok (z, lit .i64 offset) from hstart]
  change (JuliaLean.base.intfuncs.repeatM (2 * z.natAbs + 3) (negCountStep (fun q => cld q base))
    (z, lit .i64 offset)).map Prod.snd = _
  rw [hr]
  rfl

theorem positive_count_of_bounds (n b : Int) (k : Nat) (hb : 0 < b)
    (hz : n = 0 → k = 0)
    (h : n ≠ 0 → 1 ≤ k ∧ b ^ (k - 1) ≤ (n.natAbs : Int) ∧ (n.natAbs : Int) < b ^ k) :
    digitCount n b 0 (k : Int) := by
  unfold digitCount
  rw [if_pos hb]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro hn
    simp [hz hn]
  · intro hn
    obtain ⟨h0, hl, hu⟩ := h hn
    simpa only [Int.toNat_natCast] using
      (show 1 ≤ (k : Int) ∧ (n.natAbs : Int) < b ^ k ∧
          (0 < (k : Int) → b ^ (k - 1) ≤ (n.natAbs : Int)) from
        ⟨by omega, hu, fun _ => hl⟩)

private theorem horner_zeros (b : Int) (k : Nat) : horner b (List.replicate k 0) = 0 := by
  induction k <;> simp_all [List.replicate_succ, horner]

private theorem horner_pad (b : Int) (ds : List Int) (extra : Nat) :
    horner b (ds ++ List.replicate extra 0) = horner b ds := by
  induction ds <;> simp_all [horner, horner_zeros]

theorem padded_count (n b pad : Int) (k : Nat) (hb : b ≠ 0)
    (hc : digitCount n b 0 (k : Int)) :
    let len := max pad.toNat k
    max pad (k : Int) = (len : Int) ∧ digitCount n b pad (len : Int) := by
  let len := max pad.toNat k
  have hlen : max pad (k : Int) = (len : Int) := by
    by_cases h : pad ≤ (k : Int)
    · rw [Int.max_eq_right h]
      have h' : pad.toNat ≤ k := by omega
      simp [len, Nat.max_eq_right h']
    · rw [Int.max_eq_left (by omega)]
      have h' : k ≤ pad.toNat := by omega
      simp [len, Nat.max_eq_left h', Int.toNat_of_nonneg (show 0 ≤ pad by omega)]
  refine ⟨hlen, by
    unfold digitCount
    refine ⟨by omega, by omega, ?_⟩
    have hu := hc.2.2
    by_cases hp : 0 < b
    · rw [if_pos hp] at hu ⊢
      have hk : k ≤ len := Nat.le_max_right _ _
      refine ⟨?_, ?_⟩
      · intro hz
        have he := hu.1 hz
        simp only [Int.max_self] at he
        rw [← hlen, he]
      · intro hn
        obtain ⟨hk1, hh, hl⟩ := hu.2 hn
        simp only [Int.toNat_natCast] at hh hl ⊢
        refine ⟨by omega, Int.lt_of_lt_of_le hh (pow_mono (by omega) hk), ?_⟩
        intro h
        have he : len = k := by omega
        change b ^ (len - 1) ≤ _
        rw [he]
        exact hl (by omega)
    · rw [if_neg hp] at hu ⊢
      obtain ⟨ds, hl, hv, hr, ht⟩ := hu
      let extra := len - k
      refine ⟨ds ++ List.replicate extra 0, ?_, (horner_pad _ _ _).trans hv, ?_, ?_⟩
      · simp [extra, len, List.length_append, Nat.le_max_right]
        omega
      · intro d hd
        rw [List.mem_append] at hd
        rcases hd with hd | hd
        · exact hr d hd
        · rw [List.eq_of_mem_replicate hd]
          exact ⟨by omega, fun _ => by omega, fun _ => ⟨fun _ => by omega, fun _ => by omega⟩⟩
      · intro h
        have he : extra = 0 := by dsimp only [extra]; omega
        rw [he, List.replicate_zero, List.append_nil]
        by_cases hk : k = 0
        · have hz : ds = [] := List.length_eq_zero_iff.mp (by omega)
          simp [hz]
        · exact ht (by omega)⟩

abbrev RawCount (n b : Int) (result : Jl JInt64) : Prop :=
  ∃ k : Nat, k ≤ 2 ^ 34 ∧ result = .ok (lit .i64 k) ∧ digitCount n b 0 (k : Int)

private theorem binary_bounds (n : Int) (e k : Nat) (hn : n ≠ 0)
    (kpos : 1 ≤ k) (hlo : e * (k - 1) ≤ n.natAbs.log2)
    (hhi : n.natAbs.log2 + 1 ≤ e * k) :
    1 ≤ k ∧ (2 ^ e : Int) ^ (k - 1) ≤ (n.natAbs : Int) ∧ (n.natAbs : Int) < (2 ^ e : Int) ^ k := by
  refine ⟨kpos, ?_, ?_⟩ <;> rw [← Int.pow_mul]
  · exact Int.le_trans (pow_mono (by decide) hlo) (by
      exact_mod_cast (Nat.log2_self_le (show n.natAbs ≠ 0 by omega)))
  · exact Int.lt_of_lt_of_le (by exact_mod_cast (Nat.lt_log2_self (n := n.natAbs)))
      (pow_mono (by decide) hhi)

private theorem group_bounds (l e : Nat) (he : 0 < e) :
    let k := if (l + 1) % e = 0 then (l + 1) / e else (l + 1) / e + 1
    1 ≤ k ∧ k ≤ l + 2 ∧ e * (k - 1) ≤ l ∧ l + 1 ≤ e * k := by
  dsimp only
  let q := (l + 1) / e
  let r := (l + 1) % e
  have hr : r < e := Nat.mod_lt _ he
  have hq : q ≤ l + 1 := Nat.div_le_self _ _
  have h := Nat.mod_add_div (l + 1) e
  change r + e * q = l + 1 at h
  change 1 ≤ (if r = 0 then q else q + 1) ∧ (if r = 0 then q else q + 1) ≤ l + 2 ∧
    e * ((if r = 0 then q else q + 1) - 1) ≤ l ∧ l + 1 ≤ e * (if r = 0 then q else q + 1)
  split
  · rename_i hr0
    cases hq0 : q with
    | zero => simp [hq0, hr0] at h
    | succ q' =>
      rw [hq0, Nat.mul_succ] at h
      simp only [Nat.add_sub_cancel, Nat.mul_succ]
      omega
  · rename_i hr0
    change 1 ≤ q + 1 ∧ q + 1 ≤ l + 2 ∧ e * (q + 1 - 1) ≤ l ∧ l + 1 ≤ e * (q + 1)
    refine ⟨Nat.succ_pos q, Nat.succ_le_succ hq, ?_, ?_⟩
    · rw [Nat.add_sub_cancel]
      omega
    · rw [Nat.mul_succ]
      omega

theorem positive_count {I B U : Type} (value : I → Int) (toInt : B → Jl JInt64)
    (abs : I → I) (isBit : Bool) (unsigned lift : I → U) (uv : U → Int)
    (top zeros bytes : U → Nat) (decimal : U → Jl JInt64) (divide : U → JInt64 → Jl U)
    (x : I) (base : B) (b : JInt64) (hb : 2 ≤ b.val) (hc : toInt base = .ok b)
    (hn : ReasonableInt (value x))
    (hmag : uv (if isBit then unsigned (abs x) else lift (abs x)) = ((value x).natAbs : Int))
    (hdiv : ∃ q, divide (if isBit then unsigned (abs x) else lift (abs x)) b = .ok q ∧
      uv q = ((value x).natAbs : Int) / b.val)
    (htop : isBit = true → value x ≠ 0 → top (unsigned (abs x)) = (value x).natAbs.log2 + 1)
    (hhex : isBit = true → value x ≠ 0 →
      2 * (bytes (unsigned (abs x)) : Int) - ((zeros (unsigned (abs x)) / 4 : Nat) : Int) =
        (((value x).natAbs.log2 + 4) / 4 : Nat))
    (hdec : isBit = true → b.val = 10 → RawCount (value x) b.val (decimal (unsigned (abs x))))
    (power : PowerRadix) :
    RawCount (value x) b.val
      (ndigitsPositive value toInt abs isBit unsigned lift uv top zeros bytes decimal divide ispow2Bits
        (fun b => (cttz_int b).val.toNat) x base) := by
  let n := value x
  let l := n.natAbs.log2
  have hsmall : n.natAbs ≤ 2 ^ 31 := hn
  have hl : l ≤ 31 := by
    by_cases hz : n.natAbs = 0
    · simp [l, hz]
    · exact Nat.lt_succ_iff.mp ((Nat.log2_lt hz).mpr (by omega : n.natAbs < 2 ^ 32))
  by_cases hz : n = 0
  · refine ⟨0, by omega, ?_, positive_count_of_bounds n b.val 0 (by omega) (fun _ => rfl)
      (fun h => False.elim (h hz))⟩
    simp [ndigitsPositive, show value x = 0 from hz, Pure.pure, Except.pure]
  let u := if isBit then unsigned (abs x) else lift (abs x)
  have hgeneric :
      isBit = false ∨ (b.val ≠ 2 ∧ b.val ≠ 8 ∧ b.val ≠ 16 ∧ b.val ≠ 10 ∧ ispow2Bits b = false) →
      RawCount n b.val (ndigitsPositive value toInt abs isBit unsigned lift uv top zeros bytes decimal divide
        ispow2Bits (fun b => (cttz_int b).val.toNat) x base) := by
    intro hg
    have hmag' : uv u = (n.natAbs : Int) := hmag
    obtain ⟨k, hk, hkb, hlo, hhi, hf⟩ := positive_fallback uv divide u b (by rw [hmag']; omega)
      (by rw [hmag']; omega) hb (by rw [hmag']; exact hdiv)
    rw [hmag'] at hlo hhi
    refine ⟨k, by omega, ?_, positive_count_of_bounds n b.val k (by omega)
      (fun h => False.elim (hz h)) (fun _ => ⟨hk, hlo, hhi⟩)⟩
    unfold ndigitsPositive
    simp only [show value x ≠ 0 from hz, ite_false, hc, Bind.bind, Except.bind]
    rcases hg with hbit | ⟨h₂, h₈, h₁₆, h₁₀, hp⟩
    · simpa only [hbit, Bool.false_and, Bool.false_eq_true, ite_false, u, positiveStep,
        Bind.bind, Except.bind, Pure.pure, Except.pure] using hf
    · simpa only [h₂, h₈, h₁₆, h₁₀, hp, decide_false, Bool.and_false,
        Bool.false_eq_true, ite_false, u, positiveStep, Bind.bind, Except.bind, Pure.pure, Except.pure] using hf
  by_cases hfalse : isBit = false
  · exact hgeneric (Or.inl hfalse)
  have hbit : isBit = true := by cases isBit <;> simp_all
  have ht : top (unsigned (abs x)) = l + 1 := htop hbit hz
  have finish (e k : Nat) (he : b.val = 2 ^ e) (hk : 1 ≤ k) (hs : k ≤ l + 2)
      (hlo : e * (k - 1) ≤ l) (hhi : l + 1 ≤ e * k)
      (hr : ndigitsPositive value toInt abs isBit unsigned lift uv top zeros bytes decimal divide
        ispow2Bits (fun b => (cttz_int b).val.toNat) x base = .ok (lit .i64 k)) :
      RawCount n b.val (ndigitsPositive value toInt abs isBit unsigned lift uv top zeros bytes decimal divide
        ispow2Bits (fun b => (cttz_int b).val.toNat) x base) := by
    refine ⟨k, by omega, hr, positive_count_of_bounds n b.val k (by omega)
      (fun h => False.elim (hz h)) (fun _ => ?_)⟩
    rw [he]
    exact binary_bounds n e k hz hk hlo hhi
  by_cases h₂ : b.val = 2
  · apply finish 1 (l + 1) (by simp [h₂]) (by omega) (by omega) (by omega) (by omega)
    simp [ndigitsPositive, show value x ≠ 0 from hz, hc, hbit, h₂, ht, Bind.bind, Except.bind, Pure.pure, Except.pure]
  by_cases h₈ : b.val = 8
  · apply finish 3 ((l + 3) / 3) (by simp [h₈]) (by omega) (by omega) (by omega) (by omega)
    simp only [ndigitsPositive, show value x ≠ 0 from hz, hc, hbit, h₂, h₈, ht,
      decide_false, decide_true, Bool.true_and, Bool.false_eq_true, ite_false, ite_true,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    exact congrArg (fun w : Int => Except.ok (lit .i64 w)) (by omega)
  by_cases h₁₆ : b.val = 16
  · apply finish 4 ((l + 4) / 4) (by simp [h₁₆]) (by omega) (by omega) (by omega) (by omega)
    simp only [ndigitsPositive, show value x ≠ 0 from hz, hc, hbit, h₂, h₈, h₁₆,
      decide_false, decide_true, Bool.true_and, Bool.false_eq_true, ite_false, ite_true,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    exact congrArg (fun w : Int => Except.ok (lit .i64 w)) (hhex hbit hz)
  by_cases h₁₀ : b.val = 10
  · simpa [ndigitsPositive, show value x ≠ 0 from hz, hc, hbit, h₂, h₈, h₁₆, h₁₀,
      Bind.bind, Except.bind] using hdec hbit h₁₀
  cases hp : ispow2Bits b
  · exact hgeneric (Or.inr ⟨h₂, h₈, h₁₆, h₁₀, hp⟩)
  obtain ⟨e, he, htz, _⟩ := power b (by omega) b.property hp
  have hze : 0 < e := by
    cases e with
    | zero => simp at he; omega
    | succ e => omega
  have hb' : lit .i64 b.val = b := Subtype.ext (lit_of_fits b.property)
  rw [hb'] at htz
  let k := if (l + 1) % e = 0 then (l + 1) / e else (l + 1) / e + 1
  obtain ⟨hk, hkb, hlo, hhi⟩ := group_bounds l e hze
  apply finish e k he hk hkb hlo hhi
  simp only [ndigitsPositive, show value x ≠ 0 from hz, hc, hbit, h₂, h₈, h₁₆, h₁₀, hp,
    decide_false, Bool.true_and, Bool.false_eq_true, ite_false, ite_true, ht, htz,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  dsimp only [k]
  split <;> simp

open JuliaLean.base.div
open JuliaLean.base.int (unsigned signed flipsign widenTo signbit ofBool)

theorem signed_ceiling {t b : IntTy} (ht : t.signed = true) (hs : b.signed = true)
    (x : JInt t) (base : JInt b) (hb : base.val ≤ -2) :
    (let (u, v) := JuliaLean.base.int.promoteSameSign x base
     (divBitIntegerMode u v .Up).map Subtype.val) = .ok (-(x.val / (-base.val))) := by
  let T := t.promote b
  let u := widenTo T x
  let v := widenTo T base
  have h := ht.trans hs.symm
  have hu : u.val = x.val := widen_promote_left h x
  have hv : v.val = base.val := widen_promote_right h base
  obtain ⟨q, hrun, hq⟩ := (JuliaLean.Proofs.base.div.BitIntegerDivisionCorrect_proven T u v .Up).2
    (by
      change ¬ (v.val = 0 ∨ (T.signed = true ∧ u.val = T.min ∧ v.val = -1))
      rw [hv]
      omega)
  change (divBitIntegerMode u v .Up).map Subtype.val = _
  simp only [hrun, Except.map, hq, hu, hv, JuliaLean.Proofs.base.div.roundedIntegerQuotient,
    show base.val ≠ 0 by omega, ite_false]
  have he := Int.neg_fdiv_neg x.val (-base.val)
  rw [Int.neg_neg, Int.fdiv_eq_ediv_of_nonneg x.val (by omega : 0 ≤ -base.val)] at he
  rw [he]

private theorem unsigned_divrem {t : IntTy} (ht : t.signed = false) (x y : JInt t)
    (hy : 0 < y.val) :
    divremBitIntegerToZero x y = .ok (lit t (x.val / y.val), lit t (x.val % y.val)) := by
  have hx := nonneg_of_unsigned ht x
  let q := x.val / y.val
  have hq : 0 ≤ q := Int.ediv_nonneg hx (by omega : 0 ≤ y.val)
  have hqA : q ≤ x.val := Int.ediv_le_self y.val hx
  have hprod := Int.ediv_mul_le x.val (by omega : y.val ≠ 0)
  have hrem := Int.emod_add_mul_ediv x.val y.val
  rw [Int.mul_comm y.val (x.val / y.val)] at hrem
  change q * y.val ≤ x.val at hprod
  change x.val % y.val + q * y.val = x.val at hrem
  have hmax := x.property.2
  have hmin : t.min = 0 := by cases t <;> simp_all [IntTy.min, IntTy.signed]
  have hdiv : JuliaLean.base.int.divSame x y = .ok (lit t q) := by
    rw [divSame_eq, ite_eq_right (by omega), Int.tdiv_eq_ediv_of_nonneg hx]
  have hqVal : (lit t q).val = q := lit_of_fits ⟨by omega, by omega⟩
  have hm : (bitMul (lit t q) y).val = q * y.val := by
    rw [bitMul, mulSame_val, hqVal]
    have hp : 0 ≤ q * y.val := Int.mul_nonneg hq (by omega)
    exact wrapInt_of_inRange _ _ ⟨by omega, by omega⟩
  have hs : bitSub x (bitMul (lit t q) y) = lit t (x.val % y.val) := by
    apply Subtype.ext
    change wrapInt t (x.val - (bitMul (lit t q) y).val) = _
    rw [hm, show x.val - q * y.val = x.val % y.val by omega]
    rfl
  simp [divremBitIntegerToZero, ht, divrem_Integer_Directed, divBitIntegerToZero, div_BitInteger_ToZero,
    hdiv, hs, q, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem promoted_unsigned_divrem {t b : IntTy} (ht : t.signed = false)
    (hs : b.signed = false) (x : JInt t) (y : JInt b) (hy : 0 < y.val) :
    sameSignTruncDivrem x y =
      .ok (lit (t.promote b) (x.val / y.val), lit (t.promote b) (x.val % y.val)) := by
  let T := t.promote b
  let u := widenTo T x
  let v := widenTo T y
  have h := ht.trans hs.symm
  have hu : u.val = x.val := widen_promote_left h x
  have hv : v.val = y.val := widen_promote_right h y
  have hT : T.signed = false := by cases t <;> cases b <;> first | contradiction | decide
  change divremBitIntegerToZero u v = _
  rw [unsigned_divrem hT u v (by omega), hu, hv]

theorem mixed_floor_wrapped {t b : IntTy} (ht : t.signed = false) (hs : b.signed = true)
    (x : JInt t) (y : JInt b) (hy : y.val ≠ 0) :
    (fldmodMixedUnsignedSigned x y).map (fun p => p.1.val) =
      .ok (wrapInt (t.promote b.toUnsigned) (x.val.fdiv y.val)) := by
  let U := t.promote b.toUnsigned
  let R := U.toSigned.toUnsigned
  let P := U.toSigned
  let d : Int := y.val.natAbs
  let q := x.val / d
  let r := x.val % d
  have hd : 0 < d := by dsimp [d]; omega
  have hyv : (unsigned (abs y)).val = d := unsigned_abs_val hs y
  have hus : b.toUnsigned.signed = false := by cases b <;> rfl
  have hR : R = U := by cases t <;> cases b <;> first | contradiction | decide
  have hP : P.signed = true := by cases t <;> cases b <;> decide
  have hW : R.bits ≤ P.bits := by cases t <;> cases b <;> decide
  have hWP : P.bits ≤ U.bits := by cases t <;> cases b <;> decide
  have hdiv : sameSignTruncDivrem x (unsigned (abs y)) = .ok (lit U q, lit U r) := by
    rw [promoted_unsigned_divrem ht hus _ _ (by omega), hyv]
  have hx0 := nonneg_of_unsigned ht x
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrx : r ≤ x.val := by
    have h := Int.emod_add_mul_ediv x.val d
    have hq := Int.ediv_nonneg hx0 (by omega : 0 ≤ d)
    have hp := Int.mul_nonneg (by omega : 0 ≤ d) hq
    change r + d * (x.val / d) = x.val at h
    omega
  have hxU : U.min ≤ t.min ∧ t.max ≤ U.max := (mixedUS_types t b ht hs).2
  have hmin : U.min = 0 := by
    cases t <;> cases b <;> first | contradiction | decide
  have hr : (lit U r).val = r := lit_of_fits ⟨by omega, by have := x.property.2; omega⟩
  have hq : (unsigned (flipsign (signed (lit U q)) y)).val =
      wrapInt R (if y.val < 0 then -q else q) := by
    rw [unsigned_val, flip_signed_lit_val hs hP hWP, wrapInt_narrow hW]
  have hsign : signbit y = decide (y.val < 0) := by
    simp only [signbit, hs, ite_true, JuliaLean.base.int.signbit_Integer,
      JuliaLean.base.int.Generic.signbit_Integer]
    rw [lt_eq, show (lit .i64 0).val = 0 from rfl]
  change ((do
    let q' ← div_Unsigned_Signed_Down
      (JuliaLean.base.int.divrem_Unsigned_BitSigned sameSignTruncDivrem)
      signbit (fun r => decide (r.val = 0)) (fun q bit => q - ofBool _ bit) x y
    pure (q', JuliaLean.base.int.binop JuliaLean.base.int.sub_int x
      (JuliaLean.base.int.binop JuliaLean.base.int.mul_int q' y))) : Jl _).map (fun p => p.1.val) = _
  simp only [div_Unsigned_Signed_Down, JuliaLean.base.int.divrem_Unsigned_BitSigned,
    JuliaLean.base.int.Generic.divrem_Unsigned_BitSigned, hdiv, Bind.bind, Except.bind,
    Pure.pure, Except.pure, Except.map]
  let flag := signbit y && !decide ((lit U r).val = 0)
  change Except.ok (wrapInt R ((unsigned (flipsign (signed (lit U q)) y)).val -
    (ofBool R flag).val)) = _
  change _ = Except.ok (wrapInt U (x.val.fdiv y.val))
  rw [hq, wrapInt_sub_left, ← hR]
  by_cases hp : 0 < y.val
  · have hf : flag = false := by dsimp [flag]; simp [hsign, show ¬ y.val < 0 by omega]
    have hval : (ofBool R false).val = 0 := by cases t <;> cases b <;> decide
    have he : d = y.val := by dsimp [d]; omega
    simp only [hf, hval, show ¬ y.val < 0 by omega, ite_false, Int.sub_zero]
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega), ← he]
  · have hneg : y.val < 0 := by omega
    have he : y.val = -d := by dsimp [d]; omega
    have hf : flag = !decide (r = 0) := by simp [flag, hsign, hneg, hr]
    have hval : (ofBool R flag).val = if r = 0 then 0 else 1 := by
      rw [hf]
      by_cases h : r = 0
      · simp only [h, decide_true, Bool.not_true, ite_true]
        cases t <;> cases b <;> decide
      · simp only [h, decide_false, Bool.not_false, ite_false]
        cases t <;> cases b <;> decide
    rw [hval, if_pos hneg, he]
    apply congrArg Except.ok
    apply congrArg (wrapInt R)
    change -q - (if r = 0 then 0 else 1) = x.val.fdiv (-d)
    rw [Int.fdiv_neg (by omega : d ≠ 0), Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    by_cases h : r = 0 <;> simpa [q, r, h, Int.dvd_iff_emod_eq_zero] <;> omega

theorem negativeFloorFormula (x y : Int) (hy : y < 0) :
    x.fdiv y = -(x / (-y)) - (if x % (-y) = 0 then 0 else 1) := by
  let d := -y
  have hd : 0 < d := by dsimp [d]; omega
  have hf : x.fdiv (-d) = if d ∣ x then -(x / d) else -(x / d) - 1 := by
    rw [Int.fdiv_neg (by omega : d ≠ 0), Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  have hfy : x.fdiv y = x.fdiv (-d) := congrArg (Int.fdiv x) (by dsimp [d]; omega)
  rw [hfy]
  rw [hf]
  by_cases h : x % d = 0
  · have hh := Int.dvd_iff_emod_eq_zero.mpr h
    change (if d ∣ x then -(x / d) else -(x / d) - 1) =
      -(x / d) - (if x % d = 0 then 0 else 1)
    simp [hh, h]
  · have hh : ¬ d ∣ x := fun he => h (Int.dvd_iff_emod_eq_zero.mp he)
    change (if d ∣ x then -(x / d) else -(x / d) - 1) =
      -(x / d) - (if x % d = 0 then 0 else 1)
    simp [hh, h]

theorem unsigned_negative_seed {t : IntTy} (x : JInt t) (ht : t.signed = false)
    (d : Int) (hd : 2 ≤ d ∨ d ≤ -128) (hx : ReasonableJInt x) :
    fits t.toSigned (x.val.fdiv d) ∧ fits t.toSigned (-(x.val.fdiv d)) ∧
      ReasonableInt (-(x.val.fdiv d)) := by
  have hx0 := nonneg_of_unsigned ht x
  have hxs : x.val.natAbs ≤ 2 ^ 31 := hx
  have hxmax := x.property.2
  have hcap : t.max = 2 * t.toSigned.max + 1 ∧
      t.toSigned.min = -(t.toSigned.max + 1) ∧ 1 ≤ t.toSigned.max := by
    cases t <;> first | contradiction | decide
  change (t.toSigned.min ≤ x.val.fdiv d ∧ x.val.fdiv d ≤ t.toSigned.max) ∧
    (t.toSigned.min ≤ -(x.val.fdiv d) ∧ -(x.val.fdiv d) ≤ t.toSigned.max) ∧
    (-(x.val.fdiv d)).natAbs ≤ 2 ^ 31
  rcases hd with hp | hn
  · rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    have hq := Int.ediv_nonneg hx0 (by omega : 0 ≤ d)
    have hbound := Int.le_trans (Int.mul_le_mul_of_nonneg_left hp hq)
      (Int.ediv_mul_le x.val (by omega : d ≠ 0))
    omega
  · rw [negativeFloorFormula _ _ (by omega)]
    have hq := Int.ediv_nonneg hx0 (by omega : 0 ≤ -d)
    have hbound := Int.le_trans (Int.mul_le_mul_of_nonneg_left (show 4 ≤ -d by omega) hq)
      (Int.ediv_mul_le x.val (by omega : -d ≠ 0))
    split <;> omega

theorem raw_padded {I B P : Type} (raw : I → B → Jl JInt64) (pv : P → Int)
    (x : I) (b : B) (p : P) (n base : Int) (hb : base ≠ 0)
    (hp : ReasonableInt (pv p)) (h : RawCount n base (raw x b)) :
    ∃ k : Nat, k ≤ 2 ^ 34 ∧
      ndigits raw (fun p d => .ok (max (pv p) d.val)) x b p = .ok (k : Int) ∧
      digitCount n base (pv p) (k : Int) := by
  obtain ⟨d, hd, hrun, hc⟩ := h
  obtain ⟨hmax, hm⟩ := padded_count n base (pv p) d hb hc
  have hpad : (pv p).natAbs ≤ 2 ^ 31 := hp
  refine ⟨max (pv p).toNat d, by omega, ?_, hm⟩
  simp [ndigits, hrun, lit64_nat d hd, hmax, Bind.bind, Except.bind]

theorem negative_core_count (n b : Int) (hb : 2 ≤ b) (peel : Bool)
    (nnonneg : peel = true → 0 ≤ n) :
    let z := if peel then -(n / b) else n
    let k := (if peel && decide (n ≠ 0) then 1 else 0) + (negativeCore b (2 * z.natAbs + 3) z).length
    digitCount n (-b) 0 (k : Int) := by
  dsimp only
  let z := if peel then -(n / b) else n
  let ds := negativeCore b (2 * z.natAbs + 3) z
  have hspec : horner (-b) ds = z ∧ digitRange z (-b) ds ∧ ds.getLast? ≠ some 0 :=
    negativeCore_ready b hb z
  unfold digitCount
  rw [if_neg (show ¬ 0 < -b by omega)]
  refine ⟨by omega, by omega, ?_⟩
  by_cases hp : peel = true
  · by_cases hn : n = 0
    · have hz : z = 0 := by simp [z, hp, hn]
      have hds : ds = [] := by
        dsimp only [ds]
        rw [hz]
        simp [negativeCore]
      refine ⟨[], ?_, ?_, by simp [digitRange], by simp⟩
      · simp [hp, hn, negativeCore]
      · simp [horner, hn]
    · refine ⟨n % b :: ds, ?_, ?_, ?_, ?_⟩
      · have hd : decide (n ≠ 0) = true := decide_eq_true hn
        have hz : z = -(n / b) := by simp [z, hp]
        simp only [hp, Bool.true_and, hd, ite_true, List.length_cons, ← hz]
        change ((ds.length + 1 : Nat) : Int) = ((1 + ds.length : Nat) : Int)
        omega
      · have hz : z = -(n / b) := by simp [z, hp]
        simp only [horner, hspec.1, hz, Int.neg_mul, Int.mul_neg, Int.neg_neg]
        exact Int.emod_add_mul_ediv n b
      · intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · have h0 := Int.emod_nonneg n (by omega : b ≠ 0)
          have h1 := Int.emod_lt_of_pos n (by omega : 0 < b)
          exact ⟨by omega, fun _ => h0, fun h => by omega⟩
        · have h := hspec.2.1 d hd
          exact ⟨h.1, h.2.1, fun h => by omega⟩
      · intro _
        cases hd : ds with
        | nil =>
          have hn' := hspec.1
          rw [hd, horner] at hn'
          have hz : z = -(n / b) := by simp [z, hp]
          have he := Int.emod_add_mul_ediv n b
          have hq : n / b = 0 := by omega
          rw [hq, Int.mul_zero, Int.add_zero] at he
          simp [he, hn]
        | cons d tail => simpa [hd] using hspec.2.2
  · have hp' : peel = false := by cases peel <;> simp_all
    have hz : z = n := by simp [z, hp']
    refine ⟨ds, ?_, hspec.1.trans hz, ?_, fun _ => hspec.2.2⟩
    · simp [hp', ds, z]
    · rw [← hz]
      exact hspec.2.1

theorem negative_next_fits {t : IntTy} (ht : t.signed = true) (n b : Int)
    (hn : fits t n) (hb : 2 ≤ b) : fits t (-(n / b)) := by
  have hlo : t.min = -(t.max + 1) := by cases t <;> simp_all [IntTy.signed, IntTy.bits, IntTy.min, IntTy.max]
  have hhi : 1 ≤ t.max := by cases t <;> decide
  change t.min ≤ n ∧ n ≤ t.max at hn
  change t.min ≤ -(n / b) ∧ -(n / b) ≤ t.max
  by_cases hneg : n < 0
  · have hq := Int.ediv_neg_of_neg_of_pos hneg (show 0 < b by omega)
    have hm := Int.mul_le_mul_of_nonpos_left (show n / b + 1 ≤ 0 by omega) hb
    have hgt : n < (n / b + 1) * b :=
      (Int.ediv_lt_iff_lt_mul (by omega)).mp (by omega)
    omega
  · have hq0 := Int.ediv_nonneg (show 0 ≤ n by omega) (show 0 ≤ b by omega)
    have hqn := Int.ediv_le_self b (show 0 ≤ n by omega)
    omega

theorem positive_big_raw {B : Type} (toInt : B → Jl JInt64) (decimal : Int → Jl JInt64)
    (n : Int) (base : B) (b : JInt64) (hb : 2 ≤ b.val) (hc : toInt base = .ok b)
    (hn : ReasonableInt n) (power : PowerRadix) :
    RawCount n b.val
      (ndigitsPositive id toInt bigOps.abs false id id id (fun z => z.natAbs.log2 + 1)
        (fun _ => 0) (fun _ => 0) decimal (fun z d => bigOps.div z d.val) ispow2Bits
        (fun d => (cttz_int d).val.toNat) n base) := by
  apply positive_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb hc hn rfl
  · refine ⟨_, ?_, rfl⟩
    simp [bigOps, Int.ne_of_gt (show 0 < b.val by omega), Int.tdiv_eq_ediv_of_nonneg
      (Int.natCast_nonneg n.natAbs), Pure.pure, Except.pure]
  · simp
  · simp
  · simp
  · exact power

private theorem bigNegativeRaw {B : Type} (value : B → Int) (negBase : B → B)
    (floor : Int → B → Jl Int) (cld : Int → B → Jl Int) (n : Int) (base : B)
    (hb : value base ≤ -2) (hn : ReasonableInt n)
    (hq : ∀ z, cld z base = .ok (-(z / (-value base)))) :
    RawCount n (value base) (ndigitsNegative id false negBase floor id Int.neg id id cld n base) := by
  have h := negative_count id false negBase floor id id cld n base (-value base) n 0 hn
    (by omega) (fun _ => True) trivial (fun z _ => ⟨hq z, trivial⟩) rfl
  refine ⟨_, h.1, h.2, ?_⟩
  have hc := negative_core_count n (-value base) (by omega) false (by simp)
  simpa only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_add, Int.neg_neg] using hc

theorem bigRaw {B : Type} (power : PowerRadix) (decimal : Int → Jl JInt64)
    (bv : B → Int) (negBase : B → B) (toInt : B → Jl JInt64)
    (fld cld : Int → B → Jl Int) (n : Int) (base : B) (hn : ReasonableInt n)
    (hbr : ReasonableInt (bv base)) (hb : 2 ≤ (bv base).natAbs)
    (hconv : toInt base = .ok (lit .i64 (bv base)))
    (hcld : bv base < 0 → ∀ z, cld z base = .ok (-(z / (-bv base)))) :
    RawCount n (bv base) (ndigitsZero bv (ndigitsNegative id false negBase fld id Int.neg id id cld)
      (ndigitsPositive id toInt bigOps.abs false id id id (fun z => z.natAbs.log2 + 1)
        (fun _ => 0) (fun _ => 0) decimal (fun z d => bigOps.div z d.val) ispow2Bits
        (fun d => (JuliaLean.base.int.cttz_int d).val.toNat)) n base) := by
  by_cases hp : 0 < bv base
  · let k := lit .i64 (bv base)
    have hk : k.val = bv base := lit_of_fits (reasonable_fits _ hbr)
    have h := positive_big_raw toInt decimal n base k (by omega) hconv hn power
    rw [hk] at h
    simpa only [ndigitsZero, if_neg (show ¬ bv base < -1 by omega),
      if_pos (show 1 < bv base by omega)] using h
  · simpa only [ndigitsZero, if_pos (show bv base < -1 by omega)] using
      bigNegativeRaw bv negBase fld cld n base (by omega) hn (hcld (by omega))

theorem big_input_fill {B A : Type} (bo : IntegerOps B) (hasMax : Bool) (emax : Int)
    (toInt : B → Jl JInt64) (divrem fldmod : Int → B → Jl (Int × Int))
    (convert : Int → Jl A) (av : A → Int) (n : Int) (base : B) (v : Vector A)
    (hdom : ¬ bo.value (bo.abs base) < 2)
    (hb : 2 ≤ (bo.value base).natAbs)
    (hmax : (hasMax && decide (bo.value (bo.sub (bo.abs base) (bo.ofInt 1)) > emax)) = false)
    (hdiv : 0 < bo.value base → ∀ x,
      divrem x base = .ok (x.tdiv (bo.value base), x.tmod (bo.value base)))
    (hfloor : bo.value base < 0 → ∀ x, fldmod x (bo.neg base) =
      .ok (x / (-bo.value base), x % (-bo.value base)))
    (hc : ∀ d, d.natAbs < (bo.value base).natAbs → (d < 0 → n < 0 ∧ 0 < bo.value base) →
      ∃ a, convert d = .ok a)
    (hcv : ∀ d a, convert d = .ok a → av a = d) :
    ∃ out,
      digitsBang id bo hasMax emax false toInt (fun b => (cttz_int b).val.toNat) (fun _ _ _ => 0)
        divrem fldmod id Int.neg fldmod convert v n base = .ok out ∧
      out.values.length = v.values.length ∧
      out.values.map av = if 0 < bo.value base then divremDigits (bo.value base) v.values.length n
        else negDigits (bo.value base) v.values.length n := by
  have ht (x : Int) (hx : x < 0 → n < 0) (hp : 0 < bo.value base) :
      ∃ a, convert (x.tmod (bo.value base)) = .ok a := by
    apply hc
    · rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by omega)
    · intro hm
      have h0 : x < 0 := by
        by_cases h : x < 0
        · exact h
        · have := ((tmod_between x (bo.value base)).1 (by omega)).1
          omega
      exact ⟨hx h0, hp⟩
  have hf (x : Int) (hn : bo.value base < 0) :
      ∃ a, convert (x % (-bo.value base)) = .ok a := by
    have hg := Int.emod_nonneg x (show -bo.value base ≠ 0 by omega)
    have hl := Int.emod_lt_of_pos x (show 0 < -bo.value base by omega)
    exact hc _ (by omega) (fun h => False.elim (by omega))
  have h := fill_total id bo hasMax emax false toInt (fun b => (cttz_int b).val.toNat)
    (fun _ _ _ => 0) divrem fldmod id Int.neg fldmod convert n base v
    hdom hmax (fun x => x < 0 → n < 0) (fun h => h)
  obtain ⟨out, hrun⟩ := h
    (by
      intro hp x hx
      obtain ⟨a, ha⟩ := ht x hx hp
      refine ⟨_, _, a, hdiv hp x, ha, fun h => hx ?_⟩
      by_cases hn : x < 0
      · exact hn
      · have := ((tdiv_between x (bo.value base) hp).1 (by omega)).1
        omega)
    (by
      intro hp
      have hn : bo.value base < 0 := by omega
      obtain ⟨a, ha⟩ := hf n hn
      exact ⟨_, _, a, hfloor hn n, ha⟩)
    (by
      intro hp x
      have hn : bo.value base < 0 := by omega
      obtain ⟨a, ha⟩ := hf x hn
      exact ⟨_, _, a, hfloor hn x, ha⟩)
    (by simp)
  refine ⟨out, hrun, ?_⟩
  exact (fill_values id bo hasMax emax false toInt (fun b => (cttz_int b).val.toNat)
    (fun _ _ _ => 0) divrem fldmod id Int.neg fldmod convert av id n base v out
    (by omega) hcv
    (fun hp x q d h => (Except.ok.inj (h.symm.trans (hdiv hp x))))
    (by intro _ hn q d he; cases Except.ok.inj (he.symm.trans (hfloor hn n)); rfl)
    (by intro _ hn x q d he; cases Except.ok.inj (he.symm.trans (hfloor hn x)); rfl)
    (by simp) hrun).2

theorem fixed_input_fill (power : PowerRadix) {t : IntTy} (n : JInt t)
    (b : Int) (v : Vector Int) (hlen : v.values.length ≤ 2 ^ 34) (hb : 2 ≤ b.natAbs)
    (hfit : fits .i64 b)
    (ispow : ispow2_Integer bigOps.value bigOps.countOnes b = true →
      ispow2Bits (lit .i64 b) = true)
    (divrem fldmod : Int → Int → Jl (Int × Int))
    (hdiv : 0 < b → ∀ x, divrem x b = .ok (x.tdiv b, x.tmod b))
    (hfloor : b < 0 → ∀ x, fldmod x (-b) = .ok (x / (-b), x % (-b))) :
    let fill := digitsBang Subtype.val bigOps false 0 true (JInt.convert IntTy.i64.name .i64)
      (fun b => (cttz_int b).val.toNat)
      (fun x k mask => (band (shr_Int x (lit .i64 k)) (lit t mask)).val)
      (fun (x : JInt t) b => (divrem x.val b).map (fun qr => (lit t qr.1, qr.2)))
      (fun (x : JInt t) b => (fldmod x.val b).map (fun qr => (lit t qr.1, qr.2)))
      Subtype.val Int.neg fldmod pure
    ∃ out, fill v n b = .ok out ∧ out.values.length = v.values.length ∧
      out.values = if 0 < b then divremDigits b v.values.length n.val
        else negDigits b v.values.length n.val := by
  dsimp only
  let conv := JInt.convert IntTy.i64.name .i64
  let tz := fun (b : JInt64) => (cttz_int b).val.toNat
  let mask := fun (x : JInt t) (k : Nat) (m : Int) => (band (shr_Int x (lit .i64 k)) (lit t m)).val
  let div' := fun (x : JInt t) b => (divrem x.val b).map (fun qr => (lit t qr.1, qr.2))
  let fld' := fun (x : JInt t) b => (fldmod x.val b).map (fun qr => (lit t qr.1, qr.2))
  let test := ispow2_Integer bigOps.value bigOps.countOnes b && decide (n.val ≥ 0) && true &&
    decide (b ≤ IntTy.max .i64)
  have hdom : ¬ (bigOps.value (bigOps.abs b)) < 2 := by
    change ¬ (b.natAbs : Int) < 2
    omega
  have hfast : test = true → ∃ e : Nat, 0 ≤ n.val ∧ b = 2 ^ e ∧
      tz (lit .i64 b) = e ∧ e < 64 := by
    intro h
    dsimp only [test] at h
    simp only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have hval : (lit .i64 b).val = b := lit_of_fits hfit
    have hpos : 0 < b := by
      have hh := h.1.1
      unfold ispow2_Integer at hh
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      exact hh.1
    obtain ⟨e, he, htz, hl⟩ := power (lit .i64 b) (by omega) (by simpa only [hval] using hfit)
      (ispow h.1.1)
    rw [hval] at he htz
    exact ⟨e, h.1.2, he, htz, hl⟩
  have hm (e j : Nat) (hn : 0 ≤ n.val) (he : b = 2 ^ e) (ht : tz (lit .i64 b) = e)
      (hl : e < 64) (hj : j < v.values.length) :
      mask n (tz (lit .i64 b) * j) ((lit .i64 b).val - 1) =
        n.val / (2 : Int) ^ (e * j) % 2 ^ e := by
    rw [ht, lit_of_fits hfit, he]
    exact shift_mask n hn e j hl (by omega)
  obtain ⟨out, hrun⟩ := fill_total Subtype.val bigOps false 0 true conv tz mask div' fld'
    Subtype.val Int.neg fldmod pure n b v hdom rfl (fun _ => True) trivial
    (by
      intro h x _
      exact ⟨lit t (x.val.tdiv b), x.val.tmod b, x.val.tmod b,
        by simp only [div', hdiv h x.val, Except.map], rfl, trivial⟩)
    (by
      intro h
      change ¬ 0 < b at h
      exact ⟨lit t (n.val / (-b)), n.val % (-b), n.val % (-b),
        by
          change (fldmod n.val (-b)).map _ = _
          rw [hfloor (by omega) n.val]
          rfl, rfl⟩)
    (by
      intro h x
      change ¬ 0 < b at h
      exact ⟨x / (-b), x % (-b), x % (-b), hfloor (by omega) x, rfl⟩)
    (fun _ => ⟨lit .i64 b, convert_ok _ _ hfit, fun _ _ => ⟨_, rfl⟩⟩)
  have hv := fill_values Subtype.val bigOps false 0 true conv tz mask div' fld'
    Subtype.val Int.neg fldmod pure id id n b v out
    (by change ¬ (b.natAbs : Int) < 2 → b ≠ 0; omega)
    (fun _ _ h => (Except.ok.inj h).symm)
    (by
      intro hp x q d h
      change 0 < b at hp
      simp only [div', hdiv hp x.val, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact Prod.ext (lit_of_fits (fits_between x (tdiv_between x.val b hp))) rfl)
    (by
      intro _ hn q d h
      change b < 0 at hn
      change (fldmod n.val (-b)).map _ = _ at h
      simp only [hfloor hn n.val, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hf := (floor_bounds n (-b) (by omega)).1
      simp only [id_eq, lit_of_fits hf]
      rfl)
    (by
      intro _ hn x q d h
      change b < 0 at hn
      change fldmod x (-b) = _ at h
      rw [hfloor hn x] at h
      cases h
      rfl)
    (by
      intro h y hy
      obtain ⟨e, hn, he, ht, hl⟩ := hfast h
      have heq : y = lit .i64 b := Except.ok.inj (hy.symm.trans (convert_ok _ _ hfit))
      subst y
      exact ⟨e, hn, he, fun j hj => hm e j hn he ht hl hj⟩)
    hrun
  refine ⟨out, hrun, hv.2.1, ?_⟩
  have hvals := hv.2.2
  rw [List.map_id] at hvals
  change out.values = (if 0 < b then divremDigits b v.values.length n.val
    else negDigits b v.values.length n.val) at hvals
  exact hvals

end JuliaLean.Proofs.base.intfuncs.DigitsRTierHelpers
