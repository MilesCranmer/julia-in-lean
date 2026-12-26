import JuliaLean.Proofs.Compiler.src.inferencestate.TryCatchBasic

/-!
`TwoPhaseDefUseMap` against plain lists of uses: `count!` for every use, `complete!`, then
`push!(tpdum[def], use)` for every use give each definition its uses in order.
-/

namespace JuliaLean.Proofs.Compiler.src.inferencestate

open JuliaLean.Compiler.ssair JuliaLean.Compiler.inferencestate

/-- The uses of `d` among the pairs of a definition and a use, in order. -/
def usesOf (ps : List (Int × Int)) (d : Int) : List Int := (ps.filter (·.1 == d)).map (·.2)

/-- Count all uses, `complete!` the map, and enter all uses. -/
def buildMap (n : Nat) (ps : List (Int × Int)) : JM TPDUM := do
  let t ← ps.foldlM (fun t p => t.count! p.1) (TPDUM.new n)
  let t ← t.complete!
  ps.foldlM (fun t p => t.push p.1 p.2) t

/-- `tpdum[d]` is the list of the uses of `d`, for all definitions in `1:n` and uses other than 0. -/
def DefUseSpec : Prop :=
  ∀ (n : Nat) (ps : List (Int × Int)), (∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ n ∧ p.2 ≠ 0) →
    ∃ t, buildMap n ps = .ok t ∧ ∀ d : Int, 1 ≤ d → d ≤ n → t.uses d = .ok (usesOf ps d)

/-- `kill_def_use!(tpdum, d, u)` removes the use `u` of `d`, and leaves the other uses. -/
def KillRemovesOneUse : Prop :=
  ∀ (n : Nat) (ps : List (Int × Int)) (d u : Int),
    (∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ n ∧ p.2 ≠ 0) → ps.Nodup → (d, u) ∈ ps →
    ∃ t t', buildMap n ps = .ok t ∧ t.kill! d u = .ok t' ∧ t'.uses d = .ok ((usesOf ps d).erase u)

theorem usesOf_append (ps qs : List (Int × Int)) (d : Int) :
    usesOf (ps ++ qs) d = usesOf ps d ++ usesOf qs d := by simp [usesOf]

theorem usesOf_cons (p : Int × Int) (ps : List (Int × Int)) (d : Int) :
    usesOf (p :: ps) d = if p.1 = d then p.2 :: usesOf ps d else usesOf ps d := by
  simp only [usesOf, List.filter_cons, beq_iff_eq]
  split <;> rfl

/-! ### Counting -/

theorem countAll_spec (n : Nat) : ∀ (ps : List (Int × Int)) (t : TPDUM), t.complete = false →
    t.ssaUses.size = n → (∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ n) →
    ∃ t', ps.foldlM (fun t p => t.count! p.1) t = .ok t' ∧ t'.complete = false ∧ t'.ssaUses.size = n ∧
      ∀ d x, at? t.ssaUses d = some x → at? t'.ssaUses d = some (x + (usesOf ps d).length)
  | [], t, hc, hn, _ => ⟨t, rfl, hc, hn, fun d x h => by simpa [usesOf] using h⟩
  | p :: ps, t, hc, hn, h => by
    obtain ⟨x, hx⟩ := at?_of_range (a := t.ssaUses) (i := p.1)
      (by rw [hn]; exact h p (List.mem_cons_self ..))
    obtain ⟨a, e, z, g, -⟩ := aset_some (x + 1) hx
    obtain ⟨t', h1, h2, h3, h4⟩ := countAll_spec n ps { t with ssaUses := a } hc (z.trans hn)
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    refine ⟨t', ?_, h2, h3, fun d y hy => ?_⟩
    · have h5 : t.count! p.1 = .ok { t with ssaUses := a } := by
        simp only [TPDUM.count!, hc, Bool.false_eq_true, ite_false, aget_some hx, bind, Except.bind, e]
        rfl
      simp only [List.foldlM_cons, h5, bind, Except.bind]
      exact h1
    · rw [usesOf_cons]
      by_cases hd : p.1 = d
      · subst hd
        rw [hx] at hy; cases hy
        rw [h4 p.1 (x + 1) (by show at? a _ = _; rw [g, ite_eq_left rfl]), ite_eq_left rfl]
        simp only [List.length_cons]; congr 1; omega
      · rw [h4 d y (by show at? a _ = _; rw [g, ite_eq_right (Ne.symm hd)]; exact hy), ite_eq_right hd]

/-! ### The layout after `complete!` -/

/-- The uses of `d` take the `cnt d` places of `data` from `S d` on, one definition after the
other, `N` places in all. -/
structure Layout (n : Nat) (cnt : Int → Nat) (S : Int → Int) (N : Nat) : Prop where
  first : ∀ d : Int, 1 ≤ d → d ≤ n → 1 ≤ S d
  next : ∀ d : Int, 1 ≤ d → d < n → S (d + 1) = S d + cnt d
  last : 1 ≤ n → S n + cnt n = N + 1

theorem Layout.mono {n : Nat} {cnt : Int → Nat} {S : Int → Int} {N : Nat} (L : Layout n cnt S N)
    {d : Int} (hd : 1 ≤ d) : ∀ k : Nat, d + 1 + k ≤ n → S d + cnt d ≤ S (d + 1 + k)
  | 0, h => by rw [Int.natCast_zero, Int.add_zero, L.next d hd (by omega)]; exact Int.le_refl _
  | k + 1, h => by
    have h1 := L.mono hd k (by omega)
    have h2 := L.next (d + 1 + k) (by omega) (by omega)
    have h3 : d + 1 + ((k + 1 : Nat) : Int) = d + 1 + k + 1 := by omega
    rw [h3, h2]; omega

/-- The places of two definitions do not overlap. -/
theorem Layout.lt {n : Nat} {cnt : Int → Nat} {S : Int → Int} {N : Nat} (L : Layout n cnt S N)
    {d d' : Int} (hd : 1 ≤ d) (h : d < d') (hn : d' ≤ n) : S d + cnt d ≤ S d' := by
  have := L.mono hd (d' - d - 1).toNat (by omega)
  have h2 : d + 1 + ((d' - d - 1).toNat : Int) = d' := by omega
  rwa [h2] at this

theorem Layout.le {n : Nat} {cnt : Int → Nat} {S : Int → Int} {N : Nat} (L : Layout n cnt S N)
    {d : Int} (hd : 1 ≤ d) (hn : d ≤ n) : S d + cnt d ≤ N + 1 := by
  have hl := L.last (by omega)
  by_cases h : d = n
  · rw [h]; omega
  · have := L.lt hd (by omega : d < n) (Int.le_refl _); omega

theorem completeStarts_spec : ∀ (l : List Int) (c : Int),
    (completeStarts c l).1.length = l.length ∧ (completeStarts c l).2 = c + l.sum ∧
    ∀ i, i < l.length → (completeStarts c l).1[i]? = some (c + 1 + (l.take i).sum)
  | [], c => by simp [completeStarts]
  | x :: l, c => by
    obtain ⟨h1, h2, h3⟩ := completeStarts_spec l (c + x)
    refine ⟨by simp [completeStarts, h1], by simp only [completeStarts, h2, List.sum_cons]; omega, ?_⟩
    intro i hi
    cases i with
    | zero => simp [completeStarts]
    | succ i =>
      simp only [completeStarts, List.getElem?_cons_succ, List.take_succ_cons, List.sum_cons]
      rw [h3 i (by simpa using hi)]; congr 1; omega

theorem sum_nonneg : ∀ l : List Int, (∀ x ∈ l, 0 ≤ x) → 0 ≤ l.sum
  | [], _ => by simp
  | x :: l, h => by
    have := sum_nonneg l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x (List.mem_cons_self ..)
    simp only [List.sum_cons]; omega

theorem at?_getElem {α : Type} {a : Array α} {i : Nat} (h : i < a.size) :
    at? a ((i : Int) + 1) = some a[i] := by
  have h1 : ((i : Int) + 1 - 1).toNat = i := by omega
  simp only [at?, h1]
  rw [ite_eq_left (by omega), Array.getElem?_eq_getElem h]

/-- What holds when the uses `ps` are entered. -/
structure Filled (n : Nat) (cnt : Int → Nat) (S : Int → Int) (N : Nat) (ps : List (Int × Int))
    (t : TPDUM) : Prop where
  complete : t.complete = true
  sizeS : t.ssaUses.size = n
  sizeD : t.data.size = N
  starts : ∀ d : Int, 1 ≤ d → d ≤ n → at? t.ssaUses d = some (S d)
  data : ∀ d : Int, 1 ≤ d → d ≤ n → ∀ k : Nat, k < cnt d →
    at? t.data (S d + k) = some ((usesOf ps d)[k]?.getD 0)

theorem complete_spec {n : Nat} {cnt : Int → Nat} {t : TPDUM} (hn : t.ssaUses.size = n)
    (hc : ∀ d : Int, 1 ≤ d → d ≤ n → at? t.ssaUses d = some (cnt d : Int)) :
    ∃ t' S N, t.complete! = .ok t' ∧ Layout n cnt S N ∧ Filled n cnt S N [] t' := by
  obtain ⟨l, hl⟩ : ∃ l, t.ssaUses.toList = l := ⟨_, rfl⟩
  have hla : t.ssaUses = l.toArray := by rw [← hl]
  have hlen : l.length = n := by rw [← hn, hla]; simp
  obtain ⟨h1, h2, h3⟩ := completeStarts_spec l 0
  have hget : ∀ i (h : i < l.length), l[i] = (cnt ((i : Int) + 1) : Int) := by
    intro i h
    have := hc ((i : Int) + 1) (by omega) (by omega)
    rw [hla, at?_getElem (by simpa using h)] at this
    simpa using Option.some.inj this
  have hnn : ∀ x ∈ l, 0 ≤ x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [hget i (by omega)]; omega
  have hsum := sum_nonneg _ hnn
  have hneg : ¬ (completeStarts 0 l).2 < 0 := by omega
  let S : Int → Int := fun d => 1 + (l.take (d - 1).toNat).sum
  have step : ∀ i (h : i < l.length), (l.take (i + 1)).sum = (l.take i).sum + l[i] := by
    intro i h
    rw [List.take_add_one, List.getElem?_eq_getElem h]
    simp only [Option.toList, List.sum_append, List.sum_cons, List.sum_nil]; omega
  refine ⟨⟨(completeStarts 0 l).1.toArray, Array.replicate (completeStarts 0 l).2.toNat 0, true⟩, S,
    (completeStarts 0 l).2.toNat, ?_, ⟨fun d _ _ => ?_, fun d h h' => ?_, fun h => ?_⟩,
    ⟨rfl, by simp [h1, hlen], by simp, fun d h h' => ?_, fun d h h' k hk => ?_⟩⟩
  · simp only [TPDUM.complete!, hl, hneg, ite_false, bind, Except.bind]; rfl
  · have := sum_nonneg (l.take (d - 1).toNat) fun x hx => hnn x (List.mem_of_mem_take hx)
    show 1 ≤ 1 + _; omega
  · show 1 + _ = 1 + _ + _
    have h4 : (d + 1 - 1).toNat = (d - 1).toNat + 1 := by omega
    rw [h4, step _ (by omega), hget _ (by omega)]
    have h5 : (((d - 1).toNat : Nat) : Int) + 1 = d := by omega
    rw [h5]; omega
  · show 1 + _ + _ = _
    have h4 := step (n - 1) (by omega)
    rw [hget _ (by omega), show n - 1 + 1 = l.length by omega, List.take_length] at h4
    have h5 : ((n - 1 : Nat) : Int) + 1 = n := by omega
    have h6 : ((n : Int) - 1).toNat = n - 1 := by omega
    rw [h5] at h4; rw [h6]; omega
  · have h4 := h3 (d - 1).toNat (by omega)
    simp only [at?, h, ite_true, List.getElem?_toArray, h4]
    show some _ = some (1 + _); congr 1
  · have h4 : S d + cnt d ≤ l.sum + 1 := by
      have h5 := step (d - 1).toNat (by omega)
      rw [hget _ (by omega)] at h5
      have h6 : (((d - 1).toNat : Nat) : Int) + 1 = d := by omega
      rw [h6] at h5
      have h7 := sum_nonneg (l.drop ((d - 1).toNat + 1)) fun x hx => hnn x (List.mem_of_mem_drop hx)
      have h8 : l.sum = (l.take ((d - 1).toNat + 1)).sum + (l.drop ((d - 1).toNat + 1)).sum := by
        rw [← List.sum_append, List.take_append_drop]
      show 1 + _ + _ ≤ _; omega
    have h5 := sum_nonneg (l.take (d - 1).toNat) fun x hx => hnn x (List.mem_of_mem_take hx)
    have h6 : 1 ≤ S d := by show 1 ≤ 1 + _; omega
    have h7 : (S d + k - 1).toNat < (completeStarts 0 l).2.toNat := by omega
    simp only [at?, Array.getElem?_replicate, h7, ite_true]
    rw [ite_eq_left (by omega)]; simp [usesOf]

/-! ### Reading and entering uses -/

theorem irange_eq (a : Int) (c : Nat) : irange a (a + c - 1) = (List.range' 0 c).map fun k : Nat => a + (k : Int) := by
  have : (a + c - 1 - a + 1).toNat = c := by omega
  rw [irange, this, List.range_eq_range']

theorem countUses_spec {data : Array Int} {a : Int} {U : List Int} (hU : ∀ u ∈ U, u ≠ 0) {c : Nat}
    (hd : ∀ k : Nat, k < c → at? data (a + k) = some (U[k]?.getD 0)) (hc : U.length ≤ c) :
    ∀ m j, j + m = c → j ≤ U.length →
      countUses data ((List.range' j m).map fun k : Nat => a + (k : Int)) = .ok ((U.length : Int) - j)
  | 0, j, h, h' => by simp only [List.range'_zero, List.map_nil, countUses]
                      show Except.ok (0 : Int) = _; congr 1; omega
  | m + 1, j, h, h' => by
    simp only [List.range'_succ, List.map_cons, countUses, aget_some (hd j (by omega)), bind, Except.bind]
    by_cases hj : j < U.length
    · have h1 : U[j]?.getD 0 = U[j] := by simp [hj]
      have h2 : (U[j] == 0) = false := by simpa using hU _ (List.getElem_mem hj)
      simp only [h1, h2, Bool.false_eq_true, ite_false, countUses_spec hU hd hc m (j + 1) (by omega) (by omega)]
      show Except.ok _ = _; congr 1; omega
    · have h1 : U[j]?.getD 0 = 0 := by simp [show U[j]? = none by simp; omega]
      simp only [h1, beq_self_eq_true, ite_true]
      show Except.ok (0 : Int) = _; congr 1; omega

section
variable {n : Nat} {cnt : Int → Nat} {S : Int → Int} {N : Nat} {ps : List (Int × Int)} {t : TPDUM}

theorem Filled.getindex (L : Layout n cnt S N) (F : Filled n cnt S N ps t) {d : Int} (h : 1 ≤ d)
    (h' : d ≤ n) (hU : ∀ u ∈ usesOf ps d, u ≠ 0) (hc : (usesOf ps d).length ≤ cnt d) :
    t.getindex d = .ok ⟨t.data, (usesOf ps d).length, S d⟩ := by
  have hr : t.range d = .ok (S d, S d + cnt d - 1) := by
    simp only [TPDUM.range, aget_some (F.starts d h h'), bind, Except.bind, F.sizeS]
    by_cases hd : d = n
    · have := L.last (by omega)
      have hb : (d == (n : Int)) = true := by simpa using hd
      simp only [hb, ite_true, F.sizeD]
      show Except.ok (S d, (N : Int)) = _
      rw [hd]; congr 2; omega
    · have hb : (d == (n : Int)) = false := by simpa using hd
      simp only [hb, Bool.false_eq_true, ite_false, aget_some (F.starts (d + 1) (by omega) (by omega)),
        L.next d h (by omega)]
      rfl
  have := countUses_spec hU (F.data d h h') hc (cnt d) 0 (by omega) (by omega)
  simp only [TPDUM.getindex, F.complete, hr, bind, Except.bind, irange_eq, this]
  simp [pure, Except.pure]

theorem Filled.push (L : Layout n cnt S N) (F : Filled n cnt S N ps t) {d u : Int} (h : 1 ≤ d)
    (h' : d ≤ n) (hU : ∀ u ∈ usesOf ps d, u ≠ 0) (hc : (usesOf ps d).length < cnt d) :
    ∃ t', t.push d u = .ok t' ∧ Filled n cnt S N (ps ++ [(d, u)]) t' := by
  obtain ⟨a, e, z, g, -⟩ := aset_some u (F.data d h h' _ hc)
  have h1 : S d + (((usesOf ps d).length : Int) + 1) - 1 = S d + (usesOf ps d).length := by omega
  refine ⟨{ t with data := a }, ?_, ⟨F.complete, F.sizeS, z.trans F.sizeD, F.starts, fun d' h2 h3 k hk => ?_⟩⟩
  · simp only [TPDUM.push, F.getindex L h h' hU (by omega), bind, Except.bind, TPView.push, h1, e]; rfl
  · show at? a _ = _
    rw [g, usesOf_append]
    by_cases hd : d' = d
    · subst hd
      have : usesOf [(d', u)] d' = [u] := by simp [usesOf]
      rw [this]
      by_cases hk' : k = (usesOf ps d').length
      · subst hk'; rw [ite_eq_left rfl]; simp
      · rw [ite_eq_right (by omega), F.data d' h2 h3 k hk]
        congr 1
        by_cases h4 : k < (usesOf ps d').length
        · rw [List.getElem?_append_left h4]
        · rw [List.getElem?_append_right (by omega)]
          have h5 : (usesOf ps d')[k]? = none := by simp; omega
          have h6 : [u][k - (usesOf ps d').length]? = none := by simp; omega
          rw [h5, h6]
    · have : usesOf [(d, u)] d' = [] := by simp [usesOf, Ne.symm hd]
      rw [this, List.append_nil, ite_eq_right, F.data d' h2 h3 k hk]
      rcases Int.lt_or_gt_of_ne hd with h4 | h4
      · have := L.lt h2 h4 h'; omega
      · have := L.lt h h4 h3; omega

theorem mapM_ok {α β : Type} {f : α → JM β} {g : α → β} : ∀ l : List α, (∀ x ∈ l, f x = .ok (g x)) →
    l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.mapM_cons, h x (List.mem_cons_self ..), bind, Except.bind,
      mapM_ok l fun y hy => h y (List.mem_cons_of_mem _ hy), List.map_cons]
    rfl

theorem Filled.uses (L : Layout n cnt S N) (F : Filled n cnt S N ps t) {d : Int} (h : 1 ≤ d)
    (h' : d ≤ n) (hU : ∀ u ∈ usesOf ps d, u ≠ 0) (hc : (usesOf ps d).length ≤ cnt d) :
    t.uses d = .ok (usesOf ps d) := by
  simp only [TPDUM.uses, F.getindex L h h' hU hc, bind, Except.bind]
  have hr : irange 1 ((usesOf ps d).length : Int) =
      (List.range (usesOf ps d).length).map fun k : Nat => 1 + (k : Int) := by
    have : (((usesOf ps d).length : Int) - 1 + 1).toNat = (usesOf ps d).length := by omega
    rw [irange, this]
  rw [hr, mapM_ok (g := fun i => (usesOf ps d)[(i - 1).toNat]?.getD 0)]
  · congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    have : (1 + (i : Int)).toNat - 1 = i := by omega
    simp [this, h2]
  · intro i hi
    simp only [List.mem_map, List.mem_range] at hi
    obtain ⟨k, hk, rfl⟩ := hi
    have h1 : 1 ≤ 1 + (k : Int) ∧ 1 + (k : Int) ≤ (usesOf ps d).length := by omega
    have h2 : S d + (1 + (k : Int)) - 1 = S d + k := by omega
    have h3 : (1 + (k : Int) - 1).toNat = k := by omega
    simp only [TPView.getindex, h1, and_self, ite_true, h2, aget_some (F.data d h h' k (by omega)), h3]
    rfl

theorem pushAll_spec (L : Layout n cnt S N) (hcnt : ∀ d, cnt d = (usesOf (ps : List (Int × Int)) d).length)
    (h : ∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ n ∧ p.2 ≠ 0) :
    ∀ (rest pre : List (Int × Int)) (t : TPDUM), ps = pre ++ rest → Filled n cnt S N pre t →
      ∃ t', rest.foldlM (fun t p => t.push p.1 p.2) t = .ok t' ∧ Filled n cnt S N ps t'
  | [], pre, t, he, F => ⟨t, rfl, by rw [he, List.append_nil]; exact F⟩
  | p :: rest, pre, t, he, F => by
    have hp := h p (by rw [he]; simp)
    have hlt : (usesOf pre p.1).length < cnt p.1 := by
      rw [hcnt, he, usesOf_append, usesOf_cons, ite_eq_left rfl]; simp
    have hU : ∀ u ∈ usesOf pre p.1, u ≠ 0 := by
      intro u hu
      simp only [usesOf, List.mem_map, List.mem_filter] at hu
      obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hu
      exact (h q (by rw [he]; exact List.mem_append_left _ hq)).2.2
    obtain ⟨t1, h1, F1⟩ := F.push (u := p.2) L hp.1 hp.2.1 hU hlt
    obtain ⟨t2, h2, F2⟩ := pushAll_spec L hcnt h rest (pre ++ [p]) t1 (by rw [he]; simp) F1
    exact ⟨t2, by simp only [List.foldlM_cons, h1, bind, Except.bind]; exact h2, F2⟩

end

theorem defUseSpec : DefUseSpec := by
  intro n ps h
  obtain ⟨t1, h1, -, h2, h3⟩ := countAll_spec n ps (TPDUM.new n) rfl (by simp [TPDUM.new])
    fun p hp => ⟨(h p hp).1, (h p hp).2.1⟩
  obtain ⟨t2, S, N, h4, L, F⟩ := complete_spec (cnt := fun d => (usesOf ps d).length) h2 (by
    intro d hd hd'
    have h5 : (d - 1).toNat < n := by omega
    have := h3 d 0 (by
      show at? (Array.replicate n 0) d = some 0
      simp only [at?, hd, ite_true, Array.getElem?_replicate, h5])
    simpa using this)
  obtain ⟨t3, h5, F'⟩ := pushAll_spec L (fun _ => rfl) h ps [] t2 rfl F
  refine ⟨t3, by simp only [buildMap, h1, h4, bind, Except.bind]; exact h5, fun d hd hd' => ?_⟩
  refine F'.uses L hd hd' (fun u hu => ?_) (Nat.le_refl _)
  simp only [usesOf, List.mem_map, List.mem_filter] at hu
  obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hu
  exact (h q hq).2.2

/-- Definition 1 has the use 5 and definition 2 the uses 6, 7 and 8. Killing the use 6 of 2 also
loses the use 8. -/
theorem killRemovesOneUse_refuted : ¬ KillRemovesOneUse := by
  intro h
  obtain ⟨t, t', h1, h2, h3⟩ := h 2 [(1, 5), (2, 6), (2, 7), (2, 8)] 2 6 (by decide) (by decide) (by decide)
  have e1 : buildMap 2 [(1, 5), (2, 6), (2, 7), (2, 8)] = .ok ⟨#[1, 2], #[5, 6, 7, 8], true⟩ := by rfl
  rw [e1] at h1; cases h1
  have e2 : TPDUM.kill! ⟨#[1, 2], #[5, 6, 7, 8], true⟩ 2 6 = .ok ⟨#[1, 2], #[5, 7, 0, 8], true⟩ := by rfl
  rw [e2] at h2; cases h2
  have e3 : TPDUM.uses ⟨#[1, 2], #[5, 7, 0, 8], true⟩ 2 = .ok [7] := by rfl
  rw [e3] at h3
  injection h3 with h3
  exact absurd h3 (by decide)

end JuliaLean.Proofs.Compiler.src.inferencestate
