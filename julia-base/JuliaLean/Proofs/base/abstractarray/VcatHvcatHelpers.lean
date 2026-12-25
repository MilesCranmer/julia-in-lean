import JuliaLean.base.abstractarray

namespace JuliaLean.Proofs.base.abstractarray.VcatHvcatHelpers

def PrefixEvents {E : Type} (valid : List E → E → Prop) (events : List E) : Prop :=
  ∀ before event after, events = before ++ event :: after → valid before event

theorem prefixEvents_nil {E : Type} (valid : List E → E → Prop) : PrefixEvents valid [] := by
  intro before event after h
  cases before <;> cases h
private theorem split_snoc {E : Type} (events : List E) (event : E)
    (before : List E) (current : E) (after : List E)
    (eq : events ++ [event] = before ++ current :: after) :
    (∃ rest, events = before ++ current :: rest) ∨
    (before = events ∧ current = event ∧ after = []) := by
  induction before generalizing events with
  | nil =>
      cases events with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at eq
          exact .inr ⟨rfl, eq.1.symm, eq.2.symm⟩
      | cons first rest =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at eq
          exact .inl ⟨rest, by rw [eq.1]; rfl⟩
  | cons head tail ih =>
      cases events with
      | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at eq
          cases tail <;> cases eq.2
      | cons first rest =>
          simp only [List.cons_append, List.cons.injEq] at eq
          cases eq.1
          rcases ih rest eq.2 with ⟨suffix, hs⟩ | ⟨hb, he, ha⟩
          · exact .inl ⟨suffix, congrArg (head :: ·) hs⟩
          · exact .inr ⟨congrArg (head :: ·) hb, he, ha⟩

theorem prefixEvents_snoc {E : Type} {valid : List E → E → Prop} {events : List E}
    {event : E} (prior : PrefixEvents valid events) (last : valid events event) :
    PrefixEvents valid (events ++ [event]) := by
  intro before current after eq
  rcases split_snoc events event before current after eq with ⟨rest, hs⟩ | ⟨rfl, rfl, _⟩
  · exact prior before current rest hs
  · exact last

theorem success_snoc {E : Type} {success : E → Prop} {events : List E} {event : E}
    (previous : ∀ e ∈ events, success e) (last : success event) :
    ∀ e ∈ events ++ [event], success e := by
  simp only [List.mem_append, List.mem_singleton]
  rintro e (he | rfl)
  · exact previous e he
  · exact last

theorem indexed_writes {m : Type → Type} [Monad m] [LawfulMonad m] {S : Type}
    (state : Nat → S) (body : Nat → S → m (ForInStep S)) (write : Nat → m Unit)
    (start count : Nat)
    (step : ∀ k ∈ List.range' start count,
      body k (state k) = (do write k; pure (.yield (state (k + 1))))) :
    (do let _ ← forIn (List.range' start count) (state start) body; pure () : m Unit) =
      (do for k in List.range' start count do write k : m Unit) := by
  induction count generalizing start with
  | zero => simp only [List.range'_zero, List.forIn_nil, pure_bind]
  | succ count ih =>
      rw [List.range'_succ]
      have first := step start (by rw [List.range'_succ]; exact List.mem_cons_self ..)
      have tail := ih (start + 1) (fun k hk =>
        step k (by rw [List.range'_succ]; exact List.mem_cons_of_mem _ hk))
      simp only [List.forIn_cons, first, bind_assoc, pure_bind]
      rw [tail]

theorem mixed_index {r c : Nat} (d i j : Nat) (hc : 0 < c)
    (hi : i < r) (hj : j < c) :
    let k := d * (r * c) + i * c + j
    k / (r * c) = d ∧ k % (r * c) / c = i ∧ k % c = j := by
  let p := i * c + j
  have inner : p < r * c := by
    have hp := Nat.mul_le_mul_right c (show i + 1 ≤ r by omega)
    rw [Nat.succ_mul] at hp
    dsimp only [p]
    omega
  have kr : d * (r * c) + i * c + j = p + d * (r * c) := by dsimp only [p]; omega
  dsimp only
  rw [kr, Nat.add_mul_div_right _ _ (Nat.mul_pos (by omega) hc),
    Nat.div_eq_of_lt inner, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt inner]
  have pc : p = j + i * c := by dsimp only [p]; omega
  have kc : p + d * (r * c) = j + (d * r + i) * c := by
    dsimp only [p]
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  rw [kc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj, pc,
    Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt hj, Nat.zero_add]
  exact ⟨rfl, rfl, rfl⟩

theorem mixed_decompose (r c k : Nat) :
    k = k / (r * c) * (r * c) + k % (r * c) / c * c + k % c := by
  have outer := Nat.mod_add_div k (r * c)
  have inner := Nat.mod_add_div (k % (r * c)) c
  rw [Nat.mod_mul_left_mod] at inner
  rw [Nat.mul_comm (r * c)] at outer
  rw [Nat.mul_comm c] at inner
  omega

theorem mixed_next {r c k : Nat} (hr : 0 < r) (hc : 0 < c) :
    let d := k / (r * c)
    let i := k % (r * c) / c
    let j := k % c
    let next := if j + 1 < c then (d, i, j + 1) else
      if i + 1 < r then (d, i + 1, 0) else (d + 1, 0, 0)
    ((k + 1) / (r * c), (k + 1) % (r * c) / c, (k + 1) % c) = next := by
  let d := k / (r * c)
  let i := k % (r * c) / c
  let j := k % c
  have decomp : k = d * (r * c) + i * c + j := mixed_decompose r c k
  have hi : i < r := by
    apply (Nat.div_lt_iff_lt_mul hc).mpr
    exact Nat.mod_lt _ (Nat.mul_pos hr hc)
  have hj : j < c := Nat.mod_lt _ hc
  change _ = if j + 1 < c then (d, i, j + 1) else
    if i + 1 < r then (d, i + 1, 0) else (d + 1, 0, 0)
  split
  · rename_i h
    have key : k + 1 = d * (r * c) + i * c + (j + 1) := by omega
    have result := mixed_index d i (j + 1) hc hi h
    rw [key, result.1, result.2.1, result.2.2]
  · rename_i h
    have carry : j + 1 = c := by omega
    split
    · rename_i h'
      have key : k + 1 = d * (r * c) + (i + 1) * c + 0 := by
        rw [Nat.succ_mul]
        omega
      have result := mixed_index d (i + 1) 0 hc h' hc
      rw [key, result.1, result.2.1, result.2.2]
    · rename_i h'
      have carryRow : i + 1 = r := by omega
      have key : k + 1 = (d + 1) * (r * c) + 0 * c + 0 := by
        have block : r * c = i * c + c := by rw [← carryRow, Nat.succ_mul]
        rw [Nat.succ_mul]
        simp only [Nat.zero_mul, Nat.add_zero]
        omega
      have result := mixed_index (d + 1) 0 0 hc hr hc
      rw [key, result.1, result.2.1, result.2.2]

theorem trace_chunks {K S E Error : Type} (key : Nat → K) (state : Nat → S)
    (body : K → S → StateT (List E) (Except Error) (ForInStep S)) (emit : Nat → E)
    (base stride start count : Nat) (log : List E)
    (step : ∀ k, start ≤ k → k < start + count → ∀ prior,
      (body (key k) (state k)).run prior = .ok
        (.yield (state (k + 1)), prior ++ (List.range' (base + k * stride) stride).map emit)) :
    (forIn ((List.range' start count).map key) (state start) body :
      StateT (List E) (Except Error) S).run log =
      .ok (state (start + count), log ++ (List.range' (base + start * stride) (count * stride)).map emit) := by
  induction count generalizing start log with
  | zero =>
      simp only [List.range'_zero, List.map_nil, List.forIn_nil, Nat.add_zero, Nat.zero_mul,
        List.append_nil]
      rfl
  | succ count ih =>
      have first := step start (by omega) (by omega) log
      have rest := ih (start + 1) (log ++ (List.range' (base + start * stride) stride).map emit)
        (fun k lo hi => step k (by omega) (by omega))
      have nextStart : base + (start + 1) * stride = base + start * stride + stride := by
        rw [Nat.succ_mul]
        omega
      have allCount : stride + count * stride = (count + 1) * stride := by
        rw [Nat.succ_mul]
        omega
      have append : (List.range' (base + start * stride) stride).map emit ++
          (List.range' (base + (start + 1) * stride) (count * stride)).map emit =
          (List.range' (base + start * stride) ((count + 1) * stride)).map emit := by
        rw [nextStart, ← List.map_append, List.range'_append_1, allCount]
      simp only [List.range'_succ, List.map_cons, List.forIn_cons]
      have bindRun {A B : Type} (x : StateT (List E) (Except Error) A)
          (f : A → StateT (List E) (Except Error) B) (a : A) (after : List E)
          (h : x.run log = .ok (a, after)) :
          (x >>= f).run log = (f a).run after := by
        show (StateT.bind x f) log = _
        unfold StateT.bind
        change x.run log >>= _ = _
        rw [h]
        rfl
      rw [bindRun _ _ _ _ first, rest, List.append_assoc, append,
        show start + 1 + count = start + (count + 1) by omega]

end JuliaLean.Proofs.base.abstractarray.VcatHvcatHelpers
