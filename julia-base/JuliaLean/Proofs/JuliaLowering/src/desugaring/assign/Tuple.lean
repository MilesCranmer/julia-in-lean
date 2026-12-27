import JuliaLean.JuliaLowering.src.desugaring.assign.Semantics

/-!
`tuple_to_assignments` for `(l1, ..., ln) = (r1, ..., rn)` without splats, for any length and any
targets and values: the statements do the same as evaluating the right side first and then
assigning from left to right.

The states of the two programs differ only in the temporaries. `erase` removes them.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.desugaring.assign

open JuliaLean.JuliaLowering.desugar

/-! ### The meaning -/

/-- The values of `es`, from left to right. -/
def valuesOf (n : Nat) (env : Env) : List Ex → Run (List V)
  | [] => return []
  | e :: es => do
    let v ← eval n env e
    return v :: (← valuesOf n env es)

/-- `l1 = v1; l2 = v2; ...` -/
def assignAll (n : Nat) (env : Env) : List Ex → List V → Run Unit
  | l :: ls, v :: vs => do
    assignTo (eval n) 20 env l v
    assignAll n env ls vs
  | _, _ => return ()

/-- `(l1, ..., ln) = (r1, ..., rn)`: first the values, then the assignments. The value is the
tuple. -/
def rightThenLeft (n : Nat) (env : Env) (ls rs : List Ex) : Run V := do
  let vs ← valuesOf n env rs
  assignAll n env ls vs
  return .tup vs

/-- An outcome without the temporaries. -/
def erase (r : O α × W) : O α × W := (r.1, { r.2 with ssa := [] })

/-- `m` does not read or write temporaries. This holds for every expression of the source. -/
def Blind (m : Run α) : Prop :=
  ∀ w t, m { w with ssa := t } = ((m w).1, { (m w).2 with ssa := t })

/-- The targets and the values are not splats, and do not use temporaries. -/
def Plain (n : Nat) (env : Env) (ls rs : List Ex) : Prop :=
  (∀ l ∈ ls, isSplat l = false ∧ ∀ v, Blind (assignTo (eval n) 20 env l v)) ∧
  (∀ r ∈ rs, isSplat r = false ∧ isSsa r = false ∧ Blind (eval n env r))

/-- `tuple_to_assignments` gives a program that does what the source says: the same result, the same
exception, the same log and the same variables and objects at the end. -/
def TupleInOrder : Prop :=
  ∀ (n : Nat) (env : Env) (ls rs : List Ex) (s : St), 2 ≤ n → env.used = true →
    ls.length = rs.length → Plain n env ls rs →
    ∃ e s', tupleToAssignments ls rs s = .ok (e, s') ∧
      ∀ w, erase (eval (n + 2) env e w) = erase (rightThenLeft n env ls rs w)

/-! ### `Run` -/

instance : LawfulMonad Run := LawfulMonad.mk'
  (id_map := fun x => by
    funext w; simp only [Functor.map]; cases x w with | mk o w' => cases o <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => by
    funext w; simp only [bind]; cases h : x w with | mk o w' => cases o <;> simp)

theorem bind_eq (x : Run α) (f : α → Run β) (w : W) : (x >>= f) w = match x w with
    | (.val a, w) => f a w
    | (.brk l, w) => (.brk l, w)
    | (.thr, w) => (.thr, w)
    | (.stuck, w) => (.stuck, w)
    | (.fuel, w) => (.fuel, w) := rfl

theorem Blind.pure (a : α) : Blind (Pure.pure a : Run α) := fun _ _ => rfl

theorem Blind.bind {m : Run α} {f : α → Run β} (hm : Blind m) (hf : ∀ a, Blind (f a)) :
    Blind (m >>= f) := by
  intro w t
  simp only [bind_eq, hm w t]
  cases h : m w with | mk o w' => cases o <;> simp [hf _ w' t]

theorem Blind.erase {m : Run α} (hm : Blind m) (w : W) (t : List (Nat × V)) :
    erase (m { w with ssa := t }) = erase (m w) := by
  simp [hm w t, assign.erase]

theorem Blind.valuesOf {n env} : ∀ {rs : List Ex}, (∀ r ∈ rs, Blind (eval n env r)) →
    Blind (valuesOf n env rs)
  | [], _ => .pure _
  | r :: rs, h => .bind (h r (by simp)) fun _ =>
      .bind (Blind.valuesOf fun r hr => h r (by simp [hr])) fun _ => .pure _

theorem Blind.assignAll {n env} : ∀ {ls : List Ex} {vs : List V},
    (∀ l ∈ ls, ∀ v, Blind (assignTo (eval n) 20 env l v)) → Blind (assignAll n env ls vs)
  | [], _, _ => .pure _
  | _ :: _, [], _ => .pure _
  | l :: ls, v :: vs, h => .bind (h l (by simp) v) fun _ =>
      Blind.assignAll fun l hl => h l (by simp [hl])

/-! ### Temporaries -/

/-- The value of a temporary, or of a literal that needs none. -/
def tmpVal (ssa : List (Nat × V)) : Ex → Option V
  | .mk (.ssa i) _ => ssa.lookup i
  | .mk (.int n) _ => some (.int n)
  | .mk (.bool b) _ => some (.bool b)
  | .mk (.symbol x) _ => some (.sym x)
  | .mk (.fn _ f) _ => some (.fn f)
  | _ => none

theorem eval_tmp {t : Ex} {v : V} {w : W} (n : Nat) (env : Env) (h : tmpVal w.ssa t = some v) :
    eval (n + 1) env t w = (.val v, w) := by
  unfold tmpVal at h
  split at h
  · rename_i i _
    show ((getW >>= fun w => match w.ssa.lookup i with
      | some v => return v
      | none => stuck) : Run V) w = _
    simp only [bind_eq, getW, h]
    rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h

theorem isSplat_tmp {t : Ex} {v : V} {ssa} (h : tmpVal ssa t = some v) : isSplat t = false := by
  unfold tmpVal at h
  split at h <;> first | rfl | cases h

theorem evalSeq_cons (ev : Eval) (env : Env) (e : Ex) {es : List Ex} (h : es ≠ []) :
    evalSeq ev env (e :: es) = ev { env with used := false } e >>= fun _ => evalSeq ev env es := by
  cases es with
  | nil => exact absurd rfl h
  | cons => rfl

theorem eval_assign {env : Env} (hu : env.used = true) (n : Nat) (l r : Ex) :
    eval (n + 1) { env with used := false } (assign l r) =
      (do let v ← eval n env r; assignTo (eval n) 20 env l v; return v) := by
  have : { env with used := true } = env := by cases env; simp_all
  show (do let v ← eval n { env with used := true } r
           assignTo (eval n) 20 { env with used := true } l v; return v) = _
  rw [this]

/-- The right sides that need no temporary. -/
def literal : K → Bool
  | .int _ | .bool _ | .symbol _ | .fn .top _ | .fn .core _ => true
  | _ => false

theorem literal_val {r : Ex} (h : literal r.k = true) : ∃ v, ∀ ssa, tmpVal ssa r = some v := by
  cases r with | mk k cs =>
  simp only [Ex.k] at h
  unfold literal at h
  split at h <;> first | exact ⟨_, fun _ => rfl⟩ | cases h

theorem rhsTmps_literal {r : Ex} {rs : List Ex} {s s' : St} {S T : List Ex}
    (hs : isSplat r = false) (h : literal r.k = true) (hrs : rhsTmps rs s = .ok ((S, T), s')) :
    rhsTmps (r :: rs) s = .ok ((S, r :: T), s') := by
  cases r with | mk k cs =>
  simp only [Ex.k] at h
  unfold literal at h
  split at h <;>
    first
    | cases h; done
    | simp [rhsTmps, hs, Ex.k, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, hrs]

theorem rhsTmps_temp {r : Ex} {rs : List Ex} {s s' : St} {S T : List Ex}
    (hs : isSplat r = false) (hv : isSsa r = false) (h : literal r.k = false)
    (hrs : rhsTmps rs { s with nextSsa := s.nextSsa + 1 } = .ok ((S, T), s')) :
    rhsTmps (r :: rs) s =
      .ok ((assign (lf (.ssa s.nextSsa)) r :: S, lf (.ssa s.nextSsa) :: T), s') := by
  have he : emitAssignTmp r s = .ok (([assign (lf (.ssa s.nextSsa)) r], lf (.ssa s.nextSsa)),
      { s with nextSsa := s.nextSsa + 1 }) := by
    simp [emitAssignTmp, hv, ssavar, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
  cases r with | mk k cs =>
  simp only [Ex.k] at h
  cases k
  case fn o f => cases o <;> first
    | (cases h; done)
    | simp [rhsTmps, hs, Ex.k, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, hrs, he]
  all_goals first
    | (cases h; done)
    | simp [rhsTmps, hs, Ex.k, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, hrs, he]

/-- The first loop: the values go to temporaries, in order. `k` is what the source does with the
values, and `rest` is the statements after the loop. -/
theorem rhsTmps_sim {env : Env} (hu : env.used = true) (n : Nat) (hn : 1 ≤ n) :
    ∀ (rs : List Ex) (s : St), (∀ r ∈ rs, isSplat r = false ∧ isSsa r = false ∧ Blind (eval n env r)) →
    ∃ S T s', rhsTmps rs s = .ok ((S, T), s') ∧ T.length = rs.length ∧
      (∀ t ∈ T, isSplat t = false) ∧
      ∀ (rest : List Ex), rest ≠ [] → ∀ (k : List V → Run V) (w0 : W), (∀ vs, Blind (k vs)) →
        (∀ vs ssa w, T.map (tmpVal ssa) = vs.map some →
          (∀ i < s.nextSsa, ssa.lookup i = w0.ssa.lookup i) →
          erase (evalSeq (eval (n + 1)) env rest { w with ssa := ssa }) = erase (k vs w)) →
        erase (evalSeq (eval (n + 1)) env (S ++ rest) w0) = erase ((valuesOf n env rs >>= k) w0) := by
  intro rs
  induction rs with
  | nil =>
    intro s _
    refine ⟨[], [], s, rfl, rfl, by simp, fun rest _ k w0 _ h => ?_⟩
    exact h [] w0.ssa w0 rfl fun _ _ => rfl
  | cons r rs ih =>
    intro s h
    obtain ⟨hsp, hssa, hbl⟩ := h r (by simp)
    have hrs : ∀ r ∈ rs, isSplat r = false ∧ isSsa r = false ∧ Blind (eval n env r) :=
      fun r hr => h r (by simp [hr])
    have lawful : ∀ k : List V → Run V, (valuesOf n env (r :: rs) >>= k) =
        (eval n env r >>= fun v => valuesOf n env rs >>= fun vs => k (v :: vs)) := by
      intro k; simp only [valuesOf, bind_assoc, pure_bind]
    cases hlit : literal r.k
    · obtain ⟨S, T, s', h1, h2, hT, h3⟩ := ih { s with nextSsa := s.nextSsa + 1 } hrs
      refine ⟨assign (lf (.ssa s.nextSsa)) r :: S, lf (.ssa s.nextSsa) :: T, s',
        rhsTmps_temp hsp hssa hlit h1, by simp [h2],
        by simpa [isSplat, Ex.k, lf] using hT, fun rest hr k w0 hk h => ?_⟩
      rw [lawful, List.cons_append, evalSeq_cons _ _ _ (by simp [hr]), eval_assign hu]
      simp only [bind_assoc, pure_bind]
      rw [bind_eq, bind_eq]
      have hssa0 : (eval n env r w0).2.ssa = w0.ssa := by
        have := hbl w0 w0.ssa
        rw [show ({ w0 with ssa := w0.ssa } : W) = w0 from rfl] at this
        rw [this]
      cases hrun : eval n env r w0 with | mk o w1 => cases o with
      | val v =>
        rw [hrun] at hssa0
        simp only at hssa0 ⊢
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        show erase (evalSeq _ env (S ++ rest) { w1 with ssa := (s.nextSsa, v) :: w1.ssa }) = _
        rw [h3 rest hr (fun vs => k (v :: vs)) { w1 with ssa := (s.nextSsa, v) :: w1.ssa }
          (fun vs => hk _) ?_]
        · exact Blind.erase (.bind (Blind.valuesOf fun r hr => (hrs r hr).2.2) fun vs => hk _) w1 _
        · intro vs ssa w ht hlow
          refine h (v :: vs) ssa w ?_ ?_
          · have := hlow s.nextSsa (by simp)
            simp only [List.map_cons, ht, tmpVal, lf, this]
            simp
          · intro i hi
            rw [hlow i (by simp; omega)]
            have : (i == s.nextSsa) = false := by simp; omega
            simp [List.lookup, this, hssa0]
      | _ => rfl
    · obtain ⟨v, hv⟩ := literal_val hlit
      obtain ⟨S, T, s', h1, h2, hT, h3⟩ := ih s hrs
      refine ⟨S, r :: T, s', rhsTmps_literal hsp hlit h1, by simp [h2], by simpa [hsp] using hT,
        fun rest hr k w0 hk h => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [lawful, bind_eq, eval_tmp m env (hv w0.ssa)]
      refine h3 rest hr (fun vs => k (v :: vs)) w0 (fun vs => hk _) fun vs ssa w ht hlow => ?_
      exact h (v :: vs) ssa w (by simp [ht, hv]) hlow

/-- The second loop: one assignment for each pair. -/
theorem assignTerms_zip : ∀ (ls T : List Ex) (n : Nat) (s : St), ls.length = T.length →
    ls.length < n → (∀ l ∈ ls, isSplat l = false) → (∀ t ∈ T, isSplat t = false) →
    assignTerms n ls T s = .ok (List.zipWith assign ls T, s)
  | [], [], n, s, _, _, _, _ => by unfold assignTerms; rfl
  | l :: ls, t :: T, n + 1, s, h, hn, hl, ht => by
    have := assignTerms_zip ls T n s (by simpa using h) (by simpa using hn)
      (fun l h => hl l (by simp [h])) (fun t h => ht t (by simp [h]))
    simp [assignTerms, hl l (by simp), ht t (by simp), bind, StateT.bind, Except.bind, pure,
      StateT.pure, Except.pure, this]
  | [], _ :: _, _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, _, h, _, _, _ => by simp at h

theorem assignTerms_sim {env : Env} (hu : env.used = true) (n : Nat) (last : Ex) :
    ∀ (ls T : List Ex) (vs : List V) (ssa : List (Nat × V)) (w : W),
      (∀ l ∈ ls, ∀ v, Blind (assignTo (eval (n + 1)) 20 env l v)) →
      T.map (tmpVal ssa) = vs.map some → ls.length = T.length →
      evalSeq (eval (n + 2)) env (List.zipWith assign ls T ++ [last]) { w with ssa := ssa } =
        (assignAll (n + 1) env ls vs >>= fun _ => eval (n + 2) env last) { w with ssa := ssa }
  | [], [], [], _, _, _, _, _ => rfl
  | l :: ls, t :: T, v :: vs, ssa, w, hl, ht, h => by
    simp only [List.map_cons, List.cons.injEq] at ht
    rw [List.zipWith_cons_cons, List.cons_append, evalSeq_cons _ _ _ (by simp), eval_assign hu]
    simp only [assignAll, bind_assoc, pure_bind]
    rw [bind_eq, eval_tmp n env (w := { w with ssa := ssa }) ht.1]
    simp only
    rw [bind_eq, bind_eq, hl l (by simp) v w ssa]
    cases (assignTo (eval (n + 1)) 20 env l v w) with | mk o w1 => cases o with
    | val u =>
      have := assignTerms_sim hu n last ls T vs ssa w1 (fun l h => hl l (by simp [h])) ht.2
        (by simpa using h)
      simpa only using this
    | _ => rfl
  | [], _ :: _, _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, _, h => by simp at h
  | [], [], _ :: _, _, _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, _, h, _ => by simp at h

theorem mapM_val {F : α → Run β} {w : W} : ∀ (as : List α) (bs : List β),
    as.length = bs.length → (∀ p ∈ as.zip bs, F p.1 w = (.val p.2, w)) →
    as.mapM F w = (.val bs, w)
  | [], [], _, _ => by rw [List.mapM_nil]; rfl
  | a :: as, b :: bs, h, hF => by
    have h1 := hF (a, b) (by simp)
    have h2 := mapM_val as bs (by simpa using h) fun p hp => hF p (by simp [hp])
    simp only at h1
    rw [List.mapM_cons, bind_eq, h1]
    simp only
    rw [bind_eq, h2]
    rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

theorem tmp_mem {T : List Ex} {vs : List V} {ssa} (h : T.map (tmpVal ssa) = vs.map some) {t : Ex}
    (ht : t ∈ T) : ∃ v, tmpVal ssa t = some v := by
  have : tmpVal ssa t ∈ vs.map some := h ▸ List.mem_map_of_mem ht
  obtain ⟨v, _, hv⟩ := List.mem_map.mp this
  exact ⟨v, hv.symm⟩

theorem flatten_singletons : ∀ vs : List V, (vs.map fun v => [v]).flatten = vs
  | [] => rfl
  | v :: vs => by simp [flatten_singletons vs]

theorem evalArgs_tmps (n : Nat) (env : Env) (T : List Ex) (vs : List V) (w : W)
    (h : T.map (tmpVal w.ssa) = vs.map some) :
    evalArgs (eval (n + 1)) env T w = (.val (vs, none), w) := by
  have hlen : T.length = vs.length := by simpa using congrArg List.length h
  have hz : ∀ p ∈ T.zip vs, tmpVal w.ssa p.1 = some p.2 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    simp only [List.length_zip] at hi
    have := congrArg (·[i]?) h
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    simpa using this
  have hk : (T.any fun a => a.k == .kw || (isParameters a && !a.cs.isEmpty)) = false := by
    rw [List.any_eq_false]
    intro t ht
    obtain ⟨v, hv⟩ := tmp_mem h ht
    unfold tmpVal at hv
    split at hv <;> first | (simp [Ex.k, isParameters]; done) | cases hv
  unfold evalArgs
  simp only [hk]
  rw [bind_eq, mapM_val T (vs.map fun v => .inl (0, v)) (by simpa using hlen) ?_]
  · simp only
    rw [bind_eq, mapM_val (vs.map fun v => (.inl (0, v) : (Nat × V) ⊕ List (Nm × V)))
      (vs.map fun v => [v]) (by simp) ?_]
    · show (O.val ((vs.map fun v => [v]).flatten, none), w) = _
      rw [flatten_singletons]
    · intro p hp
      rw [List.zip_map'] at hp
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
      rfl
  · intro p hp
    rw [List.zip_map_right] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hv := hz q hq
    have he := eval_tmp n env hv
    obtain ⟨t, v⟩ := q
    simp only [Prod.map] at *
    unfold tmpVal at hv
    split at hv
    all_goals first
      | (cases hv; done)
      | (show (((eval (n + 1) env _ >>= fun v => Pure.pure (0, v)) : Run _) >>=
            fun x => Pure.pure (Sum.inl x)) w = _
         rw [bind_eq, bind_eq, he]; rfl)

/-- The value of the assignment is the tuple of the values. -/
theorem eval_result {env : Env} (hu : env.used = true) (n : Nat) (T : List Ex) (vs : List V) (w : W)
    (h : T.map (tmpVal w.ssa) = vs.map some) :
    eval (n + 3) env (nd .removable [nd .tuple T]) w = (.val (.tup vs), w) := by
  have henv : { env with used := true } = env := by cases env; simp_all
  have : eval (n + 3) env (nd .removable [nd .tuple T]) = eval (n + 2) env (nd .tuple T) := by
    show (if env.used = true then eval (n + 2) { env with used := true } (nd .tuple T) else _) = _
    rw [ite_eq_left hu, henv]
  rw [this]
  have hassign : anyAssignment T = false := by
    unfold anyAssignment
    rw [List.any_eq_false]
    intro t ht
    obtain ⟨v, hv⟩ := tmp_mem h ht
    unfold tmpVal at hv
    split at hv <;> first | (simp [Ex.k]; done) | cases hv
  have hfields : (match T with
      | [.mk .parameters ps] => some ps
      | _ => if anyAssignment T then some T else none) = none := by
    split
    · obtain ⟨v, hv⟩ := tmp_mem h (List.mem_singleton.mpr rfl)
      cases hv
    · simp [hassign]
  have hrun := evalArgs_tmps n env T vs w h
  show (match (match T with
      | [.mk .parameters ps] => some ps
      | _ => if anyAssignment T then some T else none) with
    | some ps => (do
      let (_, kws) ← evalArgs (eval (n + 1)) { env with used := true } [nd .parameters ps]
      let (names, vs) := kws.getD ([], [])
      return .nt names vs : Run V)
    | none => do return .tup (← evalArgs (eval (n + 1)) { env with used := true } T).1) w = _
  rw [hfields, henv]
  simp only
  rw [bind_eq, hrun]
  rfl

theorem tupleInOrder : TupleInOrder := by
  intro n env ls rs s hn hu hlen ⟨hl, hr⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨S, T, s', h1, h2, hT, h3⟩ := rhsTmps_sim hu (m + 2) (by omega) rs s hr
  have h4 := assignTerms_zip ls T (ls.length + 1) s' (by omega) (by omega) (fun l h => (hl l h).1) hT
  refine ⟨block (S ++ List.zipWith assign ls T ++ [nd .removable [nd .tuple T]]), s', ?_, fun w => ?_⟩
  · simp [tupleToAssignments, h1, h4, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
  show erase (evalSeq (eval (m + 3)) env (S ++ List.zipWith assign ls T ++ _) w) = _
  rw [List.append_assoc]
  refine h3 _ (by simp) (fun vs => assignAll (m + 2) env ls vs >>= fun _ => return .tup vs) w
    (fun vs => .bind (Blind.assignAll fun l h => (hl l h).2) fun _ => .pure _) fun vs ssa w ht _ => ?_
  have hb : Blind (assignAll (m + 2) env ls vs) := Blind.assignAll fun l h => (hl l h).2
  rw [assignTerms_sim hu (m + 1) _ ls T vs ssa w (fun l h => (hl l h).2) ht (by omega),
    bind_eq, bind_eq, hb w ssa]
  cases assignAll (m + 2) env ls vs w with | mk o w1 => cases o with
  | val u =>
    simp only
    rw [eval_result hu m T vs { w1 with ssa := ssa } ht]
    rfl
  | _ => rfl

/-! ### Variables

`Plain` holds for variables and integers, so `tupleInOrder` covers swaps such as `(a, b) = (b, a)`.
-/

def isVar (e : Ex) : Bool := match e with
  | .mk (.ident (.user _)) _ => true
  | _ => false

theorem blind_getVar (env : Env) (x : Nm) : Blind (getVar env x) := by
  intro w t
  unfold getVar
  cases env.vars.lookup x with
  | none => rfl
  | some c =>
    simp only [bind_eq, getW]
    cases w.cells[c]? with
    | none => rfl
    | some cell => cases cell with | mk v i => cases v <;> rfl

theorem blind_setVar (env : Env) (x : Nm) (v : V) : Blind (setVar env x v) := by
  intro w t
  unfold setVar
  cases env.vars.lookup x with
  | none => rfl
  | some c =>
    simp only [bind_eq, getW]
    cases w.cells[c]? with
    | none => rfl
    | some cell =>
      cases cell with | mk v' i =>
      cases i
      · rfl
      · simp only [toInt]
        cases v.num? <;> rfl

theorem plain_variables (n : Nat) (hn : 1 ≤ n) (env : Env) (ls rs : List Ex)
    (hl : ls.all isVar = true) (hr : rs.all isVar = true) : Plain n env ls rs := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  constructor
  · intro l h
    have := List.all_eq_true.mp hl l h
    unfold isVar at this
    split at this
    · exact ⟨rfl, fun v => blind_setVar env _ v⟩
    · cases this
  · intro r h
    have := List.all_eq_true.mp hr r h
    unfold isVar at this
    split at this
    · exact ⟨rfl, rfl, blind_getVar env _⟩
    · cases this

end JuliaLean.Proofs.JuliaLowering.src.desugaring.assign
