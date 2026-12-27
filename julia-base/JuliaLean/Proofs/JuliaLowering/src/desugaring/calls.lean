import JuliaLean.Registry.Types
import JuliaLean.JuliaLowering.src.desugaring.calls

/-!
Calls with keyword arguments and `ccall` (`desugaring/calls.lean`): the arguments run from left to
right, and a later keyword replaces an earlier one.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.desugaring.calls

open JuliaLean.JuliaLowering.calls

/-! ### Properties -/

/-- A call gives the callee the values that its arguments have when they run from left
to right. -/
def kwCallByRules : Prop := ∀ (c : Call) (s : S), c.wf → expandCall c s = Rules.call c s

/-- `f(x, x = 2; k=1)` with `x == 1`, where `x = 2` is an assignment. -/
theorem kwCallByRules_refuted : ¬ kwCallByRules := by
  intro h
  have := h { args := [.pos (.var 0), .pos (.set 0 (.lit 2))], params := [.kw 1 (.lit 1)] } { env := fun _ => 1 }
    (by constructor <;> simp [staticNames, removeKwArgs])
  have := congrArg (·.1.2) this
  simp [expandCall, expandKwCall, Rules.call, removeArgumentSideEffects, argToTemp, isEffectFree, ev, S.set, removeKwArgs, evList,
    Rules.args, expandNamedTuple, namedTupleLoop, mergeNamedTuple, evNT, evKvs] at this

/-- The expression assigns to `x`. -/
def _root_.JuliaLean.JuliaLowering.calls.E.assigns (x : Name) : E → Bool
  | .lit _ | .var _ => false
  | .set y e => y == x || e.assigns x
  | .log _ e => e.assigns x

/-- Arguments before the `;` that lowering leaves in place because they are a variable. -/
def directVars (l : List Arg) : List Name :=
  l.filterMap fun | .pos (.var x) | .kw _ (.var x) => some x | _ => none

def Arg.assigns (x : Name) : Arg → Bool | .pos e | .kw _ e => e.assigns x
def Kw.assigns (x : Name) : Kw → Bool
  | .kw _ e | .pair _ e => e.assigns x
  | .splat _ kvs => kvs.any (·.2.assigns x)

/-- `kwCallByRules` when no argument assigns to a variable that is itself an argument before the
`;`. -/
def kwCallByRulesPure : Prop :=
  ∀ (c : Call) (s : S), c.wf →
    (∀ x ∈ directVars c.args, (∀ a ∈ c.args, Arg.assigns x a = false) ∧ ∀ k ∈ c.params, Kw.assigns x k = false) →
    expandCall c s = Rules.call c s

/-- `ccall` evaluates its arguments from left to right. -/
def ccallByRules : Prop :=
  ∀ (args : List CArg) (s : S), expandCcall args s = evList (args.map (·.2)) s

/-- `ccall(f, Any, (Any, Int), lg(1, 1), lg(2, 2))` -/
theorem ccallByRules_refuted : ¬ ccallByRules := by
  intro h
  have := congrArg (·.2.log) (h [(true, .log 1 (.lit 1)), (false, .log 2 (.lit 2))] { env := fun _ => 0 })
  simp [expandCcall, ccallTemps, ev, evList] at this

/-- `ccallByRules` when the arguments of type `Any` come last. -/
def ccallByRulesSorted : Prop :=
  ∀ (args : List CArg) (s : S), args.Pairwise (fun a b => a.1 = true → b.1 = true) →
    expandCcall args s = evList (args.map (·.2)) s

/-! ### `ccall` -/

private theorem ccallTemps_any (l : List CArg) (h : ∀ a ∈ l, a.1 = true) (s : S) :
    ccallTemps l s = (l.map (·.2), s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨b, e⟩ := a
    have : b = true := h (b, e) (by simp)
    subst this
    simp [ccallTemps, ih fun a ha => h a (by simp [ha])]

theorem ccallByRulesSorted_proven : ccallByRulesSorted := by
  intro args
  induction args with
  | nil => intro s _; rfl
  | cons a l ih =>
    intro s h
    obtain ⟨b, e⟩ := a
    rw [List.pairwise_cons] at h
    cases b with
    | true =>
      have := ccallTemps_any ((true, e) :: l) (by
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · rfl
        · exact h.1 a ha rfl) s
      simp only [expandCcall, this]
    | false =>
      have ih := ih (ev e s).2 h.2
      simp only [expandCcall] at ih
      simp only [expandCcall, ccallTemps, Bool.false_eq_true, if_false, evList, ev, List.map_cons, ih]

/-! ### Named tuples -/

private theorem lookup_isSome_iff (nt : NT) (x : Name) : (nt.lookup x).isSome = true ↔ x ∈ nt.map (·.1) := by
  induction nt with
  | nil => simp
  | cons p nt ih =>
    obtain ⟨k, v⟩ := p
    by_cases h : x = k
    · subst h; simp
    · have : (x == k) = false := by simpa using h
      simp only [List.lookup_cons, this, ih, List.map_cons, List.mem_cons, h, false_or]

private theorem keys_put (nt : NT) (p : Name × Int) :
    (put nt p).map (·.1) = if p.1 ∈ nt.map (·.1) then nt.map (·.1) else nt.map (·.1) ++ [p.1] := by
  simp only [put, lookup_isSome_iff]
  split <;> simp [Function.comp_def]

private theorem lookup_none (b : NT) (x : Name) (h : x ∉ b.map (·.1)) : b.lookup x = none := by
  have := mt (lookup_isSome_iff b x).1 h
  cases hb : b.lookup x with
  | none => rfl
  | some v => exact absurd (by simp [hb]) this

/-- `merge` puts the names of the second tuple into the first one after the other. -/
private theorem merge_eq (b : NT) (a : NT) (hb : (b.map (·.1)).Nodup) : merge a b = b.foldl put a := by
  induction b generalizing a with
  | nil => simp [merge]
  | cons p b ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hb
    rw [List.foldl_cons, ← ih _ hb.2]
    have hk := lookup_none b k hb.1
    simp only [merge]
    by_cases hka : k ∈ a.map (·.1)
    · have h1 : (a.lookup k).isSome = true := (lookup_isSome_iff a k).2 hka
      have h2 : ∀ x : Name, ((put a (k, v)).lookup x).isNone = (a.lookup x).isNone := by
        intro x
        have := lookup_isSome_iff (put a (k, v)) x
        rw [keys_put, if_pos hka, ← lookup_isSome_iff a x] at this
        cases h3 : (put a (k, v)).lookup x <;> cases h4 : a.lookup x <;> simp_all
      congr 1
      · simp only [put, h1, if_true, List.map_map]
        apply List.map_congr_left
        intro q _
        simp only [Function.comp_apply, List.lookup_cons]
        by_cases hq : q.1 = k
        · subst hq; simp [hk]
        · have : (q.1 == k) = false := by simpa using hq
          simp [this, hq]
      · rw [List.filter_cons]
        have : (a.lookup k).isNone = false := by cases h : a.lookup k <;> simp_all
        simp only [this, Bool.false_eq_true, if_false]
        apply List.filter_congr
        intro q _
        exact (h2 q.1).symm
    · have h1 : a.lookup k = none := lookup_none a k hka
      have hp : put a (k, v) = a ++ [(k, v)] := by simp [put, h1]
      rw [hp, List.filter_cons]
      simp only [h1, Option.isNone_none, if_true, List.map_append, List.map_cons, List.map_nil, hk, Option.getD_none,
        List.append_assoc, List.singleton_append]
      congr 1
      · apply List.map_congr_left
        intro q hq
        have : q.1 ≠ k := fun h => hka (h ▸ List.mem_map_of_mem hq)
        have : (q.1 == k) = false := by simpa using this
        simp [List.lookup_cons, this]
      · congr 1
        apply List.filter_congr
        intro q hq
        have : q.1 ≠ k := fun h => hb.1 (h ▸ List.mem_map_of_mem hq)
        have : (q.1 == k) = false := by simpa using this
        rw [List.lookup_append]
        simp [List.lookup_cons, this]

private theorem foldl_put_nil (b : NT) (hb : (b.map (·.1)).Nodup) : b.foldl put [] = b := by
  rw [← merge_eq b [] hb]
  simp [merge]

private theorem keys_evKvs (l : List (Name × E)) (s : S) : (evKvs l s).1.map (·.1) = l.map (·.1) := by
  induction l generalizing s with
  | nil => rfl
  | cons p l ih => obtain ⟨x, e⟩ := p; simp [evKvs, ih]

private theorem evKvs_append (l r : List (Name × E)) (s : S) :
    evKvs (l ++ r) s = ((evKvs l s).1 ++ (evKvs r (evKvs l s).2).1, (evKvs r (evKvs l s).2).2) := by
  induction l generalizing s with
  | nil => rfl
  | cons p l ih => obtain ⟨x, e⟩ := p; simp [evKvs, ih]

private def evCur : Option NTE → S → NT × S
  | none, s => ([], s)
  | some t, s => evNT t s

private theorem evCur_some (t : NTE) (s : S) : evCur (some t) s = evNT t s := rfl

private theorem ev_mergeNamedTuple (cur : Option NTE) (t : NTE) (s : S)
    (h : ∀ s, ((evNT t s).1.map (·.1)).Nodup) :
    evNT (mergeNamedTuple cur t) s =
      ((evNT t (evCur cur s).2).1.foldl put (evCur cur s).1, (evNT t (evCur cur s).2).2) := by
  cases cur with
  | none => simp [mergeNamedTuple, evCur, foldl_put_nil _ (h s)]
  | some c => simp [mergeNamedTuple, evCur, evNT, merge_eq _ _ (h _)]

/-- The names in front of a splat. -/
private theorem ev_flush (cur : Option NTE) (names : List (Name × E)) (s : S) (h : (names.map (·.1)).Nodup) :
    evCur (if names ≠ [] then some (mergeNamedTuple cur (.tuple names)) else cur) s =
      ((evKvs names (evCur cur s).2).1.foldl put (evCur cur s).1, (evKvs names (evCur cur s).2).2) := by
  by_cases hn : names = []
  · subst hn; simp [evKvs]
  · rw [if_pos hn]
    exact ev_mergeNamedTuple cur (.tuple names) s (by intro s; simp only [evNT, keys_evKvs]; exact h)

private theorem loop_eq (l : List Kw) (cur : Option NTE) (names : List (Name × E)) (s : S)
    (h : (names.map (·.1) ++ staticNames l).Nodup)
    (hs : ∀ k ∈ l, ∀ n kvs, k = .splat n kvs → (kvs.map (·.1)).Nodup) :
    let a := evCur cur s
    let b := evKvs names a.2
    let r := Rules.params l b.2
    evNT (namedTupleLoop cur names l) s = ((b.1 ++ r.1).foldl put a.1, r.2) := by
  induction l generalizing cur names s with
  | nil =>
    have hn : (names.map (·.1)).Nodup := by simpa [staticNames] using h
    simp only [namedTupleLoop, Rules.params, List.append_nil]
    split
    · exact ev_mergeNamedTuple cur (.tuple names) s (by intro s; simp only [evNT, keys_evKvs]; exact hn)
    · rename_i hc
      cases cur with
      | none => simp at hc
      | some c =>
        have : names = [] := by simpa using hc
        subst this
        simp [evKvs, evCur]
  | cons k l ih =>
    have hs' : ∀ k ∈ l, ∀ n kvs, k = .splat n kvs → (kvs.map (·.1)).Nodup := fun k hk => hs k (by simp [hk])
    cases k with
    | kw x e =>
      have h' : ((names ++ [(x, e)]).map (·.1) ++ staticNames l).Nodup := by
        simpa [staticNames, List.append_assoc] using h
      have := ih cur (names ++ [(x, e)]) s h' hs'
      simp only [namedTupleLoop, Rules.params, this, evKvs_append]
      simp [evKvs, List.append_assoc]
    | pair x e =>
      have h' : (names.map (·.1) ++ staticNames l).Nodup := by simpa [staticNames] using h
      have hl := (List.nodup_append.1 h').2.1
      have hn := (List.nodup_append.1 h').1
      simp only [namedTupleLoop, namedTupleLoop.append, Rules.params]
      rw [ih _ [] s (by simpa using hl) hs']
      have hm := ev_mergeNamedTuple (if names ≠ [] then some (mergeNamedTuple cur (.tuple names)) else cur)
        (.tuple [(x, e)]) s (by intro s; simp [evNT, evKvs])
      simp only [evCur_some]
      rw [hm, ev_flush cur names s hn]
      simp [evNT, evKvs, List.foldl_append]
    | splat n kvs =>
      have h' : (names.map (·.1) ++ staticNames l).Nodup := by simpa [staticNames] using h
      have hl := (List.nodup_append.1 h').2.1
      have hn := (List.nodup_append.1 h').1
      have hk := hs (.splat n kvs) (by simp) n kvs rfl
      have hc : ∀ s, evCur (if cur.isNone ∧ names = [] then some (.tuple []) else cur) s = evCur cur s := by
        intro s
        split
        · rename_i hc
          cases cur <;> simp_all [evCur, evNT, evKvs]
        · rfl
      simp only [namedTupleLoop, namedTupleLoop.append, Rules.params]
      rw [ih _ [] s (by simpa using hl) hs']
      generalize (if cur.isNone ∧ names = [] then some (NTE.tuple []) else cur) = cur' at hc
      have hm := ev_mergeNamedTuple (if names ≠ [] then some (mergeNamedTuple cur' (.tuple names)) else cur')
        (.splat n kvs) s (by intro s; simp only [evNT, keys_evKvs]; exact hk)
      simp only [evCur_some]
      rw [hm, ev_flush cur' names s hn, hc]
      simp [evNT, evKvs, List.foldl_append]

/-! ### Temporaries -/

private theorem ev_env (x : Name) (e : E) (h : e.assigns x = false) (s : S) : (ev e s).2.env x = s.env x := by
  induction e generalizing s with
  | lit _ | var _ => rfl
  | set y e ih =>
    simp only [E.assigns, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp [ev, S.set, ih h.2, Ne.symm h.1]
  | log n e ih => simpa [ev] using ih h s

private theorem evKvs_env (x : Name) (l : List (Name × E)) (h : l.any (·.2.assigns x) = false) (s : S) :
    (evKvs l s).2.env x = s.env x := by
  induction l generalizing s with
  | nil => rfl
  | cons p l ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp [evKvs, ih h.2, ev_env x _ h.1]

private theorem params_env (x : Name) (l : List Kw) (h : ∀ k ∈ l, Kw.assigns x k = false) (s : S) :
    (Rules.params l s).2.env x = s.env x := by
  induction l generalizing s with
  | nil => rfl
  | cons k l ih =>
    have hk := h k (by simp)
    have ih := ih fun k hk => h k (by simp [hk])
    cases k with
    | kw y e | pair y e => simp [Rules.params, ih, ev_env x e hk]
    | splat n kvs => simp [Rules.params, ih, evKvs_env x kvs hk]

/-- The arguments after `removeArgumentSideEffects` are literals and variables. -/
private def simple (l : List Arg) : Prop :=
  ∀ a ∈ l, match a with | .pos e | .kw _ e => isEffectFree e = true

private def valOf (s : S) : E → Int | .var x => s.env x | .lit v => v | _ => 0

private theorem ev_simple (e : E) (h : isEffectFree e = true) (s : S) : ev e s = (valOf s e, s) := by
  cases e <;> simp_all [isEffectFree, ev, valOf]

private def valsOf (s : S) (l : List Arg) : List (Name × Int) × List Int :=
  (l.filterMap fun | .kw x e => some (x, valOf s e) | _ => none,
   l.filterMap fun | .pos e => some (valOf s e) | _ => none)

private theorem argToTemp_spec (e : E) (s : S) :
    (argToTemp e s).2 = (ev e s).2 ∧ isEffectFree (argToTemp e s).1 = true ∧
      ∀ t : S, (∀ x, e = .var x → t.env x = s.env x) → valOf t (argToTemp e s).1 = (ev e s).1 := by
  cases e <;> simp [argToTemp, isEffectFree, ev, valOf]

private theorem args_env (x : Name) (l : List Arg) (h : ∀ a ∈ l, Arg.assigns x a = false) (s : S) :
    (Rules.args l s).2.env x = s.env x := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    have ih := ih fun k hk => h k (by simp [hk])
    cases a with
    | pos e | kw y e => simp [Rules.args, ih, ev_env x e ha]

private def kwNames (l : List Arg) : List Name := l.filterMap fun | .kw x _ => some x | _ => none

private theorem temps_spec (l : List Arg) (s : S)
    (h : ∀ x ∈ directVars l, ∀ a ∈ l, Arg.assigns x a = false) :
    (removeArgumentSideEffects l s).2 = (Rules.args l s).2 ∧ simple (removeArgumentSideEffects l s).1 ∧
      kwNames (removeArgumentSideEffects l s).1 = kwNames l ∧
      ∀ t : S, (∀ x ∈ directVars l, t.env x = s.env x) →
        valsOf t (removeArgumentSideEffects l s).1 = (Rules.args l s).1 := by
  induction l generalizing s with
  | nil => simp [removeArgumentSideEffects, Rules.args, simple, valsOf, kwNames]
  | cons a l ih =>
    have hsub : ∀ x ∈ directVars l, x ∈ directVars (a :: l) := by
      intro x hx
      simp only [directVars, List.filterMap_cons] at hx ⊢
      split <;> simp [hx]
    have hl : ∀ x ∈ directVars l, ∀ a ∈ l, Arg.assigns x a = false :=
      fun x hx b hb => h x (hsub x hx) b (by simp [hb])
    cases a with
    | pos e | kw y e =>
      obtain ⟨h1, h2, h3⟩ := argToTemp_spec e s
      obtain ⟨i1, i2, i3, i4⟩ := ih (ev e s).2 hl
      have he : ∀ x ∈ directVars l, (ev e s).2.env x = s.env x := fun x hx =>
        ev_env x e (h x (hsub x hx) _ (List.mem_cons_self ..)) s
      simp only [removeArgumentSideEffects, Rules.args, h1]
      refine ⟨i1, ?_, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact h2
        · exact i2 a ha
      · simpa [kwNames] using i3
      · intro t ht
        have i4 := i4 t fun x hx => (ht x (hsub x hx)).trans (he x hx).symm
        have h3 := h3 t fun x hx => ht x (by subst hx; simp [directVars])
        simp only [valsOf, Prod.ext_iff] at i4
        simp [valsOf, i4.1, i4.2, h3]

private theorem simple_kw (l : List Arg) (h : simple l) (r : List Kw) (s : S) :
    Rules.params ((removeKwArgs l).1 ++ r) s =
      ((valsOf s l).1 ++ (Rules.params r s).1, (Rules.params r s).2) := by
  induction l with
  | nil => simp [removeKwArgs, valsOf]
  | cons a l ih =>
    have ih := ih fun a ha => h a (by simp [ha])
    have ha := h a (by simp)
    simp only [removeKwArgs, valsOf] at ih
    cases a with
    | pos e => simpa [removeKwArgs, valsOf] using ih
    | kw x e => simp [removeKwArgs, valsOf, Rules.params, ev_simple e ha, ih]

private theorem simple_pos (l : List Arg) (h : simple l) (s : S) :
    evList (removeKwArgs l).2 s = ((valsOf s l).2, s) := by
  induction l with
  | nil => simp [removeKwArgs, valsOf, evList]
  | cons a l ih =>
    have ih := ih fun a ha => h a (by simp [ha])
    have ha := h a (by simp)
    simp only [removeKwArgs, valsOf] at ih
    cases a with
    | pos e => simp [removeKwArgs, valsOf, evList, ev_simple e ha, ih]
    | kw x e => simpa [removeKwArgs, valsOf] using ih

private theorem staticNames_args (l : List Arg) (r : List Kw) :
    staticNames ((removeKwArgs l).1 ++ r) = kwNames l ++ staticNames r := by
  induction l with
  | nil => simp [removeKwArgs, kwNames]
  | cons a l ih =>
    simp only [staticNames, removeKwArgs, kwNames] at ih
    cases a <;> simp [staticNames, removeKwArgs, kwNames, ih]

private theorem removeKwArgs_kw (l : List Arg) : ∀ k ∈ (removeKwArgs l).1, ∀ n kvs, k ≠ .splat n kvs := by
  intro k hk n kvs
  simp only [removeKwArgs, List.mem_filterMap] at hk
  obtain ⟨a, _, ha⟩ := hk
  cases a <;> simp at ha
  subst ha
  simp

private theorem args_pos (l : List Arg) (h : (removeKwArgs l).1 = []) (s : S) :
    Rules.args l s = (([], (evList (removeKwArgs l).2 s).1), (evList (removeKwArgs l).2 s).2) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | pos e =>
      have ih := ih (by simpa [removeKwArgs] using h) (ev e s).2
      simp only [removeKwArgs] at ih
      simp [Rules.args, removeKwArgs, evList, ih]
    | kw x e => simp [removeKwArgs] at h

theorem kwCallByRulesPure_proven : kwCallByRulesPure := by
  intro c s hwf h
  by_cases hk : (removeKwArgs c.args).1 ++ c.params = []
  · obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 hk
    simp [expandCall, Rules.call, args_pos _ h1, h1, h2, Rules.params]
  simp only [expandCall, ne_eq, hk, not_false_eq_true, if_true]
  obtain ⟨h1, h2, h3, h4⟩ := temps_spec c.args s fun x hx => (h x hx).1
  have hn := hwf.1
  rw [staticNames_args, ← h3, ← staticNames_args] at hn
  have hsp : ∀ k ∈ (removeKwArgs (removeArgumentSideEffects c.args s).1).1 ++ c.params, ∀ n kvs,
      k = .splat n kvs → (kvs.map (·.1)).Nodup := by
    intro k hk n kvs hkk
    rcases List.mem_append.1 hk with hk | hk
    · exact absurd hkk (removeKwArgs_kw _ k hk n kvs)
    · exact hwf.2 k hk n kvs hkk
  have hl := loop_eq _ none [] (removeArgumentSideEffects c.args s).2 (by simpa using hn) hsp
  simp only [evCur, evKvs, List.nil_append, simple_kw _ h2] at hl
  have e1 := h4 (removeArgumentSideEffects c.args s).2 fun x hx => by
    rw [h1]; exact args_env x _ (h x hx).1 s
  have e2 := h4 (Rules.params c.params (removeArgumentSideEffects c.args s).2).2 fun x hx => by
    rw [params_env x _ (h x hx).2, h1]; exact args_env x _ (h x hx).1 s
  simp only [expandKwCall, expandNamedTuple, hl, simple_pos _ h2, e1, e2]
  simp only [Rules.call, h1]

/-! ### Registry -/

open JuliaLean.Registry

private def src : String := "JuliaLowering/src/desugaring.jl"

/-- Registry entries of the calls in `desugaring.jl`. -/
def entries : List Entry := [
  { id := "lowering-kwcall-argument-read-late", juliaFile := src,
    juliaFns := ["expand_kw_call(ctx, st)", "remove_argument_side_effects(ctx, stmts, ex)"],
    statement := "A call with keyword arguments passes the values that its arguments have when they run from left to right.",
    source := "invariant: a call evaluates its arguments from left to right, with or without keywords", status := .refuted,
    prop := ``kwCallByRules, thm := some ``kwCallByRules_refuted,
    issue := "none found; related #49067, #24603 (queries in bugs/lowering-kwcall-argument-read-late.yaml); fix in JuliaLang/julia#66178 (open PR)",
    notes := "Counterexample: x = 1; f(x, (x = 2); k=1) passes 2 and 2. Without keywords it passes 1 and 2." },
  { id := "lowering-kwcall-by-rules", juliaFile := src,
    juliaFns := ["expand_call(ctx, ex)", "expand_kw_call(ctx, st)", "expand_named_tuple(ctx, ex, kws; field_name, element_name)", "remove_kw_args!(ctx, args)", "_merge_named_tuple(ctx, srcref, old, new)"],
    statement := "A call with keyword arguments runs its arguments from left to right and passes their values, when no argument assigns to a variable that is itself an argument before the semicolon. Keywords are in the order of their first use, and a later one replaces the value of an earlier one, also with splats and `:x => value`.",
    source := "doc/src/manual/functions.md (Keyword Arguments)", status := .proven,
    prop := ``kwCallByRulesPure, thm := some ``kwCallByRulesPure_proven,
    notes := "For calls that lowering accepts: it rejects a repeated name. Splatted positional arguments are not in the model." },
  { id := "lowering-ccall-argument-order", juliaFile := src, juliaFns := ["expand_ccall(ctx, ex)"],
    statement := "ccall evaluates its arguments from left to right.",
    source := "invariant: a call evaluates its arguments from left to right", status := .refuted,
    prop := ``ccallByRules, thm := some ``ccallByRules_refuted,
    issue := "none found; related #49067, #57931 (queries in bugs/lowering-ccall-argument-order.yaml); fix in JuliaLang/julia#66179 (open PR)",
    notes := "Counterexample: an argument of type Any before an argument of another type. The second one runs first." },
  { id := "lowering-ccall-order-sorted", juliaFile := src, juliaFns := ["expand_ccall(ctx, ex)"],
    statement := "ccall evaluates its arguments from left to right when the arguments of type Any come after all others.",
    source := "invariant: a call evaluates its arguments from left to right", status := .proven,
    prop := ``ccallByRulesSorted, thm := some ``ccallByRulesSorted_proven,
    notes := "cconvert and unsafe_convert are not in the model, only the order in which the arguments run." }
]

end JuliaLean.Proofs.JuliaLowering.src.desugaring.calls
