import JuliaLean.JuliaLowering.src.desugaring.functions.Rules

/-!
Wrapper methods for optional arguments do what the manual says, when no bound of a type variable
names another type variable.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.desugaring.functions

open JuliaLean.JuliaLowering.functions

/-! ### The monad -/

theorem bind_ok {α β : Type} {x : M α} {f : α → M β} {s s'' : List Int} {b : β} :
    (x >>= f) s = (.ok b, s'') ↔ ∃ a s', x s = (.ok a, s') ∧ f a s' = (.ok b, s'') := by
  show (ExceptT.bind x f) s = _ ↔ _
  simp only [ExceptT.bind, ExceptT.mk]
  show (match x s with | (a, s) => ExceptT.bindCont f a s) = _ ↔ _
  rcases h : x s with ⟨a | a, s'⟩ <;> simp only [ExceptT.bindCont]
  · constructor
    · intro h; cases h
    · rintro ⟨_, _, h, _⟩; cases h
  · constructor
    · intro h; exact ⟨a, s', rfl, h⟩
    · rintro ⟨_, _, h, h'⟩; cases h; exact h'

theorem bind_of_ok {α β : Type} {x : M α} {f : α → M β} {s s' : List Int} {a : α}
    (h : x s = (.ok a, s')) : (x >>= f) s = f a s' := by
  show (match x s with | (a, s) => ExceptT.bindCont f a s) = _
  rw [h]; rfl

theorem pure_ok {α : Type} {a b : α} {s s' : List Int} :
    (pure a : M α) s = (.ok b, s') ↔ a = b ∧ s = s' := by
  show ((.ok a, s) : Except Err α × List Int) = _ ↔ _
  simp

theorem throw_ok {α : Type} {e : Err} {b : α} {s s' : List Int} :
    ¬ (throw e : M α) s = (.ok b, s') := by
  show ¬ ((.error e, s) : Except Err α × List Int) = _
  simp

/-! ### Reading variables -/

/-- The value of a variable, without the error. -/
def look (g : NT) (env : Env) (x : Name) : Option V :=
  match env.lookup x with | some o => o | none => g.lookup x

theorem lookup_ok {g env x v s s'} : lookup g env x s = (.ok v, s') ↔ look g env x = some v ∧ s = s' := by
  unfold lookup look
  rcases h : env.lookup x with _ | _ | v' <;> simp only
  · rcases h' : g.lookup x with _ | v' <;> simp [pure_ok, throw_ok]
  · simp [throw_ok]
  · simp [pure_ok]

mutual
theorem eval_mono {g : NT} {env env' : Env} : (e : E) → {s s' : List Int} → {v : V} →
    (∀ x, e.mentions x = true → ∀ v, look g env x = some v → look g env' x = some v) →
    eval g env e s = (.ok v, s') → eval g env' e s = (.ok v, s')
  | .lit _, _, _, _, _, h => h
  | .var x, _, _, _, hm, h => by
    simp only [eval, lookup_ok] at h ⊢
    exact ⟨hm x (by simp [E.mentions]) _ h.1, h.2⟩
  | .undefKw _, _, _, _, _, h => h
  | .call n es, _, _, _, hm, h => by
    simp only [eval] at h ⊢
    obtain ⟨vs, s1, h1, h2⟩ := bind_ok.1 h
    rw [bind_of_ok (evalL_mono es (fun x hx => hm x (by simpa [E.mentions] using hx)) h1)]
    exact h2
theorem evalL_mono {g : NT} {env env' : Env} : (es : List E) → {s s' : List Int} → {vs : List V} →
    (∀ x, E.mentionsL x es = true → ∀ v, look g env x = some v → look g env' x = some v) →
    evalL g env es s = (.ok vs, s') → evalL g env' es s = (.ok vs, s')
  | [], _, _, _, _, h => h
  | e :: es, _, _, _, hm, h => by
    simp only [evalL] at h ⊢
    obtain ⟨v, s1, h1, h2⟩ := bind_ok.1 h
    obtain ⟨vs, s2, h3, h4⟩ := bind_ok.1 h2
    rw [bind_of_ok (eval_mono e (fun x hx => hm x (by simp [E.mentionsL, hx])) h1),
      bind_of_ok (evalL_mono es (fun x hx => hm x (by simp [E.mentionsL, hx])) h3)]
    exact h4
end

theorem evalL_append {g env} {a b : List E} {s s1 s2 va vb} (ha : evalL g env a s = (.ok va, s1))
    (hb : evalL g env b s1 = (.ok vb, s2)) : evalL g env (a ++ b) s = (.ok (va ++ vb), s2) := by
  induction a generalizing s va with
  | nil => simp only [evalL, pure_ok] at ha; obtain ⟨rfl, rfl⟩ := ha; simpa using hb
  | cons e a ih =>
    simp only [evalL] at ha
    obtain ⟨v, t1, h1, h2⟩ := bind_ok.1 ha
    obtain ⟨vs, t2, h3, h4⟩ := bind_ok.1 h2
    obtain ⟨rfl, rfl⟩ := pure_ok.1 h4
    simp only [List.cons_append, evalL]
    rw [bind_of_ok h1, bind_of_ok (ih h3)]
    rfl

/-- Reading a list of variables. -/
theorem evalL_vars {g : NT} {env : Env} : (xs : List Name) → (vs : List V) → {s : List Int} → xs.length = vs.length →
    (∀ p ∈ xs.zip vs, look g env p.1 = some p.2) → evalL g env (xs.map E.var) s = (.ok vs, s)
  | [], [], _, _, _ => by simp [evalL, pure_ok]
  | x :: xs, v :: vs, s, hl, h => by
    simp only [List.map_cons, evalL, eval]
    rw [bind_of_ok (lookup_ok.2 ⟨h (x, v) (by simp), rfl⟩),
      bind_of_ok (evalL_vars xs vs (by simpa using hl) (fun p hp => h p (by simp [hp])))]
    rfl

/-! ### Matching -/

theorem constraints_keys {sp : List Name} {t : Ty} {c : CTy} {cs} (h : constraints sp t c = some cs) :
    ∀ p ∈ cs, t.mentions p.1 = true ∧ p.1 ∈ sp := by
  fun_induction constraints sp t c generalizing cs <;> grind [Ty.mentions]

theorem constraints_congr {sp sp' : List Name} {t : Ty} {c : CTy}
    (h : ∀ x, t.mentions x = true → (x ∈ sp ↔ x ∈ sp')) : constraints sp t c = constraints sp' t c := by
  fun_induction constraints sp t c <;> simp_all [Ty.mentions, constraints]

theorem argConstraints_append {sp : List Name} {a b : List (Ty × V)} {cs} :
    argConstraints sp (a ++ b) = some cs ↔
      ∃ x y, argConstraints sp a = some x ∧ argConstraints sp b = some y ∧ cs = x ++ y := by
  induction a generalizing cs with
  | nil => simp [argConstraints]
  | cons p a ih =>
    obtain ⟨t, v⟩ := p
    simp only [List.cons_append, argConstraints, Option.bind_eq_bind, Option.bind_eq_some_iff, ih,
      Option.pure_def, Option.some.injEq]
    constructor
    · rintro ⟨a1, h1, _, ⟨x, y, h2, h3, rfl⟩, rfl⟩
      exact ⟨a1 ++ x, y, ⟨a1, h1, x, h2, rfl⟩, h3, by simp⟩
    · rintro ⟨_, y, ⟨a1, h1, x, h2, rfl⟩, h3, rfl⟩
      exact ⟨a1, h1, x ++ y, ⟨x, y, h2, h3, rfl⟩, by simp⟩

theorem argConstraints_keys {sp : List Name} {a : List (Ty × V)} {cs} (h : argConstraints sp a = some cs) :
    ∀ p ∈ cs, (∃ q ∈ a, q.1.mentions p.1 = true) ∧ p.1 ∈ sp := by
  induction a generalizing cs with
  | nil => simp_all [argConstraints]
  | cons q a ih =>
    obtain ⟨t, v⟩ := q
    simp only [argConstraints, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, h1, y, h2, rfl⟩ := h
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · have := constraints_keys h1 p hp
      exact ⟨⟨(t, v), by simp, this.1⟩, this.2⟩
    · obtain ⟨⟨q, hq, hm⟩, hs⟩ := ih h2 p hp
      exact ⟨⟨q, by simp [hq], hm⟩, hs⟩

theorem argConstraints_congr {sp sp' : List Name} {a : List (Ty × V)}
    (h : ∀ q ∈ a, ∀ x, q.1.mentions x = true → (x ∈ sp ↔ x ∈ sp')) :
    argConstraints sp a = argConstraints sp' a := by
  induction a with
  | nil => rfl
  | cons q a ih =>
    obtain ⟨t, v⟩ := q
    simp only [argConstraints]
    rw [constraints_congr (h (t, v) (by simp)), ih (fun q hq => h q (by simp [hq]))]

/-- No bound names a type variable. -/
def Simple (sp : List TV) : Prop := ∀ tv ∈ sp, ∀ x ∈ sp.map (·.name), tv.ub.mentions x = false

theorem constraints_closed {sp : List Name} {t : Ty} {c : CTy} {cs}
    (h : ∀ x ∈ sp, t.mentions x = false) (hc : constraints sp t c = some cs) : cs = [] := by
  rcases cs with _ | ⟨p, cs⟩
  · rfl
  · have := constraints_keys hc p (by simp)
    simp [h _ this.2] at this

theorem boundConstraints_simple {names : List Name} {tvs : List TV} {cs cs'}
    (h : ∀ tv ∈ tvs, ∀ x ∈ names, tv.ub.mentions x = false) :
    boundConstraints names tvs cs = some cs' ↔
      cs' = cs ∧ ∀ tv ∈ tvs, ∀ c, cs.lookup tv.name = some c → constraints names tv.ub c = some [] := by
  induction tvs generalizing cs' with
  | nil => simp [boundConstraints, eq_comm]
  | cons tv tvs ih =>
    simp only [boundConstraints, Option.bind_eq_bind, Option.bind_eq_some_iff,
      ih (fun t ht => h t (by simp [ht]))]
    constructor
    · rintro ⟨_, ⟨rfl, h2⟩, h3⟩
      split at h3
      · rename_i hn
        simp only [Option.some.injEq] at h3
        exact ⟨h3.symm, by simp only [List.mem_cons]; rintro t (rfl | ht) c hc; · simp [hn] at hc
                           · exact h2 t ht c hc⟩
      · rename_i c hc
        simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h3
        obtain ⟨y, hy, rfl⟩ := h3
        have := constraints_closed (h tv (by simp)) hy
        subst this
        refine ⟨by simp, ?_⟩
        simp only [List.mem_cons]
        rintro t (rfl | ht) c' hc'
        · rw [hc] at hc'; cases hc'; exact hy
        · exact h2 t ht c' hc'
    · rintro ⟨rfl, h2⟩
      refine ⟨cs', ⟨rfl, fun t ht => h2 t (by simp [ht])⟩, ?_⟩
      split
      · rfl
      · rename_i c hc
        simp [h2 tv (by simp) c hc]

theorem matchSig_simple {sp : List TV} (h : Simple sp) {a : List (Ty × V)} {cs} :
    matchSig sp a = some cs ↔ argConstraints (sp.map (·.name)) a = some cs ∧
      (∀ tv ∈ sp, ∀ c, cs.lookup tv.name = some c → constraints (sp.map (·.name)) tv.ub c = some []) ∧
      cs.all (fun (x, c) => cs.lookup x == some c) = true := by
  simp only [matchSig, Option.bind_eq_bind, Option.bind_eq_some_iff, boundConstraints_simple h]
  constructor
  · rintro ⟨a1, h1, _, ⟨rfl, h2⟩, h3⟩
    split at h3
    · rename_i h4; cases h3; exact ⟨h1, h2, h4⟩
    · cases h3
  · rintro ⟨h1, h2, h3⟩
    exact ⟨cs, h1, cs, ⟨rfl, h2⟩, by simp [h3]⟩

theorem matchSig_fewer {sp sp' : List TV} (h : Simple sp) (hs : ∀ tv ∈ sp', tv ∈ sp)
    {a : List (Ty × V)} {cs}
    (hu : ∀ q ∈ a, ∀ x, q.1.mentions x = true → x ∈ sp.map (·.name) → x ∈ sp'.map (·.name))
    (hm : matchSig sp a = some cs) : matchSig sp' a = some cs := by
  have hn : ∀ x, x ∈ sp'.map (·.name) → x ∈ sp.map (·.name) := by
    simp only [List.mem_map]; rintro x ⟨t, ht, rfl⟩; exact ⟨t, hs t ht, rfl⟩
  have h' : Simple sp' := fun tv ht x hx => h tv (hs tv ht) x (hn x hx)
  rw [matchSig_simple h] at hm
  rw [matchSig_simple h']
  refine ⟨?_, fun tv ht c hc => ?_, hm.2.2⟩
  · rw [← hm.1]
    exact argConstraints_congr fun q hq x hx => ⟨hn x, hu q hq x hx⟩
  · rw [← hm.2.1 tv (hs tv ht) c hc]
    refine constraints_congr fun x hx => ⟨fun h1 => ?_, fun h1 => ?_⟩
    · simp [h' tv ht x h1] at hx
    · simp [h tv (hs tv ht) x h1] at hx

theorem usedTypevars_simple {sp : List TV} {uses : Name → Bool} (h : Simple sp) :
    usedTypevars uses sp = sp.filter (uses ·.name) := by
  suffices H : ∀ tvs : List TV, (∀ tv ∈ tvs, tv ∈ sp) →
      usedTypevars uses tvs = tvs.filter (uses ·.name) from H sp fun _ h => h
  intro tvs
  induction tvs with
  | nil => simp [usedTypevars]
  | cons tv tvs ih =>
    intro hs
    have ih := ih fun t ht => hs t (by simp [ht])
    simp only [usedTypevars, List.foldr_cons] at ih ⊢
    rw [ih, List.filter_cons]
    have : (tvs.filter (uses ·.name)).any (·.ub.mentions tv.name) = false := by
      simp only [List.any_eq_false, List.mem_filter]
      rintro t ⟨ht, _⟩
      simp [h t (hs t (by simp [ht])) tv.name (List.mem_map_of_mem (hs tv (by simp)))]
    simp [this]

/-! ### Scopes -/

/-- The variables after the arguments `ps` got the values `vs`. -/
def mkEnv (sp : List TV) (ps : List Param) (vs : List V) (cs : List (Name × CTy)) : Env :=
  (ps.map (·.name)).zip (vs.map some) ++ sp.map fun tv => (tv.name, (cs.lookup tv.name).map .type)

theorem scope_eq {sp ps vs env} : Rules.scope sp ps vs = some env ↔
    ∃ cs, matchSig sp ((ps.map (·.ty)).zip vs) = some cs ∧ env = mkEnv sp ps vs cs := by
  simp only [Rules.scope, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    mkEnv]
  constructor <;> rintro ⟨cs, h, rfl⟩ <;> exact ⟨cs, h, rfl⟩

theorem lookup_sparams {sp : List TV} {F : Name → Option V} {x : Name} :
    (sp.map fun tv => (tv.name, F tv.name)).lookup x = if x ∈ sp.map (·.name) then some (F x) else none := by
  induction sp with
  | nil => simp
  | cons tv sp ih =>
    simp only [List.map_cons, List.lookup_cons, ih, List.mem_cons]
    by_cases h : x = tv.name
    · subst h; simp
    · simp [h, beq_eq_false_iff_ne.2 h]

theorem lookup_none {α : Type} {l : List (Name × α)} {x : Name} (h : x ∉ l.map (·.1)) : l.lookup x = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k, b⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.lookup_cons, beq_eq_false_iff_ne.2 h.1]
    exact ih h.2

theorem look_mkEnv {g sp ps vs cs x} : look g (mkEnv sp ps vs cs) x =
    match ((ps.map (·.name)).zip (vs.map some)).lookup x with
    | some o => o
    | none => if x ∈ sp.map (·.name) then (cs.lookup x).map .type else g.lookup x := by
  rw [look, mkEnv, List.lookup_append, lookup_sparams (F := fun x => (cs.lookup x).map .type)]
  generalize ((ps.map (·.name)).zip (vs.map some)).lookup x = l
  cases l
  · by_cases h : x ∈ sp.map (·.name) <;> simp only [h, ite_true, ite_false, Option.none_or]
  · rfl

theorem map_zip_fst {α β : Type} {a : List α} {b : List β} {x} (h : x ∈ (a.zip b).map (·.1)) : x ∈ a := by
  simp only [List.mem_map] at h; obtain ⟨p, hp, rfl⟩ := h; exact (List.of_mem_zip hp).1

theorem look_new {g sp ps vs cs} {p : Param} {v : V} (hl : ps.length = vs.length) (hn : p.name ∉ ps.map (·.name)) :
    look g (mkEnv sp (ps ++ [p]) (vs ++ [v]) cs) p.name = some v := by
  rw [look_mkEnv, List.map_append, List.map_append, List.zip_append (by simpa using hl), List.lookup_append,
    lookup_none (fun h => hn (map_zip_fst h))]
  simp

theorem look_old {g sp ps vs cs cs'} {p : Param} {v : V} {x : Name} (hl : ps.length = vs.length)
    (hx : x ≠ p.name) (hc : x ∈ sp.map (·.name) → cs'.lookup x = cs.lookup x) :
    look g (mkEnv sp (ps ++ [p]) (vs ++ [v]) cs') x = look g (mkEnv sp ps vs cs) x := by
  rw [look_mkEnv, look_mkEnv, List.map_append, List.map_append, List.zip_append (by simpa using hl),
    List.lookup_append]
  have : (([p].map (·.name)).zip ([v].map some)).lookup x = none := by
    simp [List.lookup_cons, beq_eq_false_iff_ne.2 hx]
  rw [this, Option.or_none]
  generalize ((ps.map (·.name)).zip (vs.map some)).lookup x = l
  cases l
  · by_cases hs : x ∈ sp.map (·.name)
    · simp only [hs, ite_true, hc hs]
    · simp only [hs, ite_false]
  · rfl

theorem look_args {g sp cs} : {ps : List Param} → {vs : List V} → (ps.map (·.name)).Nodup →
    ∀ q ∈ (ps.map (·.name)).zip vs, look g (mkEnv sp ps vs cs) q.1 = some q.2
  | [], _, _, q, hq => by simp at hq
  | _ :: _, [], _, q, hq => by simp at hq
  | p :: ps, v :: vs, hn, q, hq => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · simp [look, mkEnv]
    · have := look_args (g := g) (sp := sp) (cs := cs) hn.2 q hq
      have hne : q.1 ≠ p.name := fun h => hn.1 (h ▸ (List.of_mem_zip hq).1)
      simpa [look, mkEnv, List.lookup_cons, beq_eq_false_iff_ne.2 hne] using this

/-- An argument whose type does not mention `x` does not change what `x` is. -/
theorem lookup_unchanged {sp : List TV} (h : Simple sp) {ps vs cs cs'} {p : Param} {v : V} {x : Name}
    (hl : ps.length = vs.length) (h1 : matchSig sp ((ps.map (·.ty)).zip vs) = some cs)
    (h2 : matchSig sp (((ps ++ [p]).map (·.ty)).zip (vs ++ [v])) = some cs')
    (hx : p.ty.mentions x = false) : cs'.lookup x = cs.lookup x := by
  rw [matchSig_simple h] at h1 h2
  have h2 := h2.1
  rw [List.map_append, List.zip_append (by simpa using hl), argConstraints_append] at h2
  obtain ⟨a, b, ha, hb, rfl⟩ := h2
  rw [h1.1] at ha; cases ha
  rw [List.lookup_append, lookup_none (l := b), Option.or_none]
  simp only [List.mem_map, not_exists, not_and]
  rintro q hq rfl
  obtain ⟨⟨r, hr, hm⟩, _⟩ := argConstraints_keys hb q hq
  simp at hr; subst hr
  simp [hx] at hm

/-- The first step of `fill`. -/
theorem fill_cons {g sp ps vs p e l s s'} {pos : List V}
    (h : Rules.fill g sp (fun _ => none) ps vs ((p, e) :: l) s = (.ok pos, s')) :
    ∃ cs v s1, matchSig sp ((ps.map (·.ty)).zip vs) = some cs ∧
      eval g (mkEnv sp ps vs cs) e s = (.ok v, s1) ∧
      Rules.fill g sp (fun _ => none) (ps ++ [p]) (vs ++ [v]) l s1 = (.ok pos, s') := by
  simp only [Rules.fill] at h
  rcases henv : Rules.scope sp ps vs with _ | env <;> rw [henv] at h <;>
    obtain ⟨v, s1, h1, h2⟩ := bind_ok.1 h
  · exact absurd h1 throw_ok
  · obtain ⟨cs, hcs, rfl⟩ := scope_eq.1 henv
    exact ⟨cs, v, s1, hcs, h1, h2⟩

/-- A wrapper that fills in all missing defaults with nested `let`s computes the same arguments as the
manual. `safe` holds for the type variables that no type in `rest` or `o` mentions, and later defaults
use only these. `ok` holds for the variables that the environment of the wrapper has right. -/
theorem lets_fill {g : NT} {sp : List TV} (hsp : Simple sp) {safe ok : Name → Prop}
    {o : Param × E} {rest : List (Param × E)} {ps vs s s' pos env}
    (hl : ps.length = vs.length)
    (hn : (ps.map (·.name) ++ (o :: rest).map (·.1.name)).Nodup)
    (hd : ∀ x ∈ sp.map (·.name), x ∉ (ps.map (·.name) ++ (o :: rest).map (·.1.name)))
    (ht : ∀ q ∈ o :: rest, ∀ x, safe x → q.1.ty.mentions x = false)
    (hrest : ∀ q ∈ rest, ∀ x, q.2.mentions x = true → x ∈ sp.map (·.name) → safe x)
    (hhead : ∀ x, o.2.mentions x = true → ok x)
    (hok : ∀ x, (x ∈ sp.map (·.name) → safe x) → ok x)
    (hinv : ∀ cs, matchSig sp ((ps.map (·.ty)).zip vs) = some cs → ∀ x, ok x → ∀ v,
      look g (mkEnv sp ps vs cs) x = some v → look g env x = some v)
    (h : Rules.fill g sp (fun _ => none) ps vs (o :: rest) s = (.ok pos, s')) :
    ∃ env' s1, evalLets g env ((o :: rest).dropLast.map fun o => (o.1.name, o.2)) s = (.ok env', s1) ∧
      evalL g env' (ps.map (E.var ·.name) ++ (o :: rest).dropLast.map (E.var ·.1.name)
        ++ ((o :: rest).getLast?.map (·.2)).toList) s1 = (.ok pos, s') := by
  induction rest generalizing ok o ps vs s env with
  | nil =>
    obtain ⟨p, e⟩ := o
    obtain ⟨cs, v, s1, hcs, hv, h⟩ := fill_cons h
    simp only [Rules.fill, pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨env, s, by simp [evalLets, pure_ok], ?_⟩
    simp only [List.dropLast_singleton, List.map_nil, List.append_nil, List.getLast?_singleton, Option.map_some,
      Option.toList_some]
    refine evalL_append (s1 := s) ?_ ?_
    · have := evalL_vars (g := g) (env := env) (ps.map (·.name)) vs (s := s) (by simpa using hl) ?_
      · simpa [List.map_map, Function.comp_def] using this
      · intro q hq
        refine hinv cs hcs q.1 (hok _ fun hs => ?_) _ (look_args (List.nodup_append.1 hn).1 q hq)
        exact absurd (List.mem_append_left _ (List.of_mem_zip hq).1) (hd _ hs)
    · simp only [evalL]
      rw [bind_of_ok (eval_mono e (fun x hx => hinv cs hcs x (hhead x hx)) hv)]
      rfl
  | cons o' rest ih =>
    obtain ⟨p, e⟩ := o
    obtain ⟨cs, v, s1, hcs, hv, h⟩ := fill_cons h
    have hpn : p.name ∉ ps.map (·.name) := fun hp =>
      (List.nodup_append.1 hn).2.2 _ hp p.name (by simp) rfl
    obtain ⟨env', s2, h1, h2⟩ := ih (ok := fun x => x ∈ sp.map (·.name) → safe x)
      (env := (p.name, some v) :: env) (ps := ps ++ [p]) (vs := vs ++ [v]) (s := s1)
      (by simp [hl]) (by simpa using hn) (by simpa using hd)
      (fun q hq => ht q (List.mem_cons_of_mem _ hq))
      (fun q hq => hrest q (List.mem_cons_of_mem _ hq))
      (fun x hx => hrest o' (by simp) x hx) (fun _ h => h)
      (fun cs' hcs' x hx w hw => by
        by_cases hxp : x = p.name
        · subst hxp
          rw [look_new hl hpn] at hw
          simpa [look] using hw
        · rw [look_old (cs := cs) hl hxp fun hs => lookup_unchanged hsp hl hcs hcs' (ht (p, e) (by simp) x (hx hs))] at hw
          have := hinv cs hcs x (hok x hx) w hw
          simpa [look, List.lookup_cons, beq_eq_false_iff_ne.2 hxp] using this) h
    refine ⟨env', s2, ?_, by simpa using h2⟩
    simp only [List.dropLast_cons_cons, List.map_cons, evalLets]
    rw [bind_of_ok (eval_mono e (fun x hx => hinv cs hcs x (hhead x hx)) hv)]
    exact h1

/-! ### Calls -/

theorem callFn_wrap {ms g f fn nt args m cs lets es env s s1 s2 as}
    (hm : ms.findSome? (applies fn args) = some (m, cs)) (hi : m.impl = .wrap lets es)
    (h1 : evalLets g (methodEnv m cs args) lets s = (.ok env, s1)) (h2 : evalL g env es s1 = (.ok as, s2)) :
    callFn ms g (f + 1) fn nt args s = callFn ms g f fn nt as s2 := by
  simp only [callFn, hm, hi]
  rw [bind_of_ok h1, bind_of_ok h2]

theorem callFn_user {ms g f fn nt args m cs s} (hm : ms.findSome? (applies fn args) = some (m, cs))
    (hi : m.impl = .user) : callFn ms g (f + 1) fn nt args s =
      (.ok { args := args.take m.ps.length, va := args.drop m.ps.length, rest := nt,
             sp := m.sp.map (cs.lookup ·.name) }, s) := by
  simp only [callFn, hm, hi]; rfl

theorem knownBy_le {opt : List (Param × E)} {x i : Nat} (h : knownBy opt x ≤ i) :
    ∀ o ∈ opt.drop i, o.1.ty.mentions x = false := by
  suffices H : ∀ (l : List (Param × E)) (n k : Nat),
      let r := (l.zipIdx n).foldl (fun k (o, i) => if o.1.ty.mentions x then i + 1 else k) k
      (r = k ∨ n < r) ∧ (∀ j o, l[j]? = some o → o.1.ty.mentions x = true → n + j < r) by
    intro o ho
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
    simp only [List.length_drop] at hj
    rw [List.getElem_drop]
    cases hc : (opt[i + j]'(by omega)).1.ty.mentions x with
    | false => rfl
    | true =>
      have : 0 + (i + j) < knownBy opt x := (H opt 0 0).2 (i + j) _ (List.getElem?_eq_getElem (by omega)) hc
      omega
  intro l
  induction l with
  | nil => simp
  | cons o l ih =>
    intro n k
    simp only [List.zipIdx_cons, List.foldl_cons]
    have ih := ih (n + 1) (if o.1.ty.mentions x then n + 1 else k)
    simp only at ih
    refine ⟨?_, ?_⟩
    · rcases ih.1 with h | h
      · rw [h]; split
        · right; omega
        · left; rfl
      · right; omega
    · rintro (_ | j) o' ho' hm
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at ho'
        subst ho'
        rcases ih.1 with h | h
        · rw [h]; simp [hm]
        · omega
      · have := ih.2 j o' (by simpa using ho') hm
        omega

theorem depOf_le {sp : List TV} {opt e i} (h : depOf sp opt e ≤ i) :
    ∀ x ∈ sp.map (·.name), e.mentions x = true → knownBy opt x ≤ i := by
  suffices H : ∀ (l : List TV) (d : Nat),
      let r := l.foldl (fun d tv => if e.mentions tv.name then max d (knownBy opt tv.name) else d) d
      d ≤ r ∧ ∀ tv ∈ l, e.mentions tv.name = true → knownBy opt tv.name ≤ r by
    intro x hx hm
    obtain ⟨tv, htv, rfl⟩ := List.mem_map.1 hx
    exact Nat.le_trans ((H sp 0).2 tv htv hm) h
  intro l
  induction l with
  | nil => simp
  | cons tv l ih =>
    intro d
    simp only [List.foldl_cons]
    have ih := ih (if e.mentions tv.name then max d (knownBy opt tv.name) else d)
    simp only at ih
    refine ⟨Nat.le_trans ?_ ih.1, ?_⟩
    · split <;> omega
    · simp only [List.mem_cons]
      rintro t (rfl | ht) hm
      · refine Nat.le_trans ?_ ih.1
        simp [hm]; omega
      · exact ih.2 t ht hm

/-- The methods in `ms` for `fn` with fewer arguments than all optional ones are the wrappers. -/
def Dispatch (ms : List Method) (fn : Fn) (sp : List TV) (req : List Param) (opt : List (Param × E)) : Prop :=
  ∀ i < opt.length, ∀ args : List V, args.length = req.length + i →
    ∀ r, applies fn args (wrapper fn sp req opt i) = some r → ms.findSome? (applies fn args) = some r

theorem findSome_unique {α : Type} {f : Nat → Option α} {i : Nat} : {n : Nat} → i < n →
    (∀ j < n, j ≠ i → f j = none) → (List.range n).findSome? f = f i
  | n + 1, hi, h => by
    rw [List.range_succ, List.findSome?_append]
    by_cases hin : i = n
    · subst hin
      have : (List.range i).findSome? f = none := by
        simp only [List.findSome?_eq_none_iff, List.mem_range]
        exact fun j hj => h j (by omega) (by omega)
      simp [this]
    · rw [findSome_unique (n := n) (by omega) fun j hj => h j (by omega)]
      simp [h n (by omega) (Ne.symm hin)]

theorem findSome_none {α β : Type} {f : α → Option β} {l : List α} (h : ∀ a ∈ l, f a = none) :
    l.findSome? f = none := by simpa [List.findSome?_eq_none_iff] using h

theorem applies_other {fn args} {m : Method} (h : m.fn ≠ fn) : applies fn args m = none := by
  simp [applies, h]

theorem wrapper_ps {fn sp req opt i} : (wrapper fn sp req opt i).ps = req ++ (opt.take i).map (·.1) := rfl

theorem wrapper_all {fn sp req opt i} (h : (((opt.drop i).drop 1).all fun o => depOf sp opt o.2 ≤ i) = true) :
    (wrapper fn sp req opt i).impl = .wrap ((opt.drop i).dropLast.map fun o => (o.1.name, o.2))
      ((req ++ (opt.take i).map (·.1)).map (E.var ·.name) ++ (opt.drop i).dropLast.map (E.var ·.1.name)
        ++ ((opt.drop i).getLast?.map (·.2)).toList) := if_pos h

theorem wrapper_one {fn sp req opt i} (h : ¬ (((opt.drop i).drop 1).all fun o => depOf sp opt o.2 ≤ i) = true) :
    (wrapper fn sp req opt i).impl = .wrap []
      ((req ++ (opt.take i).map (·.1)).map (E.var ·.name) ++ ((opt.drop i).head?.map (·.2)).toList) := if_neg h

theorem positionalDefs_fn {fn sp req opt va impl} : ∀ m ∈ positionalDefs fn sp req opt va impl, m.fn = fn := by
  simp only [positionalDefs, List.mem_append, List.mem_map, List.mem_singleton]
  rintro m (⟨i, _, rfl⟩ | rfl) <;> rfl

theorem dispatch_wrapper {fn sp req opt va impl} {before after : List Method}
    (hb : ∀ m ∈ before, m.fn ≠ fn) :
    Dispatch (before ++ positionalDefs fn sp req opt va impl ++ after) fn sp req opt := by
  intro i hi args hl r hr
  have hw : ∀ j < opt.length, j ≠ i → applies fn args (wrapper fn sp req opt j) = none := by
    intro j hj hji
    have : (wrapper fn sp req opt j).ps.length = req.length + j := by simp [wrapper_ps]; omega
    simp [applies, this, hl, wrapper]
    omega
  rw [List.append_assoc, List.findSome?_append, findSome_none fun m hm => applies_other (hb m hm)]
  simp only [positionalDefs, Option.none_or, List.append_assoc, List.findSome?_append, List.findSome?_map]
  rw [findSome_unique (f := applies fn args ∘ wrapper fn sp req opt) hi hw]
  simp [hr]

theorem applies_wrapper {fn sp req opt i} {args : List V} (hsp : Simple sp) (hi : i ≤ opt.length)
    (hl : args.length = req.length + i) {cs}
    (h : matchSig sp (((req ++ (opt.take i).map (·.1)).map (·.ty)).zip args) = some cs) :
    applies fn args (wrapper fn sp req opt i) = some (wrapper fn sp req opt i, cs) := by
  have hps : (wrapper fn sp req opt i).ps.length = args.length := by simp [wrapper_ps]; omega
  have hsub : matchSig (wrapper fn sp req opt i).sp
      (((req ++ (opt.take i).map (·.1)).map (·.ty)).zip args) = some cs := by
    refine matchSig_fewer hsp ?_ ?_ h
    · intro tv htv
      simp only [wrapper, usedTypevars_simple hsp, List.mem_filter] at htv
      exact htv.1
    · intro q hq x hx hs
      obtain ⟨tv, htv, rfl⟩ := List.mem_map.1 hs
      refine List.mem_map_of_mem ?_
      simp only [wrapper, usedTypevars_simple hsp, List.mem_filter]
      refine ⟨htv, List.any_eq_true.2 ?_⟩
      obtain ⟨p, hp, hpt⟩ := List.mem_map.1 (List.of_mem_zip hq).1
      exact ⟨p, hp, by rw [hpt]; exact hx⟩
  have hc : ((wrapper fn sp req opt i).fn == fn && (args.length == (wrapper fn sp req opt i).ps.length ||
      ((wrapper fn sp req opt i).va.isSome && args.length ≥ (wrapper fn sp req opt i).ps.length))) = true := by
    rw [hps]; simp [wrapper]
  unfold applies
  rw [ite_eq_left hc, List.drop_eq_nil_of_le (by omega), List.map_nil, List.append_nil, wrapper_ps, hsub]
  rfl

/-- What the environment of a wrapper has right: everything that the scope of the manual has. -/
theorem wrapper_env {fn sp req opt i g cs} {args : List V} (hsp : Simple sp)
    (h : matchSig sp (((req ++ (opt.take i).map (·.1)).map (·.ty)).zip args) = some cs) {x v}
    (hx : look g (mkEnv sp (req ++ (opt.take i).map (·.1)) args cs) x = some v) :
    look g (methodEnv (wrapper fn sp req opt i) cs args) x = some v := by
  change look g (mkEnv (wrapper fn sp req opt i).sp (req ++ (opt.take i).map (·.1)) args cs) x = some v
  rw [look_mkEnv] at hx ⊢
  generalize (((req ++ (opt.take i).map (·.1)).map (·.name)).zip (args.map some)).lookup x = l at hx ⊢
  cases l
  · simp only at hx ⊢
    by_cases hs : x ∈ sp.map (·.name)
    · simp only [hs, ite_true, Option.map_eq_some_iff] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      have hm : ∃ p ∈ req ++ (opt.take i).map (·.1), p.ty.mentions x = true := by
        rw [matchSig_simple hsp] at h
        have hc' : (x, c) ∈ cs := by
          obtain ⟨l1, l2, rfl, _⟩ := List.lookup_eq_some_iff.1 hc
          simp
        obtain ⟨⟨q, hq, hm⟩, _⟩ := argConstraints_keys h.1 _ hc'
        obtain ⟨p, hp, hpt⟩ := List.mem_map.1 (List.of_mem_zip hq).1
        exact ⟨p, hp, by rw [hpt]; exact hm⟩
      have : x ∈ (wrapper fn sp req opt i).sp.map (·.name) := by
        obtain ⟨tv, htv, rfl⟩ := List.mem_map.1 hs
        refine List.mem_map_of_mem ?_
        simp only [wrapper, usedTypevars_simple hsp, List.mem_filter]
        exact ⟨htv, List.any_eq_true.2 hm⟩
      simp only [this, ite_true, hc, Option.map_some]
    · have : x ∉ (wrapper fn sp req opt i).sp.map (·.name) := by
        intro hc
        obtain ⟨tv, htv, rfl⟩ := List.mem_map.1 hc
        simp only [wrapper, usedTypevars_simple hsp, List.mem_filter] at htv
        exact hs (List.mem_map_of_mem htv.1)
      simp only [hs, ite_false] at hx
      simp only [this, ite_false, hx]
  · exact hx

/-- Calling a function with `i` of its optional arguments does the same as evaluating the missing
defaults by the manual and calling the function with all arguments. -/
theorem positional_call {ms fn sp req opt g nt} (hsp : Simple sp) (hms : Dispatch ms fn sp req opt)
    (hn : (req.map (·.name) ++ opt.map (·.1.name) ++ sp.map (·.name)).Nodup) {F : Nat} :
    ∀ (k i : Nat) {args pos : List V} {s s' : List Int} {R},
      opt.length = i + k → args.length = req.length + i →
      Rules.fill g sp (fun _ => none) (req ++ (opt.take i).map (·.1)) args (opt.drop i) s = (.ok pos, s') →
      (∀ f ≥ F, callFn ms g f fn nt pos s' = R) → ∀ f ≥ F + k, callFn ms g f fn nt args s = R := by
  intro k
  induction k with
  | zero =>
    intro i args pos s s' R hk hl h hR f hf
    rw [List.drop_eq_nil_of_le (by omega)] at h
    simp only [Rules.fill, pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hR f hf
  | succ k ih =>
    intro i args pos s s' R hk hl h hR f hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hi : i < opt.length := by omega
    have hdrop : opt.drop i = opt[i] :: opt.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hpl : (req ++ (opt.take i).map (·.1)).length = args.length := by simp; omega
    have hnames : (req ++ (opt.take i).map (·.1)).map (·.name) ++ (opt.drop i).map (·.1.name)
        = req.map (·.name) ++ opt.map (·.1.name) := by
      rw [List.map_append, List.map_map, List.append_assoc]
      congr 1
      exact (List.map_append (f := fun o : Param × E => o.1.name)).symm.trans (by rw [List.take_append_drop])
    have hn' : ((req ++ (opt.take i).map (·.1)).map (·.name)).Nodup := by
      have := (List.nodup_append.1 hn).1
      rw [← hnames] at this
      exact (List.nodup_append.1 this).1
    rw [hdrop] at h
    obtain ⟨cs, v, s1, hcs, hv, h'⟩ := fill_cons (p := opt[i].1) (e := opt[i].2) h
    have hm := hms i hi args hl _ (applies_wrapper (fn := fn) hsp (by omega) hl hcs)
    have henv := fun x v => wrapper_env (fn := fn) (g := g) (x := x) (v := v) hsp hcs
    by_cases hall : (((opt.drop i).drop 1).all fun o => depOf sp opt o.2 ≤ i) = true
    · -- All missing defaults at once
      have himpl := wrapper_all (fn := fn) (req := req) hall
      obtain ⟨env', s2, h1, h2⟩ := lets_fill (g := g) hsp (safe := fun x => knownBy opt x ≤ i) (ok := fun _ => True)
        (env := methodEnv (wrapper fn sp req opt i) cs args) hpl
        (by rw [← hdrop, hnames]; exact (List.nodup_append.1 hn).1)
        (by
          rw [← hdrop, hnames]
          exact fun x hx hx' => (List.nodup_append.1 hn).2.2 x hx' x hx rfl)
        (by rw [← hdrop]; exact fun q hq x hx => knownBy_le hx q hq)
        (by
          intro q hq x hx hs
          rw [List.drop_drop, List.all_eq_true] at hall
          exact depOf_le (by simpa using hall q (by simpa [Nat.add_comm] using hq)) x hs hx)
        (fun _ _ => trivial) (fun _ _ => trivial)
        (fun cs' hcs' x _ v hv => by rw [hcs] at hcs'; cases hcs'; exact henv x v hv) h
      rw [← hdrop] at h1 h2
      rw [callFn_wrap hm himpl h1 h2]
      exact hR f (by omega)
    · -- One default, then the next method
      have himpl : (wrapper fn sp req opt i).impl =
          .wrap [] ((req ++ (opt.take i).map (·.1)).map (E.var ·.name) ++ [opt[i].2]) := by
        rw [wrapper_one hall, hdrop]; rfl
      have h2 : evalL g (methodEnv (wrapper fn sp req opt i) cs args)
          ((req ++ (opt.take i).map (·.1)).map (E.var ·.name) ++ [opt[i].2]) s = (.ok (args ++ [v]), s1) := by
        refine evalL_append (s1 := s) ?_ ?_
        · have := evalL_vars (g := g) (env := methodEnv (wrapper fn sp req opt i) cs args)
            ((req ++ (opt.take i).map (·.1)).map (·.name)) args (s := s) (by simpa using hpl)
            fun q hq => henv _ _ (look_args hn' q hq)
          simpa only [List.map_map, Function.comp_def] using this
        · simp only [evalL]
          rw [bind_of_ok (eval_mono _ (fun x _ => henv x) hv)]
          rfl
      rw [callFn_wrap hm himpl (s1 := s) (env := methodEnv (wrapper fn sp req opt i) cs args) rfl h2]
      refine ih (i + 1) (args := args ++ [v]) (by omega) (by simp; omega) ?_ hR f (by omega)
      have : (opt.take (i + 1)).map (·.1) = (opt.take i).map (·.1) ++ [opt[i].1] := by
        rw [List.take_succ_eq_append_getElem hi, List.map_append]; rfl
      rw [this, ← List.append_assoc]
      exact h'

/-- The method with all arguments. -/
theorem dispatch_full {fn sp req opt va impl cs} {before after : List Method} {args : List V}
    (hb : ∀ m ∈ before, m.fn ≠ fn)
    (hl : args.length = req.length + opt.length ∨ (va.isSome = true ∧ req.length + opt.length ≤ args.length))
    (h : matchSig sp (((req ++ opt.map (·.1)).map (·.ty)).zip args ++
      (args.drop (req.length + opt.length)).map (((va.map (·.ty)).getD .any, ·))) = some cs) :
    (before ++ positionalDefs fn sp req opt va impl ++ after).findSome? (applies fn args) =
      some ({ fn, sp, ps := req ++ opt.map (·.1), va, impl }, cs) := by
  have hw : ∀ m ∈ (List.range opt.length).map (wrapper fn sp req opt), applies fn args m = none := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hm
    have hj := List.mem_range.1 hj
    have : (wrapper fn sp req opt j).ps.length = req.length + j := by simp [wrapper_ps]; omega
    simp only [applies, this]
    simp [wrapper]
    omega
  have hf : applies fn args { fn, sp, ps := req ++ opt.map (·.1), va, impl } =
      some ({ fn, sp, ps := req ++ opt.map (·.1), va, impl }, cs) := by
    have hlen : (req ++ opt.map (·.1)).length = req.length + opt.length := by simp
    have hc : (fn == fn && (args.length == (req ++ opt.map (·.1)).length ||
        (va.isSome && args.length ≥ (req ++ opt.map (·.1)).length))) = true := by
      rw [hlen]; rcases hl with h | ⟨h1, h2⟩
      · simp [h]
      · simp [h1, h2]
    unfold applies
    rw [ite_eq_left hc]
    simp only [hlen, h]
    rfl
  rw [List.append_assoc, List.findSome?_append, findSome_none fun m hm => applies_other (hb m hm)]
  simp only [positionalDefs, Option.none_or, List.append_assoc, List.findSome?_append, findSome_none hw]
  simp [hf]

/-! ### The rules of the manual -/

/-- The steps of a call that succeeds by the manual. -/
theorem callM_ok {d : Def} {g nt args o s s'} (h : Rules.callM d g nt args s = (.ok o, s')) :
    let npos := min args.length (d.req.length + d.opt.length)
    let i := npos - d.req.length
    let ps := d.req ++ d.opt.map (·.1)
    d.req.length ≤ args.length ∧ (d.va.isSome = true ∨ args.length ≤ d.req.length + d.opt.length) ∧
    ∃ pos s1 all cs,
      Rules.fill g d.sp (fun _ => none) (d.req ++ (d.opt.take i).map (·.1)) (args.take npos) (d.opt.drop i) s
        = (.ok pos, s1) ∧
      Rules.fill g d.sp (fun x => nt.lookup x) ps pos (d.kws.map fun (p, e) => (p, e.getD (.undefKw p.name))) s1
        = (.ok all, s') ∧
      (d.rest = true ∨ nt.filter (fun p => !d.kws.any (·.1.name == p.1)) = []) ∧
      matchSig d.sp (((ps ++ d.kws.map (·.1)).map (·.ty)).zip all ++
        (args.drop npos).map ((d.va.map (·.ty)).getD .any, ·)) = some cs ∧
      o = { args := all.drop pos.length ++ pos, va := args.drop npos,
            rest := nt.filter fun p => !d.kws.any (·.1.name == p.1), sp := d.sp.map fun tv => cs.lookup tv.name } := by
  simp only [Rules.callM] at h
  split at h
  · obtain ⟨_, _, h, _⟩ := bind_ok.1 h; exact absurd h throw_ok
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, not_or, not_and, Nat.not_lt] at hc
    obtain ⟨pos, s1, h1, h⟩ := bind_ok.1 h
    obtain ⟨all, s2, h2, h⟩ := bind_ok.1 h
    split at h
    · obtain ⟨_, _, h, _⟩ := bind_ok.1 h; exact absurd h throw_ok
    · rename_i hr
      generalize hcs : matchSig d.sp _ = r at h
      cases r with
      | some cs =>
        obtain ⟨rfl, rfl⟩ := pure_ok.1 h
        refine ⟨hc.1, ?_, pos, s1, all, cs, h1, h2, ?_, hcs, rfl⟩
        · cases hva : d.va with
          | none => right; exact hc.2 (by simp [hva])
          | some _ => simp
        · cases hr' : d.rest with
          | true => simp
          | false => right; simpa [hr'] using hr
      | none => exact absurd h throw_ok

theorem fill_length {g sp gi l} : ∀ {ps vs s s'} {all : List V},
    Rules.fill g sp gi ps vs l s = (.ok all, s') → all.length = vs.length + l.length := by
  induction l with
  | nil => intro ps vs s s' all h; simp only [Rules.fill, pure_ok] at h; simp [h.1]
  | cons o l ih =>
    obtain ⟨p, e⟩ := o
    intro ps vs s s' all h
    simp only [Rules.fill] at h
    generalize gi p.name = r at h
    generalize Rules.scope sp ps vs = r' at h
    cases r <;> cases r' <;> dsimp only at h <;> obtain ⟨v, s1, _, h2⟩ := bind_ok.1 h <;> simp [ih h2] <;> omega

theorem run_ok {α : Type} {x : M α} {o : α} {log : List Int} :
    (let (o, log) := x.run []; (o, log.reverse)) = ((.ok o, log) : Except Err α × List Int) ↔
      x [] = (.ok o, log.reverse) := by
  show ((x []).1, (x []).2.reverse) = _ ↔ _
  rcases x [] with ⟨a, l⟩
  constructor
  · intro h; cases h; simp
  · intro h; cases h; simp

theorem zip_take {α β : Type} : (a : List α) → (b : List β) → a.zip (b.take a.length) = a.zip b
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: a, _ :: b => by simp [zip_take a b]

end JuliaLean.Proofs.JuliaLowering.src.desugaring.functions
