import JuliaLean.Proofs.JuliaLowering.src.desugaring.functions.Positional

/-!
Functions with keyword arguments do what the manual says, when they have no type variables and no
argument has the name of a type that a keyword uses.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.desugaring.functions

open JuliaLean.JuliaLowering.functions

/-! ### Matching without type variables -/

theorem argConstraints_nil {a : List (Ty × V)} :
    argConstraints [] a = some [] ↔ ∀ q ∈ a, isa q.2 q.1 = true := by
  have hc : ∀ {t c}, (constraints [] t c).isSome = true ↔ constraints [] t c = some [] := by
    intro t c
    rcases h : constraints [] t c with _ | cs
    · simp
    · simp [constraints_closed (sp := []) (by simp) h]
  induction a with
  | nil => simp [argConstraints]
  | cons q a ih =>
    obtain ⟨t, v⟩ := q
    simp only [argConstraints, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, List.append_eq_nil_iff, List.mem_cons, forall_eq_or_imp]
    refine Iff.trans ?_ (and_congr (Iff.rfl (a := isa v t = true)) ih)
    simp only [isa, hc]
    constructor
    · rintro ⟨_, h1, _, h2, rfl, rfl⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨_, h1, _, h2, rfl, rfl⟩

theorem matchSig_nil {a : List (Ty × V)} {cs} :
    matchSig [] a = some cs ↔ cs = [] ∧ ∀ q ∈ a, isa q.2 q.1 = true := by
  rw [matchSig_simple (by simp [Simple]), ← argConstraints_nil]
  simp only [List.map_nil]
  constructor
  · rintro ⟨h, _⟩
    have : cs = [] := by
      rcases cs with _ | ⟨p, cs⟩
      · rfl
      · have := (argConstraints_keys h p (by simp)).2; simp at this
    exact ⟨this, this ▸ h⟩
  · rintro ⟨rfl, h⟩; exact ⟨h, by simp, by simp⟩

/-! ### The values of the keywords -/

/-- One step of `fill`, without type variables. -/
theorem fill_step {g gi ps vs p e l s s'} {all : List V}
    (h : Rules.fill g [] gi ps vs ((p, e) :: l) s = (.ok all, s')) :
    ∃ v s1, (gi p.name = some v ∧ s1 = s ∨ gi p.name = none ∧ eval g (mkEnv [] ps vs []) e s = (.ok v, s1)) ∧
      Rules.fill g [] gi (ps ++ [p]) (vs ++ [v]) l s1 = (.ok all, s') := by
  simp only [Rules.fill] at h
  generalize hr : gi p.name = r at h ⊢
  cases r with
  | some v =>
    obtain ⟨v', s1, h1, h2⟩ := bind_ok.1 h
    obtain ⟨rfl, rfl⟩ := pure_ok.1 h1
    exact ⟨v, s, .inl ⟨rfl, rfl⟩, h2⟩
  | none =>
    generalize hs : Rules.scope [] ps vs = r' at h
    cases r' <;> dsimp only at h <;> obtain ⟨v, s1, h1, h2⟩ := bind_ok.1 h
    · exact absurd h1 throw_ok
    · obtain ⟨cs, hcs, rfl⟩ := scope_eq.1 hs
      obtain ⟨rfl, _⟩ := matchSig_nil.1 hcs
      exact ⟨v, s1, .inr ⟨rfl, h1⟩, h2⟩

theorem resolveTy_id {g env} : (t : Ty) → {s : List Int} →
    (∀ x, t.mentions x = true → look g env x = some (.type (.atom x))) → resolveTy g env t s = (.ok t, s)
  | .any, _, _ => rfl
  | .nm x, s, h => by
    simp only [resolveTy]
    rw [bind_of_ok (lookup_ok.2 ⟨h x (by simp [Ty.mentions]), rfl⟩)]
    rfl
  | .vec t, s, h => by
    simp only [resolveTy]
    rw [bind_of_ok (resolveTy_id t fun x hx => h x (by simpa [Ty.mentions] using hx))]
    rfl
  | .orNothing t, s, h => by
    simp only [resolveTy]
    rw [bind_of_ok (resolveTy_id t fun x hx => h x (by simpa [Ty.mentions] using hx))]
    rfl

/-- The environment `env` has the right values after the arguments `ps`, for the variables in `ok`. -/
def Right (g : NT) (ps : List Param) (vs : List V) (env : Env) (ok : Name → Prop) : Prop :=
  ∀ x, ok x → ∀ v, look g (mkEnv [] ps vs []) x = some v → look g env x = some v

theorem Right.push {g ps vs env ok} {p : Param} {v : V} (h : Right g ps vs env ok) (hl : ps.length = vs.length)
    (hn : p.name ∉ ps.map (·.name)) : Right g (ps ++ [p]) (vs ++ [v]) ((p.name, some v) :: env) ok := by
  intro x hx w hw
  by_cases hxp : x = p.name
  · subst hxp; rw [look_new hl hn] at hw; simpa [look] using hw
  · rw [look_old (cs := []) hl hxp (by simp)] at hw
    simpa [look, List.lookup_cons, beq_eq_false_iff_ne.2 hxp] using h x hx w hw

theorem Right.skip {g ps vs env ok} {p : Param} {v : V} (h : Right g ps vs env ok) (hl : ps.length = vs.length)
    (hp : ¬ ok p.name) : Right g (ps ++ [p]) (vs ++ [v]) env ok := by
  intro x hx w hw
  have hxp : x ≠ p.name := fun e => hp (e ▸ hx)
  rw [look_old (cs := []) hl hxp (by simp)] at hw
  exact h x hx w hw

/-- `Core.kwcall` gives each keyword the value of the manual. With `ssa`, the defaults do not mention
keywords. -/
theorem evalKws_fill {g : NT} {nt : NT} {ssa : Bool} {ok : Name → Prop} {l : List KwArg} {ps vs s s' all env}
    (hl : ps.length = vs.length)
    (hn : (ps.map (·.name) ++ l.map (·.name)).Nodup)
    (hok : if ssa then ∀ k ∈ l, ¬ ok k.name else True)
    (hd : ∀ k ∈ l, ∀ x, k.dflt.mentions x = true → ok x)
    (ht : ∀ k ∈ l, ∀ x, k.ty.mentions x = true →
      look g env x = some (.type (.atom x)) ∧ x ∉ l.map (·.name))
    (hinv : Right g ps vs env ok)
    (h : Rules.fill g [] (fun x => nt.lookup x) ps vs (l.map fun k => (⟨k.name, k.ty⟩, k.dflt)) s = (.ok all, s')) :
    ∃ w, all = vs ++ w ∧ w.length = l.length ∧
      ((∀ q ∈ (l.map (·.ty)).zip w, isa q.2 q.1 = true) →
        ∃ env', evalKws g ssa nt env l s = (.ok (w, env'), s') ∧
          ∀ x, x ∉ l.map (·.name) → look g env' x = look g env x) := by
  induction l generalizing ps vs s env with
  | nil =>
    simp only [List.map_nil, Rules.fill, pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, rfl, fun _ => ⟨env, by simp [evalKws, pure_ok], fun _ _ => rfl⟩⟩
  | cons k l ih =>
    obtain ⟨v, s1, hv, h⟩ := fill_step h
    have hkn : k.name ∉ ps.map (·.name) := fun hp => (List.nodup_append.1 hn).2.2 _ hp k.name (by simp) rfl
    let env1 : Env := if ssa then env else (k.name, some v) :: env
    have hlook : ∀ x, x ≠ k.name → look g env1 x = look g env x := by
      intro x hx
      cases ssa <;> simp [env1, look, List.lookup_cons, beq_eq_false_iff_ne.2 hx]
    have hinv1 : Right g (ps ++ [⟨k.name, k.ty⟩]) (vs ++ [v]) env1 ok := by
      cases ssa with
      | true => exact hinv.skip hl (by simpa using (by simpa using hok : _ ∧ _).1)
      | false => exact hinv.push hl hkn
    obtain ⟨w, rfl, hw, hk⟩ := ih (ps := ps ++ [⟨k.name, k.ty⟩]) (vs := vs ++ [v]) (s := s1) (env := env1)
      (by simp [hl]) (by simpa using hn)
      (by cases ssa <;> simp_all) (fun k' hk' => hd k' (by simp [hk']))
      (fun k' hk' x hx => by
        have := ht k' (by simp [hk']) x hx
        simp only [List.map_cons, List.mem_cons, not_or] at this
        exact ⟨by rw [hlook x this.2.1]; exact this.1, this.2.2⟩) hinv1 h
    refine ⟨v :: w, by simp, by simp [hw], fun hisa => ?_⟩
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hisa
    obtain ⟨env', he, hlk⟩ := hk hisa.2
    refine ⟨env', ?_, fun x hx => ?_⟩
    · have hval : kwValue g nt env k s = (.ok v, s1) := by
        unfold kwValue
        rcases hv with ⟨hnt, rfl⟩ | ⟨hnt, hv⟩ <;> dsimp only at hnt <;> rw [hnt] <;> dsimp only
        · cases k.check with
          | false => rfl
          | true =>
            simp only [ite_true]
            refine (bind_of_ok (resolveTy_id k.ty fun x hx => (ht k (by simp) x hx).1)).trans ?_
            simp only [hisa.1, Bool.not_true]
            rfl
        · exact eval_mono _ (fun x hx => hinv x (hd k (by simp) x hx)) hv
      simp only [evalKws]
      rw [bind_of_ok hval, bind_of_ok he]
      rfl
    · simp only [List.map_cons, List.mem_cons, not_or] at hx
      rw [hlk x hx.2, hlook x hx.1]

/-- Without keywords in the call, `let k = e; ...` gives the values of the manual. -/
theorem evalLets_fill {g : NT} {l : List (Param × E)} {ps vs s s' all env}
    (hl : ps.length = vs.length) (hn : (ps.map (·.name) ++ l.map (·.1.name)).Nodup)
    (hinv : Right g ps vs env fun _ => True)
    (h : Rules.fill g [] (fun _ => none) ps vs l s = (.ok all, s')) :
    ∃ w env', all = vs ++ w ∧ w.length = l.length ∧
      evalLets g env (l.map fun o => (o.1.name, o.2)) s = (.ok env', s') ∧
      Right g (ps ++ l.map (·.1)) all env' fun _ => True := by
  induction l generalizing ps vs s env with
  | nil =>
    simp only [Rules.fill, pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], env, by simp, rfl, by simp [evalLets, pure_ok], by simpa using hinv⟩
  | cons o l ih =>
    obtain ⟨p, e⟩ := o
    obtain ⟨v, s1, hv, h⟩ := fill_step h
    simp only [reduceCtorEq, false_and, true_and, false_or] at hv
    have hpn : p.name ∉ ps.map (·.name) := fun hp => (List.nodup_append.1 hn).2.2 _ hp p.name (by simp) rfl
    obtain ⟨w, env', rfl, hw, he, hr⟩ := ih (ps := ps ++ [p]) (vs := vs ++ [v]) (by simp [hl])
      (by simpa using hn) (hinv.push hl hpn) h
    refine ⟨v :: w, env', by simp, by simp [hw], ?_, by simpa using hr⟩
    simp only [List.map_cons, evalLets]
    rw [bind_of_ok (eval_mono e (fun x _ => hinv x trivial) hv)]
    exact he

/-- When no default mentions a keyword, evaluating them all in the scope of the arguments gives the
values of the manual. -/
theorem evalL_fill {g : NT} {ok : Name → Prop} {l : List (Param × E)} {ps vs s s' all env}
    (hl : ps.length = vs.length) (hok : ∀ o ∈ l, ¬ ok o.1.name)
    (hd : ∀ o ∈ l, ∀ x, o.2.mentions x = true → ok x) (hinv : Right g ps vs env ok)
    (h : Rules.fill g [] (fun _ => none) ps vs l s = (.ok all, s')) :
    ∃ w, all = vs ++ w ∧ w.length = l.length ∧ evalL g env (l.map (·.2)) s = (.ok w, s') := by
  induction l generalizing ps vs s with
  | nil =>
    simp only [Rules.fill, pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, rfl, by simp [evalL, pure_ok]⟩
  | cons o l ih =>
    obtain ⟨p, e⟩ := o
    obtain ⟨v, s1, hv, h⟩ := fill_step h
    simp only [reduceCtorEq, false_and, true_and, false_or] at hv
    obtain ⟨w, rfl, hw, he⟩ := ih (ps := ps ++ [p]) (vs := vs ++ [v]) (by simp [hl])
      (fun o ho => hok o (by simp [ho])) (fun o ho => hd o (by simp [ho]))
      (hinv.skip hl (hok (p, e) (by simp))) h
    refine ⟨v :: w, by simp, by simp [hw], ?_⟩
    simp only [List.map_cons, evalL]
    rw [bind_of_ok (eval_mono e (fun x hx => hinv x (hd (p, e) (by simp) x hx)) hv), bind_of_ok he]
    rfl

/-! ### Calls -/

theorem fill_prefix {g gi l} : ∀ {ps vs s s'} {all : List V},
    Rules.fill g [] gi ps vs l s = (.ok all, s') → ∃ w, all = vs ++ w := by
  induction l with
  | nil => intro ps vs s s' all h; simp only [Rules.fill, pure_ok] at h; exact ⟨[], by simp [h.1]⟩
  | cons o l ih =>
    obtain ⟨p, e⟩ := o
    intro ps vs s s' all h
    obtain ⟨v, s1, _, h⟩ := fill_step h
    obtain ⟨w, rfl⟩ := ih h
    exact ⟨v :: w, by simp⟩

/-- Reading the arguments back from a right environment. -/
theorem Right.args {g ps vs env ok} (h : Right g ps vs env ok) (hl : ps.length = vs.length)
    (hn : (ps.map (·.name)).Nodup) (hok : ∀ p ∈ ps, ok p.name) {s} :
    evalL g env ((ps.map (·.name)).map .var) s = (.ok vs, s) :=
  evalL_vars _ _ (by simpa using hl) fun q hq => by
    obtain ⟨p, hp, hpq⟩ := List.mem_map.1 (List.of_mem_zip hq).1
    exact h q.1 (hpq ▸ hok p hp) q.2 (look_args hn q hq)

theorem callFn_noKw {ms g f fn nt args m cs lets kws names env s s1 s2 s3 vk vp}
    (hm : ms.findSome? (applies fn args) = some (m, cs)) (hi : m.impl = .noKw lets kws names)
    (h1 : evalLets g (methodEnv m cs args) lets s = (.ok env, s1)) (h2 : evalL g env kws s1 = (.ok vk, s2))
    (h3 : evalL g env (names.map .var) s2 = (.ok vp, s3)) :
    callFn ms g (f + 1) fn nt args s = callFn ms g f .body [] (vk ++ vp ++ args.drop m.ps.length) s3 := by
  simp only [callFn, hm, hi]
  rw [bind_of_ok h1, bind_of_ok h2, bind_of_ok h3]

theorem callFn_withKw {ms g f fn nt args m cs ssa rest names env s s1 s2 vk vp} {kws : List KwArg}
    (hm : ms.findSome? (applies fn args) = some (m, cs)) (hi : m.impl = .withKw ssa kws rest names)
    (h1 : evalKws g ssa nt (if ssa then kws.map (fun k => (k.name, none)) ++ methodEnv m cs args
      else methodEnv m cs args) kws s = (.ok (vk, env), s1))
    (hr : rest = true ∨ nt.filter (fun p => !kws.any (·.name == p.1)) = [])
    (h3 : evalL g env (names.map .var) s1 = (.ok vp, s2)) :
    callFn ms g (f + 1) fn nt args s =
      callFn ms g f .body (nt.filter fun p => !kws.any (·.name == p.1)) (vk ++ vp ++ args.drop m.ps.length) s2 := by
  simp only [callFn, hm, hi]
  rw [bind_of_ok h1]
  have : (!rest && !(nt.filter fun p => !kws.any (·.name == p.1)).isEmpty) = false := by
    rcases hr with h | h <;> simp [h]
  simp only [this]
  exact bind_of_ok h3

/-- Calling a function with all optional arguments or fewer: `pos` are the values of the required and
optional arguments by the manual, `va` those of the vararg. -/
theorem to_full {ms fn req opt g nt} (hms : Dispatch ms fn [] req opt)
    (hn : (req.map (·.name) ++ opt.map (·.1.name)).Nodup) {F : Nat} {args pos s s1 R}
    (hl : req.length ≤ args.length)
    (h : let npos := min args.length (req.length + opt.length)
      Rules.fill g [] (fun _ => none) (req ++ (opt.take (npos - req.length)).map (·.1)) (args.take npos)
        (opt.drop (npos - req.length)) s = (.ok pos, s1))
    (hR : ∀ f ≥ F, callFn ms g f fn nt (pos ++ args.drop (min args.length (req.length + opt.length))) s1 = R) :
    pos.length = req.length + opt.length ∧
      ∀ f ≥ F + opt.length, callFn ms g f fn nt args s = R := by
  have hlen := fill_length h
  simp only [List.length_take, List.length_drop] at hlen
  refine ⟨by omega, fun f hf => ?_⟩
  by_cases hfew : args.length ≤ req.length + opt.length
  · have hmin : min args.length (req.length + opt.length) = args.length := by omega
    simp only [hmin, List.take_length, List.drop_length, List.append_nil] at h hR
    exact positional_call (F := F) (by simp [Simple]) hms (by simpa using hn)
      (opt.length - (args.length - req.length)) (args.length - req.length) (by omega) (by omega) h hR f (by omega)
  · have hmin : min args.length (req.length + opt.length) = req.length + opt.length := by omega
    have hopt : opt.drop (req.length + opt.length - req.length) = [] := List.drop_eq_nil_of_le (by omega)
    simp only [hmin, hopt, Rules.fill, pure_ok] at h hR
    obtain ⟨rfl, rfl⟩ := h
    rw [List.take_append_drop] at hR
    exact hR f (by omega)

/-- The environment of the method with all positional arguments. -/
theorem full_env {ps va impl fn} {pos extra : List V} (hl : ps.length = pos.length) :
    methodEnv { fn, sp := [], ps, va, impl } [] (pos ++ extra) = mkEnv [] ps pos [] := by
  simp only [methodEnv, mkEnv, List.map_nil, List.append_nil, List.map_append]
  rw [← zip_take, List.take_append_of_le_length (by simp [hl]), List.length_map, hl]
  congr 1
  exact List.take_of_length_le (by simp)

theorem look_global {g ps vs x} (h : x ∉ ps.map (·.name)) : look g (mkEnv [] ps vs []) x = g.lookup x := by
  rw [look_mkEnv, lookup_none fun hc => h (map_zip_fst hc)]
  simp

theorem look_skip {g : NT} {env : Env} {l : List Name} {x : Name} (h : x ∉ l) :
    look g (l.map (fun x => (x, none)) ++ env) x = look g env x := by
  rw [look, List.lookup_append, lookup_none (by simpa [List.map_map, Function.comp_def] using h)]
  rfl

theorem applies_ok {m : Method} {args : List V} {cs}
    (hl : args.length = m.ps.length ∨ (m.va.isSome = true ∧ m.ps.length ≤ args.length))
    (h : matchSig m.sp ((m.ps.map (·.ty)).zip args ++
      (args.drop m.ps.length).map (((m.va.map (·.ty)).getD .any, ·))) = some cs) :
    applies m.fn args m = some (m, cs) := by
  have hc : (m.fn == m.fn && (args.length == m.ps.length || (m.va.isSome && args.length ≥ m.ps.length))) = true := by
    rcases hl with h | ⟨h1, h2⟩
    · simp [h]
    · simp [h1, h2]
  unfold applies
  rw [ite_eq_left hc]
  simp only [h]
  rfl

/-- Pairs from two lists, with more elements in the second. -/
theorem zip_append_right {α β : Type} {a : List α} {b c : List β} (h : a.length = b.length) :
    a.zip (b ++ c) = a.zip b := by
  rw [← zip_take, List.take_append_of_le_length (by omega), zip_take]

end JuliaLean.Proofs.JuliaLowering.src.desugaring.functions
