import JuliaLean.Registry.Types
import JuliaLean.Proofs.JuliaLowering.src.desugaring.functions.Keywords

/-!
Function definitions of `desugaring.jl` (`desugaring/functions.lean`) against the rules of the manual
(`desugaring/functions/Rules.lean`).
-/

namespace JuliaLean.Proofs.JuliaLowering.src.desugaring.functions

open JuliaLean.JuliaLowering.functions

deriving instance DecidableEq for Except

/-- The names of the arguments and type variables are all different, as Julia requires. -/
def Def.wf (d : Def) : Prop :=
  (d.req.map (·.name) ++ d.opt.map (·.1.name) ++ d.kws.map (·.1.name) ++ d.sp.map (·.name)).Nodup

instance (d : Def) : Decidable (Def.wf d) := inferInstanceAs (Decidable (List.Nodup _))

/-! ### Optional arguments -/

/-- When a call of a function without keywords succeeds by the manual, it gives the same value and
evaluates the same default values in the same order. -/
def defaultsByRules : Prop :=
  ∀ (d : Def) (g : NT) (args : List V) (o : Out) (log : List Int), Def.wf d → d.kws = [] → d.rest = false →
    Rules.call d g [] args = (.ok o, log) → call d g [] args = (.ok o, log)

/-- `f(x, v::V=Int[], t=S) where {S, V<:Vector{S}}` -/
private def boundDef : Def :=
  { sp := [{ name := 30 }, { name := 31, ub := .vec (.nm 30) }]
    req := [{ name := 10, ty := .any }]
    opt := [({ name := 11, ty := .nm 31 }, .lit (.vec tInt)), ({ name := 12, ty := .any }, .var 30)] }

theorem defaultsByRules_refuted : ¬ defaultsByRules := by
  intro h
  have := h boundDef [] [.int 1]
    { args := [.int 1, .vec tInt, .type (.atom tInt)], va := [], rest := [], sp := [some (.atom tInt), some (.vec tInt)] }
    [] (by decide) rfl rfl (by decide)
  exact absurd this (by decide)

/-- `defaultsByRules` when no bound of a type variable names a type variable. -/
def defaultsByRulesSimple : Prop :=
  ∀ (d : Def) (g : NT) (args : List V) (o : Out) (log : List Int), Def.wf d → d.kws = [] → d.rest = false →
    (∀ tv ∈ d.sp, ∀ x ∈ d.sp.map (·.name), tv.ub.mentions x = false) →
    Rules.call d g [] args = (.ok o, log) → call d g [] args = (.ok o, log)

theorem defaultsByRulesSimple_proven : defaultsByRulesSimple := by
  intro d g args o log hwf hk hr hsp h
  have h := callM_ok (run_ok.1 h)
  simp only [hk, List.map_nil, Rules.fill, pure_ok, List.append_nil, List.any_nil, List.filter_nil] at h
  obtain ⟨hl1, hl2, pos, s1, all, cs, h1, ⟨rfl, rfl⟩, _, hm, rfl⟩ := h
  refine run_ok.2 ?_
  generalize g ++ baseGlobals = g at h1 ⊢
  have hdef : desugar d = [] ++ positionalDefs .main d.sp d.req d.opt d.va .user ++ [] := by
    simp [desugar, hk, hr]
  have hlen := fill_length h1
  simp only [List.drop_length, List.nil_append]
  by_cases hfew : args.length ≤ d.req.length + d.opt.length
  · have hmin : min args.length (d.req.length + d.opt.length) = args.length := by omega
    simp only [hmin, List.take_length, List.drop_length, List.map_nil, List.append_nil] at h1 hm hlen ⊢
    have hposl : pos.length = d.req.length + d.opt.length := by
      simp only [List.length_drop] at hlen; omega
    refine positional_call (F := 1) (opt := d.opt) (req := d.req) (sp := d.sp) hsp ?_ ?_
      (d.opt.length - (args.length - d.req.length)) (args.length - d.req.length) (by omega) (by omega) h1 ?_
      (2 * d.opt.length + 3) (by omega)
    · rw [hdef]; exact dispatch_wrapper (by simp)
    · simpa [Def.wf, hk] using hwf
    · intro f hf
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rw [callFn_user (m := { fn := .main, sp := d.sp, ps := d.req ++ d.opt.map (·.1), va := d.va, impl := .user })
        (cs := cs) ?_ rfl]
      · have : (d.req ++ d.opt.map (·.1)).length = pos.length := by simp [hposl]
        simp only [this, List.take_length, List.drop_length]
      · rw [hdef]
        refine dispatch_full (by simp) (.inl hposl) ?_
        rw [← hposl, List.drop_length]
        simpa using hm
  · have hmin : min args.length (d.req.length + d.opt.length) = d.req.length + d.opt.length := by omega
    have hopt : d.opt.drop (d.req.length + d.opt.length - d.req.length) = [] :=
      List.drop_eq_nil_of_le (by omega)
    simp only [hmin, hopt, Rules.fill, pure_ok] at h1 hm ⊢
    obtain ⟨rfl, h1⟩ := h1
    show callFn (desugar d) g (2 * d.opt.length + 2 + 1) .main [] args [] = _
    rw [callFn_user (m := { fn := .main, sp := d.sp, ps := d.req ++ d.opt.map (·.1), va := d.va, impl := .user })
        (cs := cs) ?_ rfl, h1]
    · have : (d.req ++ d.opt.map (·.1)).length = d.req.length + d.opt.length := by simp
      simp only [this]
    · rw [hdef]
      refine dispatch_full (by simp) (.inr ⟨hl2.resolve_right hfew, by omega⟩) ?_
      rw [← hm]
      congr 2
      have : (d.req ++ d.opt.map (·.1)).length = d.req.length + d.opt.length := by simp
      have hz := zip_take ((d.req ++ d.opt.map (·.1)).map (·.ty)) args
      rw [List.length_map, this] at hz
      simpa using hz.symm

/-! ### Keyword arguments -/

/-- When all arguments of a call are given, including every keyword, and their types match the
signature, the call succeeds and passes them on. -/
def givenKeywords : Prop :=
  ∀ (d : Def) (g : NT) (nt : NT) (args : List V) (o : Out), Def.wf d →
    args.length = d.req.length + d.opt.length → (∀ k ∈ d.kws, nt.lookup k.1.name ≠ none) →
    Rules.call d g nt args = (.ok o, []) → call d g nt args = (.ok o, [])

/-- `f(x::Union{T,Nothing}; k::T) where {T}` -/
private def unboundDef : Def :=
  { sp := [{ name := 30 }], req := [{ name := 10, ty := .orNothing (.nm 30) }]
    kws := [({ name := 11, ty := .nm 30 }, none)] }

theorem givenKeywords_refuted : ¬ givenKeywords := by
  intro h
  have := h unboundDef [] [(11, .int 2)] [.nothing]
    { args := [.int 2, .nothing], va := [], rest := [], sp := [some (.atom tInt)] }
    (by decide) rfl (by decide) (by decide)
  exact absurd this (by decide)

/-- `givenKeywords` for definitions without type variables. -/
def givenKeywordsPlain : Prop :=
  ∀ (d : Def) (g : NT) (nt : NT) (args : List V) (o : Out), Def.wf d → d.sp = [] →
    args.length = d.req.length + d.opt.length → (∀ k ∈ d.kws, nt.lookup k.1.name ≠ none) →
    Rules.call d g nt args = (.ok o, []) → call d g nt args = (.ok o, [])

/-- `f(; Int=1, k::Int=2)` -/
private def shadowDef : Def :=
  { kws := [({ name := tInt, ty := .any }, some (.lit (.int 1))), ({ name := 11, ty := .nm tInt }, some (.lit (.int 2)))] }

theorem givenKeywordsPlain_refuted : ¬ givenKeywordsPlain := by
  intro h
  have := h shadowDef [] [(tInt, .int 5), (11, .int 3)] []
    { args := [.int 5, .int 3], va := [], rest := [], sp := [] }
    (by decide) rfl rfl (by decide) (by decide)
  exact absurd this (by decide)

/-- `kw_defaults` with the names. -/
private def dflts (d : Def) : List (Param × E) := d.kws.map fun (p, e) => (p, e.getD (.undefKw p.name))

private def isOrdered (d : Def) : Bool :=
  (dflts d).any fun o => (d.kws.map (·.1.name)).any fun x => o.2.mentions x

private def bodyMethod (d : Def) : Method :=
  { fn := .body, sp := [], ps := d.kws.map (·.1) ++ (d.req ++ d.opt.map (·.1)), va := d.va, impl := .user }

private theorem desugar_kw {d : Def} (hsp : d.sp = []) (h : ¬ (d.kws = [] ∧ d.rest = false)) :
    ∃ check : Param → Bool, desugar d = [bodyMethod d] ++
      positionalDefs .main [] d.req d.opt d.va
        (if isOrdered d then .noKw ((dflts d).map fun o => (o.1.name, o.2)) ((d.kws.map (·.1.name)).map .var)
            ((d.req ++ d.opt.map (·.1)).map (·.name))
         else .noKw [] ((dflts d).map (·.2)) ((d.req ++ d.opt.map (·.1)).map (·.name))) ++
      positionalDefs .kwcall [] d.req d.opt d.va
        (.withKw (!isOrdered d) ((dflts d).map fun o => ⟨o.1.name, o.1.ty, check o.1, o.2⟩) d.rest
          ((d.req ++ d.opt.map (·.1)).map (·.name))) := by
  have hc : (d.kws.isEmpty && !d.rest) = false := by
    cases hk : d.kws <;> cases hr : d.rest <;> simp_all
  refine ⟨fun p => !(p.ty matches .any), ?_⟩
  unfold desugar
  rw [hc]
  simp only [Bool.false_eq_true, ite_false, hsp, dflts, isOrdered, bodyMethod, List.map_map, List.any_map,
    Function.comp_def, usedTypevars, List.foldr_nil, List.singleton_append, List.cons_append, List.nil_append,
    List.map_nil, List.filter_nil, List.any_nil, Bool.not_false, Bool.and_true]
  rfl

/-- A successful call gives the value of the manual, and evaluates the same defaults in the same
order, when the function has no type variables and no argument has the name of a type in the
declaration of a keyword. `g` holds globals other than the types. -/
def keywordsByRules : Prop :=
  ∀ (d : Def) (g : NT) (nt : NT) (args : List V) (o : Out) (log : List Int), Def.wf d → d.sp = [] →
    (∀ p ∈ g, tyNames.length ≤ p.1) →
    (∀ k ∈ d.kws, ∀ x, k.1.ty.mentions x = true → x < tyNames.length ∧
      x ∉ d.req.map (·.name) ++ d.opt.map (·.1.name) ++ d.kws.map (·.1.name)) →
    Rules.call d g nt args = (.ok o, log) → call d g nt args = (.ok o, log)

theorem keywordsByRules_proven : keywordsByRules := by
  intro d g nt args o log hwf hsp hg hty h
  by_cases hplain : d.kws = [] ∧ d.rest = false
  · -- No keywords
    have hnt : nt = [] := by
      obtain ⟨_, _, _, _, _, _, _, _, hr, _⟩ := callM_ok (run_ok.1 h)
      rw [hplain.1, hplain.2] at hr
      cases nt with
      | nil => rfl
      | cons p nt => simp at hr
    subst hnt
    exact defaultsByRulesSimple_proven d g args o log hwf hplain.1 hplain.2 (by simp [hsp]) h
  have hbase : ∀ x < tyNames.length, (g ++ baseGlobals).lookup x = some (.type (.atom x)) := by
    intro x hx
    rw [List.lookup_append, lookup_none (l := g), Option.none_or]
    · revert x; decide
    · intro hc
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
      have := hg p hp; omega
  have h := callM_ok (run_ok.1 h)
  refine run_ok.2 ?_
  generalize g ++ baseGlobals = g at h hbase ⊢
  simp only [hsp, List.map_nil] at h
  obtain ⟨hl1, hl2, pos, s1, all, cs, h1, h2, hr, hm, rfl⟩ := h
  obtain ⟨rfl, hisa⟩ := matchSig_nil.1 hm
  have hnames : (d.req.map (·.name) ++ d.opt.map (·.1.name) ++ d.kws.map (·.1.name)).Nodup := by
    simpa [Def.wf, hsp] using hwf
  have hpn : ((d.req ++ d.opt.map (·.1)).map (·.name)) = d.req.map (·.name) ++ d.opt.map (·.1.name) := by
    simp [List.map_map, Function.comp_def]
  have hdn : (dflts d).map (·.1.name) = d.kws.map (·.1.name) := by simp [dflts, List.map_map, Function.comp_def]
  have hdt : (dflts d).map (·.1.ty) = (d.kws.map (·.1)).map (·.ty) := by
    simp [dflts, List.map_map, Function.comp_def]
  have hposn : ((d.req ++ d.opt.map (·.1)).map (·.name)).Nodup := by
    rw [hpn]; exact (List.nodup_append.1 hnames).1
  have hdisj : ∀ x ∈ (d.req ++ d.opt.map (·.1)).map (·.name), x ∉ d.kws.map (·.1.name) := by
    rw [hpn]; exact fun x hx hx' => (List.nodup_append.1 hnames).2.2 x hx x hx' rfl
  have hpk : ((d.req ++ d.opt.map (·.1)).map (·.name) ++ (dflts d).map (·.1.name)).Nodup := by
    rw [hpn, hdn]; exact hnames
  obtain ⟨check, hms⟩ := desugar_kw hsp hplain
  let ps := d.req ++ d.opt.map (·.1)
  let va := args.drop (min args.length (d.req.length + d.opt.length))
  have hposl : pos.length = d.req.length + d.opt.length := by
    have := fill_length h1
    simp only [List.length_take, List.length_drop] at this; omega
  have hpsl : ps.length = pos.length := by simp [ps, hposl]
  have hdl : d.kws.map (fun (p, e) => (p, e.getD (.undefKw p.name))) = dflts d := rfl
  rw [hdl] at h2
  have hall : all.length = pos.length + d.kws.length := by simpa [dflts] using fill_length h2
  -- The arguments match the signature
  have hisaP : ∀ w, all = pos ++ w → (∀ q ∈ (ps.map (·.ty)).zip pos, isa q.2 q.1 = true) ∧
      (∀ q ∈ ((d.kws.map (·.1)).map (·.ty)).zip w, isa q.2 q.1 = true) ∧
      (∀ q ∈ va.map ((d.va.map (·.ty)).getD .any, ·), isa q.2 q.1 = true) := by
    rintro w rfl
    rw [List.map_append, List.zip_append (by simp [hposl])] at hisa
    exact ⟨fun q hq => hisa q (by simp only [List.mem_append]; exact .inl (.inl hq)),
      fun q hq => hisa q (by simp only [List.mem_append]; exact .inl (.inr hq)),
      fun q hq => hisa q (by simp only [List.mem_append]; exact .inr hq)⟩
  have hsig : ∀ w, all = pos ++ w → matchSig [] ((ps.map (·.ty)).zip (pos ++ va) ++
      ((pos ++ va).drop (d.req.length + d.opt.length)).map ((d.va.map (·.ty)).getD .any, ·)) = some [] := by
    intro w hw
    obtain ⟨h1, _, h3⟩ := hisaP w hw
    refine matchSig_nil.2 ⟨rfl, fun q hq => ?_⟩
    rw [zip_append_right (by simpa using hpsl), ← hposl, List.drop_left] at hq
    exact (List.mem_append.1 hq).elim (h1 q) (h3 q)
  have hvalen : (pos ++ va).length = d.req.length + d.opt.length ∨
      (d.va.isSome = true ∧ d.req.length + d.opt.length ≤ (pos ++ va).length) := by
    rcases hl2 with h | h
    · exact .inr ⟨h, by simp [hposl]⟩
    · left; simp [va, hposl]; omega
  -- The body method
  have hbody : ∀ w, all = pos ++ w → ∀ rest s, ∀ f ≥ 1, callFn (desugar d) g f .body rest (w ++ pos ++ va) s =
      (.ok { args := w ++ pos, va, rest, sp := [] }, s) := by
    intro w hw rest s f hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hwl : w.length = d.kws.length := by rw [hw, List.length_append] at hall; omega
    have hbl : (bodyMethod d).ps.length = (w ++ pos).length := by
      simp [bodyMethod, hwl, hposl]
    have : applies .body (w ++ pos ++ va) (bodyMethod d) = some (bodyMethod d, []) := by
      refine applies_ok (m := bodyMethod d) ?_ ?_
      · rw [hbl]
        rcases hvalen with h | ⟨h, _⟩
        · left; simp only [List.length_append] at h ⊢; omega
        · exact .inr ⟨h, by simp⟩
      · obtain ⟨h1, h2, h3⟩ := hisaP w hw
        refine matchSig_nil.2 ⟨rfl, fun q hq => ?_⟩
        rw [zip_append_right (by simpa using hbl), hbl, List.drop_left] at hq
        rcases List.mem_append.1 hq with hq | hq
        · simp only [bodyMethod] at hq
          rw [List.map_append, List.zip_append (by simp [hwl])] at hq
          exact (List.mem_append.1 hq).elim (h2 q) (h1 q)
        · exact h3 q hq
    rw [callFn_user (m := bodyMethod d) (cs := []) (by
        rw [hms]; simp only [List.singleton_append, List.cons_append, List.findSome?_cons, this]) rfl, hbl,
      List.take_left, List.drop_left]
    rfl
  suffices H : ∃ w, all = pos ++ w ∧ ∀ f ≥ 1,
      callFn (desugar d) g (f + 1) (if nt.isEmpty then .main else .kwcall) nt (pos ++ va) s1 =
        callFn (desugar d) g f .body (nt.filter fun p => !d.kws.any (·.1.name == p.1)) (w ++ pos ++ va)
          log.reverse by
    obtain ⟨w, hw, hcall⟩ := H
    have hdisp : Dispatch (desugar d) (if nt.isEmpty then .main else .kwcall) [] d.req d.opt := by
      rw [hms]
      cases nt.isEmpty with
      | true => exact dispatch_wrapper (before := [bodyMethod d]) (by simp [bodyMethod])
      | false =>
        have := dispatch_wrapper (fn := .kwcall) (sp := []) (req := d.req) (opt := d.opt) (va := d.va)
          (after := []) (before := [bodyMethod d] ++ positionalDefs .main [] d.req d.opt d.va
            (if isOrdered d then .noKw ((dflts d).map fun o => (o.1.name, o.2)) ((d.kws.map (·.1.name)).map .var)
              ((d.req ++ d.opt.map (·.1)).map (·.name))
            else .noKw [] ((dflts d).map (·.2)) ((d.req ++ d.opt.map (·.1)).map (·.name))))
          (impl := .withKw (!isOrdered d) ((dflts d).map fun o => ⟨o.1.name, o.1.ty, check o.1, o.2⟩) d.rest
            ((d.req ++ d.opt.map (·.1)).map (·.name)))
          (by
            intro m hm
            rcases List.mem_append.1 hm with hm | hm
            · simp only [List.mem_singleton] at hm; subst hm; simp [bodyMethod]
            · rw [positionalDefs_fn m hm]; simp)
        simpa using this
    refine (to_full hdisp (List.nodup_append.1 hnames).1 (F := 2) hl1 h1 (R := (.ok _, log.reverse)) ?_).2
      (2 * d.opt.length + 3) (by omega)
    intro f hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [hcall f (by omega), hbody w hw _ _ f (by omega), hw, List.drop_left]
  let kwNames := d.kws.map (·.1.name)
  have hpnk : ∀ p ∈ ps, p.name ∉ kwNames := fun p hp => hdisj _ (List.mem_map_of_mem hp)
  have hkn : ∀ o ∈ dflts d, o.1.name ∈ kwNames := fun o ho => by
    show _ ∈ d.kws.map (·.1.name); rw [← hdn]; exact List.mem_map_of_mem (f := fun o : Param × E => o.1.name) ho
  -- A default mentions a keyword only when `isOrdered`
  have hord : isOrdered d = false → ∀ o ∈ dflts d, ∀ x, o.2.mentions x = true → x ∉ kwNames := by
    intro h o ho x hx hc
    simp only [isOrdered, List.any_eq_false] at h
    exact h o ho (List.any_eq_true.2 ⟨x, hc, hx⟩)
  obtain ⟨w0, hw0⟩ := fill_prefix h2
  have hsig := hsig w0 hw0
  have hposlen : (d.req ++ d.opt.map (·.1)).length = pos.length := hpsl
  cases nt with
  | nil =>
    have hfull := fun impl after => dispatch_full (fn := .main) (sp := []) (impl := impl) (cs := [])
      (before := [bodyMethod d]) (after := after) (by simp [bodyMethod]) hvalen hsig
    cases ho : isOrdered d with
    | true =>
      obtain ⟨w, env', hw, hwl, he, hrt⟩ := evalLets_fill (g := g) (ps := ps) hpsl hpk
        (env := mkEnv [] ps pos []) (fun _ _ _ h => h) h2
      have hread : ∀ q ∈ ((ps ++ (dflts d).map (·.1)).map (·.name)).zip all, look g env' q.1 = some q.2 :=
        fun q hq => hrt _ trivial _ (look_args (by
          rw [List.map_append, List.map_map]; exact hpk) q hq)
      rw [hw, List.map_append, List.zip_append (by simpa using hpsl)] at hread
      refine ⟨w, hw, fun f _ => ?_⟩
      have hm := (congrArg (List.findSome? (applies .main (pos ++ va))) hms).trans (hfull _ _)
      refine (callFn_noKw (s1 := log.reverse) (s2 := log.reverse) (s3 := log.reverse) hm (by rw [ho]; rfl)
        (by rw [full_env hposlen]; exact he)
        (evalL_vars _ w (by simp [hwl, dflts]) fun q hq => hread q (List.mem_append.2 (.inr (by
          rw [List.map_map]; exact hdn.symm ▸ hq))))
        (evalL_vars _ pos (by rw [List.length_map]; exact hposlen) fun q hq => hread q (List.mem_append.2 (.inl hq)))).trans ?_
      dsimp only
      rw [hposlen, List.drop_left]
      rfl
    | false =>
      obtain ⟨w, hw, hwl, he⟩ := evalL_fill (g := g) (ps := ps) (ok := fun x => x ∉ kwNames) hpsl
        (fun o ho hc => hc (hkn o ho)) (hord ho) (env := mkEnv [] ps pos []) (fun _ _ _ h => h) h2
      refine ⟨w, hw, fun f _ => ?_⟩
      have hm := (congrArg (List.findSome? (applies .main (pos ++ va))) hms).trans (hfull _ _)
      refine (callFn_noKw (s1 := s1) (s2 := log.reverse) (s3 := log.reverse) hm (by rw [ho]; rfl)
        (by rw [full_env hposlen]; rfl) he
        (evalL_vars _ pos (by simpa using hposlen) fun q hq => look_args hposn q hq)).trans ?_
      dsimp only
      rw [hposlen, List.drop_left]
      rfl
  | cons p nt =>
    have hm := (congrArg (List.findSome? (applies .kwcall (pos ++ va))) hms).trans <|
      (congrArg _ (List.append_nil _).symm).trans <| dispatch_full (fn := .kwcall) (sp := []) (cs := []) (after := [])
        (by
          intro m hm
          rcases List.mem_append.1 hm with hm | hm
          · simp only [List.mem_singleton] at hm; subst hm; simp [bodyMethod]
          · rw [positionalDefs_fn m hm]; simp) hvalen hsig
    let env0 : Env := mkEnv [] ps pos []
    let env : Env := if !isOrdered d then kwNames.map (fun x => (x, none)) ++ env0 else env0
    have hlook : ∀ x, x ∉ kwNames → look g env x = look g env0 x := by
      intro x hx
      cases ho : isOrdered d with
      | true => simp [env, ho]
      | false => simp only [env, ho, Bool.not_false, ite_true]; exact look_skip hx
    let K : List KwArg := (dflts d).map fun o => ⟨o.1.name, o.1.ty, check o.1, o.2⟩
    have hKn : K.map (·.name) = kwNames := by
      show _ = d.kws.map (·.1.name); rw [← hdn]; simp [K, List.map_map, Function.comp_def]
    have hK : ∀ k ∈ K, ∃ o ∈ dflts d, k = ⟨o.1.name, o.1.ty, check o.1, o.2⟩ := by
      intro k hk; obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hk; exact ⟨o, ho, rfl⟩
    obtain ⟨w, hw, hwl, hev⟩ := evalKws_fill (g := g) (nt := p :: nt) (ssa := !isOrdered d)
      (ok := fun x => isOrdered d = true ∨ x ∉ kwNames) (l := K) (ps := ps) (env := env) hpsl
      (by rw [hKn]; show (_ ++ d.kws.map (·.1.name)).Nodup; rw [← hdn]; exact hpk)
      (by
        cases ho : isOrdered d with
        | true => simp
        | false =>
          simp only [Bool.not_false, ite_true]
          intro k hk
          obtain ⟨o, ho, rfl⟩ := hK k hk
          simpa using hkn o ho)
      (by
        intro k hk x hx
        obtain ⟨o, ho, rfl⟩ := hK k hk
        cases hor : isOrdered d with
        | true => exact .inl rfl
        | false => exact .inr (hord hor o ho x hx))
      (by
        intro k hk x hx
        obtain ⟨o, ho, rfl⟩ := hK k hk
        obtain ⟨k', hk', rfl⟩ := List.mem_map.1 ho
        obtain ⟨h8, hno⟩ := hty k' hk' x hx
        rw [← hpn] at hno
        simp only [List.mem_append, not_or] at hno
        rw [hKn]
        exact ⟨by rw [hlook x hno.2, look_global hno.1]; exact hbase x h8, hno.2⟩)
      (by
        intro x hx v hv
        cases ho : isOrdered d with
        | true => simpa [env, ho] using hv
        | false =>
          rw [ho] at hx
          rw [hlook x (hx.resolve_left (by simp))]
          exact hv)
      (by
        have : K.map (fun k => ((⟨k.name, k.ty⟩ : Param), k.dflt)) = dflts d := by
          simp [K, List.map_map, Function.comp_def]
        rw [this]; exact h2)
    have hKt : K.map (·.ty) = (d.kws.map (·.1)).map (·.ty) := by
      rw [← hdt]; simp [K, List.map_map, Function.comp_def]
    obtain ⟨env', he, hlk⟩ := hev (by rw [hKt]; exact (hisaP w hw).2.1)
    have hfilter : ∀ q : Name × V, K.any (·.name == q.1) = d.kws.any (·.1.name == q.1) := by
      intro q; simp [K, dflts, List.any_map, Function.comp_def]
    refine ⟨w, hw, fun f _ => ?_⟩
    refine (callFn_withKw (s1 := log.reverse) (s2 := log.reverse) (kws := K) hm rfl
      (by
        rw [full_env hposlen]
        have : K.map (fun k => (k.name, (none : Option V))) = kwNames.map fun x => (x, none) := by
          rw [← hKn]; simp only [List.map_map, Function.comp_def]
        rw [this]; exact he)
      (by simp only [hfilter]; exact hr)
      (evalL_vars _ pos (by simpa using hposlen) fun q hq => ?_)).trans ?_
    · have hq1 : q.1 ∉ kwNames := hdisj _ (List.of_mem_zip hq).1
      rw [hlk _ (by rw [hKn]; exact hq1), hlook _ hq1]
      exact look_args hposn q hq
    · dsimp only
      rw [hposlen, List.drop_left]
      simp only [hfilter]

/-! ### Registry -/

open JuliaLean.Registry

private def src : String := "JuliaLowering/src/desugaring.jl"
private def positional : List String := ["optional_positional_defs(ctx, src, mtable, sparams, argl, body, rett)",
  "select_used_typevars(uses, typevars)"]
private def keywords : List String := "keywords_method_def_expr(ctx, src, mtable, sparams, argl, body, rett, overlay)" :: positional
private def manual : String := "doc/src/manual/functions.md (Optional Arguments, Keyword Arguments, Evaluation Scope of Default Values)"

/-- Registry entries of the function definitions in `desugaring.jl`. -/
def entries : List Entry := [
  { id := "lowering-default-sparam-bound", juliaFile := src, juliaFns := positional,
    statement := "When a call of a function without keywords succeeds by the manual, with missing optional arguments set to their defaults from left to right, it gives the same value and evaluates the same defaults in the same order.",
    source := manual, status := .refuted, prop := ``defaultsByRules, thm := some ``defaultsByRules_refuted,
    issue := "none found; related #23926 (queries in bugs/lowering-default-sparam-bound.yaml); fix in JuliaLang/julia#66178 (open PR)",
    notes := "Counterexample: f(1) for f(x, v::V=Int[], t=S) where {S, V<:Vector{S}}." },
  { id := "lowering-defaults-by-rules", juliaFile := src, juliaFns := positional,
    statement := "The same, for functions where no bound of a type variable names a type variable.",
    source := manual, status := .proven, prop := ``defaultsByRulesSimple, thm := some ``defaultsByRulesSimple_proven,
    notes := "The definition model is for the types and defaults that its header lists. A type variable has one type; Julia can also choose a Union for it." },
  { id := "lowering-kw-check-unbound-sparam", juliaFile := src, juliaFns := keywords,
    statement := "A call that gives all arguments and all keywords passes them on, when their types match the signature.",
    source := manual, status := .refuted, prop := ``givenKeywords, thm := some ``givenKeywords_refuted,
    issue := "none found; related #23926 (queries in bugs/lowering-kw-check-unbound-sparam.yaml); fix in JuliaLang/julia#66179 (open PR)",
    notes := "Counterexample: f(nothing; k=2) for f(x::Union{T,Nothing}; k::T) where {T}." },
  { id := "lowering-kw-type-shadowed", juliaFile := src, juliaFns := keywords,
    statement := "The same, for functions without type variables.",
    source := manual, status := .refuted, prop := ``givenKeywordsPlain, thm := some ``givenKeywordsPlain_refuted,
    issue := "none found; related #60195 (queries in bugs/lowering-kw-type-shadowed.yaml)",
    notes := "Counterexample: f(; Int=5, k=3) for f(; Int=1, k::Int=2)." },
  { id := "lowering-keywords-by-rules", juliaFile := src, juliaFns := keywords,
    statement := "A successful call with optional and keyword arguments gives the value of the manual and evaluates the same defaults in the same order, when the function has no type variables and no argument has the name of a type in the declaration of a keyword.",
    source := manual, status := .proven, prop := ``keywordsByRules, thm := some ``keywordsByRules_proven,
    notes := "Covers varargs, kw... and required keywords. Calls that fail are not part of it: which error comes first is not in the manual." }
]

end JuliaLean.Proofs.JuliaLowering.src.desugaring.functions
