import JuliaLean.Proofs.Compiler.src.stmtinfo.Items

/-!
Lemmas on `materialize_inference_edges` (`Compiler/src/stmtinfo.jl`): which items of the list and
of the proofs in it are in the flat list. The results are in `Proofs/Compiler/src/stmtinfo.lean`.
No registry entries.
-/

namespace JuliaLean.Proofs.Compiler.src.stmtinfo

open JuliaLean.Compiler.Reinfer JuliaLean.Compiler.StmtInfo

theorem key_inj {a b : Edge} {k} (h : key? a = some k) (h' : key? b = some k) : a = b := by
  cases a <;> cases b <;> simp_all [key?] <;> (subst h; simp_all)

/-- An edge that is a key of `standalone`. -/
def isPlain : Edge → Bool
  | .ci _ | .mi _ | .method _ | .binding _ => true
  | _ => false

theorem isPlain_key {t : Edge} (h : isPlain t = true) : ∃ k, key? t = some k := by
  cases t <;> simp_all [isPlain, key?]

/-- `Item.Ok`, and no marker before a proof. -/
def SrcOk (i : Item) : Prop := i.Ok ∧ ∀ p, i ≠ .call true (.proof p)

/-- `t` is in the list as a dispatch edge, or as a target of a lookup without a marker. -/
def Has (its : List Item) (t : Edge) : Prop :=
  (∃ pa, .call pa t ∈ its) ∨ ∃ k a ts, .group false k a ts ∈ its ∧ t ∈ ts

theorem Has.mono {its its' t} (h : Has its t) (hs : ∀ i ∈ its, i ∈ its') : Has its' t := by
  rcases h with ⟨pa, h⟩ | ⟨k, a, ts, h, ht⟩
  · exact .inl ⟨pa, hs _ h⟩
  · exact .inr ⟨k, a, ts, hs _ h, ht⟩

/-- The state of the flattening, with `its` the items of `st.edges`. -/
structure Inv (env : EdgeEnv) (its : List Item) (st : MState) : Prop where
  edges : st.edges = encodeL its
  ok : ∀ i ∈ its, i.Ok
  noProof : ∀ pa p, .call pa (.proof p) ∉ its
  alone : ∀ k b, st.standalone.lookup k = some b → ∃ t, key? t = some k ∧ Has its t
  marked : ∀ t, .call true t ∈ its → isPlain t = true ∧ ∃ k b, key? t = some k ∧ st.standalone.lookup k = some b
  cache : ∀ k sigs, st.invokes.lookup k = some sigs → ∀ t ∈ sigs, ∃ x, .sig t x ∈ its ∧ cacheKey env t x = k

/-- The item is in the state. For a dispatch edge without a marker, `standalone` says that the
marker goes away. -/
def InState (env : EdgeEnv) (its : List Item) (st : MState) : Item → Prop
  | .call pa t => isPlain t = true →
      Has its t ∧ (pa = false → ∃ k, key? t = some k ∧ st.standalone.lookup k = some false)
  | .group pa k a ts => .group pa k a ts ∈ its
  | .sig t x => ∃ t', invokesigEqual env t' t = true ∧ .sig t' x ∈ its

/-- A step only adds items, and an unmarked target stays unmarked. -/
structure Ext (its : List Item) (st : MState) (its' : List Item) (st' : MState) : Prop where
  sub : ∀ i ∈ its, i ∈ its'
  alone : ∀ k, st.standalone.lookup k = some false → st'.standalone.lookup k = some false
  seen : ∀ p ∈ st.seenProofs, p ∈ st'.seenProofs

theorem Ext.rfl' (its st) : Ext its st its st := ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
theorem Ext.trans {a s b t c u} (h1 : Ext a s b t) (h2 : Ext b t c u) : Ext a s c u :=
  ⟨fun i h => h2.sub i (h1.sub i h), fun k h => h2.alone k (h1.alone k h), fun p h => h2.seen p (h1.seen p h)⟩

theorem InState.mono {env its st its' st' i} (h : InState env its st i) (he : Ext its st its' st') :
    InState env its' st' i := by
  cases i with
  | call pa t =>
    intro ht
    obtain ⟨h1, h2⟩ := h ht
    refine ⟨h1.mono he.sub, fun hpa => ?_⟩
    obtain ⟨k, hk, hl⟩ := h2 hpa
    exact ⟨k, hk, he.alone k hl⟩
  | group => exact he.sub _ h
  | sig t x => obtain ⟨t', h1, h2⟩ := h; exact ⟨t', h1, he.sub _ h2⟩

theorem lookup_cons {β : Type} (k k' : Nat × Nat) (b : β) (l : List ((Nat × Nat) × β)) :
    List.lookup k ((k', b) :: l) = if k = k' then some b else l.lookup k := by
  rw [List.lookup_cons]
  by_cases h : k = k'
  · subst h; simp
  · simp [h, beq_eq_false_iff_ne.2 h]

/-! ### One step for each kind of item -/

theorem step_plain (env : EdgeEnv) (n : Nat) (b : Bool) (t : Edge) (rest : List Edge) (st : MState)
    (k : Nat × Nat) (ht : isPlain t = true) (hk : key? t = some k) :
    materializeLoop env (n + 1) b (t :: rest) st = materializeLoop env n false rest
      { st with standalone := (k, false) :: st.standalone
                edges := if (st.standalone.lookup k).isSome then st.edges else st.edges ++ [t] } := by
  cases t <;> simp only [isPlain, Bool.false_eq_true] at ht <;>
    simp only [materializeLoop, hk, Option.getD_some]

theorem step_marked (env : EdgeEnv) (n : Nat) (t : Edge) (rest : List Edge) (st : MState)
    (k : Nat × Nat) (ht : isPlain t = true) (hk : key? t = some k) :
    materializeLoop env (n + 1) false (.possiblyAmbiguous :: t :: rest) st =
      if (st.standalone.lookup k).isSome then materializeLoop env n false rest st
      else materializeLoop env n false rest
        { st with standalone := (k, true) :: st.standalone
                  edges := st.edges ++ [.possiblyAmbiguous, t] } := by
  cases t <;> simp only [isPlain, Bool.false_eq_true] at ht <;>
    simp only [materializeLoop, hk, Option.getD_some]

theorem step_group (env : EdgeEnv) (n : Nat) (b : Bool) (k : Int) (a : Sig) (ts rest : List Edge)
    (st : MState) (hl : ts.length = k.natAbs) :
    materializeLoop env (n + 1) b (.int k :: .ty a :: (ts ++ rest)) st =
      materializeLoop env n false rest
        { st with edges := st.edges ++ .int k :: .ty a :: ts
                  standalone := if b then st.standalone else markTargets st.standalone ts } := by
  have ht : List.take k.natAbs (ts ++ rest) = ts := by rw [← hl]; simp
  have hd : List.drop k.natAbs (ts ++ rest) = rest := by rw [← hl]; simp
  rw [materializeLoop]
  simp [ht, hd, hl]

theorem step_sig (env : EdgeEnv) (n : Nat) (b : Bool) (t : Sig) (x : Edge) (rest : List Edge)
    (st : MState) :
    materializeLoop env (n + 1) b (.ty t :: x :: rest) st =
      materializeLoop env n false rest
        { st with invokes := (recordInvokeEdge env st.invokes t x).1
                  edges := if (recordInvokeEdge env st.invokes t x).2 then st.edges ++ [.ty t, x]
                    else st.edges } := by
  rw [materializeLoop]

theorem mark_lookup (ts : List Edge) : ∀ (l : List ((Nat × Nat) × Bool)) (k : Nat × Nat),
    (∀ t ∈ ts, isTarget t = true) →
    ((markTargets l ts).lookup k = some false ∨ (markTargets l ts).lookup k = l.lookup k) ∧
    ((∃ t ∈ ts, key? t = some k) → (markTargets l ts).lookup k = some false) ∧
    (∀ b, (markTargets l ts).lookup k = some b → l.lookup k = some b ∨ ∃ t ∈ ts, key? t = some k) := by
  induction ts with
  | nil => intro l k _; exact ⟨.inr rfl, by simp, fun b h => .inl h⟩
  | cons t ts ih =>
    intro l k h
    obtain ⟨k', hk'⟩ : ∃ k', key? t = some k' := isPlain_key (by
      have := h t (by simp); cases t <;> simp_all [isTarget, isPlain])
    have hm : markTargets l (t :: ts) = markTargets ((k', false) :: l) ts := by
      have := h t (by simp)
      rw [markTargets, hk']
      cases t <;> simp_all [isTarget, isStandaloneKind]
    obtain ⟨h1, h2, h3⟩ := ih ((k', false) :: l) k fun x hx => h x (by simp [hx])
    rw [hm]
    rw [lookup_cons] at h1 h3
    refine ⟨?_, ?_, ?_⟩
    · rcases h1 with h1 | h1
      · exact .inl h1
      · split at h1
        · exact .inl h1
        · exact .inr h1
    · rintro ⟨x, hx, hxk⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [hk'] at hxk
        obtain rfl := Option.some.inj hxk
        rcases h1 with h1 | h1
        · exact h1
        · simpa using h1
      · exact h2 ⟨x, hx, hxk⟩
    · intro b hb
      rcases h3 b hb with h3 | ⟨x, hx, hxk⟩
      · split at h3
        · rename_i he; exact .inr ⟨t, by simp, by rw [hk', he]⟩
        · exact .inl h3
      · exact .inr ⟨x, by simp [hx], hxk⟩

instance : LawfulBEq (Nat ⊕ (Nat × Nat)) where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | exact congrArg _ (eq_of_beq (show (_ == _) = true from h))
      | cases h
  rfl {a} := by
    cases a with
    | inl a => exact (beq_self_eq_true a : (a == a) = true)
    | inr a => exact (beq_self_eq_true a : (a == a) = true)

/-- A cached pair is one that was recorded with an equal signature and the same target. -/
theorem record_spec (env : EdgeEnv) (its : List Item) (cache : EdgeCache) (t : Sig) (x : Edge)
    (hx : isTarget x = true ∨ x = .methodTable)
    (hok : ∀ t x, .sig t x ∈ its → isTarget x = true ∨ x = .methodTable)
    (h : ∀ k sigs, cache.lookup k = some sigs → ∀ t ∈ sigs, ∃ x, Item.sig t x ∈ its ∧ cacheKey env t x = k) :
    ((recordInvokeEdge env cache t x).2 = false → (recordInvokeEdge env cache t x).1 = cache ∧
      ∃ t', invokesigEqual env t' t = true ∧ .sig t' x ∈ its) ∧
    (∀ its' : List Item, (∀ i ∈ its, i ∈ its') → .sig t x ∈ its' →
      ∀ k sigs, (recordInvokeEdge env cache t x).1.lookup k = some sigs → ∀ t ∈ sigs,
        ∃ x, .sig t x ∈ its' ∧ cacheKey env t x = k) := by
  have same : ∀ {t1 y}, (isTarget y = true ∨ y = .methodTable) →
      cacheKey env t1 y = cacheKey env t x → y = x := by
    intro t1 y hy he
    rcases hx with hx | rfl <;> rcases hy with hy | rfl
    · cases y <;> cases x <;> simp_all [isTarget, cacheKey, key?]
    · cases x <;> simp_all [isTarget, cacheKey]
    · cases y <;> simp_all [isTarget, cacheKey]
    · rfl
  have look : ∀ (k k' : Nat ⊕ (Nat × Nat)) (v : List Sig), List.lookup k ((k', v) :: cache) =
      if k = k' then some v else cache.lookup k := by
    intro k k' v
    rw [List.lookup_cons]
    by_cases h : k = k'
    · subst h; simp
    · simp [h, beq_eq_false_iff_ne.2 h]
  unfold recordInvokeEdge
  simp only
  split
  · refine ⟨by simp, fun its' hs hm k sigs hl t1 ht1 => ?_⟩
    rw [look] at hl
    split at hl
    · rename_i he
      cases hl
      cases List.mem_singleton.1 ht1
      exact ⟨x, hm, he.symm⟩
    · obtain ⟨y, hy, hk⟩ := h k sigs hl t1 ht1
      exact ⟨y, hs _ hy, hk⟩
  · rename_i sigs0 h0
    split
    · rename_i ha
      refine ⟨fun _ => ⟨rfl, ?_⟩, fun its' hs hm k sigs hl t1 ht1 => ?_⟩
      · obtain ⟨t', ht', he⟩ := List.any_eq_true.1 ha
        obtain ⟨y, hy, hk⟩ := h _ _ h0 t' ht'
        obtain rfl := same (hok _ _ hy) hk
        exact ⟨t', he, hy⟩
      · obtain ⟨y, hy, hk⟩ := h k sigs hl t1 ht1
        exact ⟨y, hs _ hy, hk⟩
    · refine ⟨by simp, fun its' hs hm k sigs hl t1 ht1 => ?_⟩
      rw [look] at hl
      split at hl
      · rename_i he
        cases hl
        rcases List.mem_append.1 ht1 with ht1 | ht1
        · obtain ⟨y, hy, hk⟩ := h _ _ h0 t1 ht1
          exact ⟨y, hs _ hy, hk.trans he.symm⟩
        · cases List.mem_singleton.1 ht1
          exact ⟨x, hm, he.symm⟩
      · obtain ⟨y, hy, hk⟩ := h k sigs hl t1 ht1
        exact ⟨y, hs _ hy, hk⟩

/-- The item is in the state, and if it is a proof, its edges are being added. -/
def Done (env : EdgeEnv) (its : List Item) (st : MState) (i : Item) : Prop :=
  InState env its st i ∧ ∀ q pa, i = .call pa (.proof q) → q ∈ st.seenProofs

theorem Done.mono {env its st its' st' i} (h : Done env its st i) (he : Ext its st its' st') :
    Done env its' st' i := ⟨h.1.mono he, fun q pa hi => he.seen q (h.2 q pa hi)⟩

/-- What the flattening of a list does: the new state has the items of the list, and the items of
every proof it has seen meanwhile. -/
def LoopPost (env : EdgeEnv) (P : Nat → List Item) (src its : List Item) (st st' : MState) : Prop :=
  ∃ its', Inv env its' st' ∧ Ext its st its' st' ∧ (∀ i ∈ src, Done env its' st' i) ∧
    ∀ p ∈ st'.seenProofs, p ∈ st.seenProofs ∨ ∀ i ∈ P p, Done env its' st' i

theorem LoopPost.cons {env P i src its its1 st st1 st'} (h : LoopPost env P src its1 st1 st')
    (h1 : Ext its st its1 st1) (hs : st1.seenProofs = st.seenProofs) (hi : InState env its1 st1 i)
    (hp : ∀ p pa, i ≠ .call pa (.proof p)) : LoopPost env P (i :: src) its st st' := by
  obtain ⟨its', a1, a2, a3, a5⟩ := h
  refine ⟨its', a1, h1.trans a2, ?_, hs ▸ a5⟩
  intro j hj
  rcases List.mem_cons.1 hj with rfl | hj
  · exact Done.mono ⟨hi, fun q pa h => absurd h (hp q pa)⟩ a2
  · exact a3 j hj

theorem loop_spec (env : EdgeEnv) (P : Nat → List Item)
    (hrefl : ∀ a, env.tyEgal a a = true)
    (hP : ∀ p, env.proofEdges p = encodeL (P p) ∧ ∀ i ∈ P p, SrcOk i) :
    ∀ (n : Nat) (src its : List Item) (st st' : MState), (∀ i ∈ src, SrcOk i) → Inv env its st →
      materializeLoop env n false (encodeL src) st = .ok st' → LoopPost env P src its st st' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro src its st st' hsrc hinv he
  cases src with
  | nil =>
    simp only [encodeL_nil, materializeLoop] at he
    cases he
    exact ⟨its, hinv, .rfl' _ _, by simp, fun _ h => .inl h⟩
  | cons i src =>
    have hi := hsrc i (by simp)
    have hsrc' : ∀ i ∈ src, SrcOk i := fun j hj => hsrc j (by simp [hj])
    have append : ∀ (new : Item), new.Ok → (∀ pa p, new ≠ .call pa (.proof p)) → (∀ t, new ≠ .call true t) →
        ∀ (al : List ((Nat × Nat) × Bool)) (iv : EdgeCache),
        (∀ k b, al.lookup k = some b → ∃ t, key? t = some k ∧ Has (its ++ [new]) t) →
        (∀ k b, st.standalone.lookup k = some b → ∃ b, al.lookup k = some b) →
        (∀ k sigs, iv.lookup k = some sigs → ∀ t ∈ sigs, ∃ x, .sig t x ∈ its ++ [new] ∧ cacheKey env t x = k) →
        Inv env (its ++ [new]) { st with edges := st.edges ++ new.encode, standalone := al, invokes := iv } := by
      intro new hn hnp hnt al iv h1 h2 h3
      refine ⟨by simp [hinv.edges], ?_, ?_, h1, ?_, h3⟩
      · intro j hj
        rcases List.mem_append.1 hj with hj | hj
        · exact hinv.ok j hj
        · cases List.mem_singleton.1 hj; exact hn
      · intro pa p h
        rcases List.mem_append.1 h with h | h
        · exact hinv.noProof pa p h
        · exact hnp pa p (List.mem_singleton.1 h).symm
      · intro t ht
        rcases List.mem_append.1 ht with ht | ht
        · obtain ⟨hp, k, b, hk, hb⟩ := hinv.marked t ht
          obtain ⟨b', hb'⟩ := h2 k b hb
          exact ⟨hp, k, b', hk, hb'⟩
        · exact absurd (List.mem_singleton.1 ht).symm (hnt t)
    have cacheMono : ∀ new, ∀ k sigs, st.invokes.lookup k = some sigs → ∀ t ∈ sigs,
        ∃ x, .sig t x ∈ its ++ [new] ∧ cacheKey env t x = k := by
      intro new k sigs h t ht
      obtain ⟨x, hx, hk⟩ := hinv.cache k sigs h t ht
      exact ⟨x, by simp [hx], hk⟩
    have aloneMono : ∀ new k b, st.standalone.lookup k = some b → ∃ t, key? t = some k ∧ Has (its ++ [new]) t := by
      intro new k b h
      obtain ⟨t, ht, hh⟩ := hinv.alone k b h
      exact ⟨t, ht, hh.mono fun _ h => by simp [h]⟩
    cases n with
    | zero =>
      exfalso
      have : ∃ e l, encodeL (i :: src) = e :: l := by
        cases i with
        | call pa t => cases pa <;> exact ⟨_, _, rfl⟩
        | group pa => cases pa <;> exact ⟨_, _, rfl⟩
        | sig => exact ⟨_, _, rfl⟩
      obtain ⟨e, l, hel⟩ := this
      rw [hel] at he
      cases e <;> simp [materializeLoop, throw, throwThe, MonadExceptOf.throw] at he
    | succ n =>
    cases i with
    | sig t x =>
      simp only [encodeL_cons, Item.encode, List.cons_append, List.nil_append] at he
      rw [step_sig] at he
      obtain ⟨hr1, hr2⟩ := record_spec env its st.invokes t x hi.1
        (fun t x h => hinv.ok _ h) hinv.cache
      cases hr : (recordInvokeEdge env st.invokes t x).2 with
      | false =>
        obtain ⟨hc, t', ht', hm⟩ := hr1 hr
        rw [hr, hc] at he
        simp only [Bool.false_eq_true, ite_false] at he
        exact LoopPost.cons (ih n (by omega) src its _ st' hsrc' hinv he) (Ext.rfl' its st) rfl ⟨t', ht', hm⟩ nofun
      | true =>
        rw [hr] at he
        simp only [ite_true] at he
        have hinv1 := append (.sig t x) hi.1 nofun nofun st.standalone (recordInvokeEdge env st.invokes t x).1
          (aloneMono _) (fun k b h => ⟨b, h⟩) (hr2 _ (fun _ h => by simp [h]) (by simp))
        refine LoopPost.cons (ih n (by omega) src _ _ st' hsrc' hinv1 he)
          ⟨fun _ h => by simp [h], fun _ h => h, fun _ h => h⟩ rfl ?_ nofun
        exact ⟨t, by simp [invokesigEqual, hrefl], by simp⟩
    | group pa k a ts =>
      obtain ⟨hl, hts⟩ := hi.1
      cases pa with
      | false =>
        simp only [encodeL_cons, Item.encode, mark, List.cons_append, List.nil_append,
          Bool.false_eq_true, ite_false] at he
        rw [step_group _ _ _ _ _ _ _ _ hl] at he
        simp only [Bool.false_eq_true, ite_false] at he
        have hinv1 := append (.group false k a ts) hi.1 nofun nofun (markTargets st.standalone ts) st.invokes
          (by
            intro k' b hb
            rcases (mark_lookup ts st.standalone k' hts).2.2 b hb with h | ⟨t, ht, hk⟩
            · exact aloneMono _ k' b h
            · exact ⟨t, hk, .inr ⟨k, a, ts, by simp, ht⟩⟩)
          (by
            intro k' b hb
            rcases (mark_lookup ts st.standalone k' hts).1 with h | h
            · exact ⟨_, h⟩
            · exact ⟨b, h.trans hb⟩) (cacheMono _)
        refine LoopPost.cons (ih n (by omega) src _ _ st' hsrc' hinv1 he)
          ⟨fun _ h => by simp [h], fun k' h => ?_, fun _ h => h⟩ rfl ?_ nofun
        · rcases (mark_lookup ts st.standalone k' hts).1 with h1 | h1
          · exact h1
          · exact h1.trans h
        · simp [InState]
      | true =>
        simp only [encodeL_cons, Item.encode, mark, List.cons_append, List.nil_append, ite_true] at he
        cases n with
        | zero => simp [materializeLoop, throw, throwThe, MonadExceptOf.throw] at he
        | succ n =>
        rw [materializeLoop, step_group _ _ _ _ _ _ _ _ hl] at he
        simp only [ite_true] at he
        have hinv1 := append (.group true k a ts) hi.1 nofun nofun st.standalone st.invokes
          (aloneMono _) (fun k b h => ⟨b, h⟩) (cacheMono _)
        simp only [Item.encode, mark, ite_true, List.cons_append, List.nil_append] at hinv1
        simp only [List.append_assoc, List.cons_append, List.nil_append] at he
        refine LoopPost.cons (ih n (by omega) src _ _ st' hsrc' hinv1 he)
          ⟨fun _ h => by simp [h], fun _ h => h, fun _ h => h⟩ rfl ?_ nofun
        simp [InState]
    | call pa t =>
      by_cases ht : isPlain t = true
      · obtain ⟨k, hk⟩ := isPlain_key ht
        have hnp : ∀ p pa', Item.call pa t ≠ .call pa' (.proof p) := by
          rintro p pa' h; cases h; simp [isPlain] at ht
        cases pa with
        | false =>
          simp only [encodeL_cons, Item.encode, mark, List.cons_append, List.nil_append,
            Bool.false_eq_true, ite_false] at he
          rw [step_plain _ _ _ _ _ _ k ht hk] at he
          cases hs : st.standalone.lookup k with
          | some b =>
            rw [hs] at he
            simp only [Option.isSome_some, ite_true] at he
            obtain ⟨t', hk', hh⟩ := hinv.alone k b hs
            obtain rfl := key_inj hk' hk
            have hinv1 : Inv env its { st with standalone := (k, false) :: st.standalone } := by
              refine ⟨hinv.edges, hinv.ok, hinv.noProof, fun k' b' h => ?_, fun t'' h => ?_, hinv.cache⟩
              · simp only [lookup_cons] at h
                split at h
                · rename_i h1; exact ⟨t', by rw [hk, h1], hh⟩
                · exact hinv.alone k' b' h
              · obtain ⟨h1, k', b', h2, h3⟩ := hinv.marked t'' h
                refine ⟨h1, k', ?_⟩
                simp only [lookup_cons]
                split
                · exact ⟨_, h2, rfl⟩
                · exact ⟨b', h2, h3⟩
            refine LoopPost.cons (ih n (by omega) src its _ st' hsrc' hinv1 he)
              ⟨fun _ h => h, fun k' h => ?_, fun _ h => h⟩ rfl ?_ hnp
            · simp only [lookup_cons]; split
              · rfl
              · exact h
            · exact fun _ => ⟨hh, fun _ => ⟨k, hk, by simp⟩⟩
          | none =>
            rw [hs] at he
            simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at he
            have hinv1 := append (.call false t) hi.1 (fun pa p => hnp p pa) nofun ((k, false) :: st.standalone) st.invokes
              (by
                intro k' b' h
                rw [lookup_cons] at h
                split at h
                · rename_i h1; exact ⟨t, by rw [hk, h1], .inl ⟨false, by simp⟩⟩
                · exact aloneMono _ k' b' h)
              (by
                intro k' b' h
                rw [lookup_cons]
                split
                · exact ⟨_, rfl⟩
                · exact ⟨_, h⟩) (cacheMono _)
            refine LoopPost.cons (ih n (by omega) src _ _ st' hsrc' hinv1 he)
              ⟨fun _ h => by simp [h], fun k' h => ?_, fun _ h => h⟩ rfl ?_ hnp
            · simp only [lookup_cons]; split
              · rfl
              · exact h
            · exact fun _ => ⟨.inl ⟨false, by simp⟩, fun _ => ⟨k, hk, by simp⟩⟩
        | true =>
          simp only [encodeL_cons, Item.encode, mark, List.cons_append, List.nil_append, ite_true] at he
          rw [step_marked _ _ _ _ _ k ht hk] at he
          cases hs : st.standalone.lookup k with
          | some b =>
            rw [hs] at he
            simp only [Option.isSome_some, ite_true] at he
            obtain ⟨t', hk', hh⟩ := hinv.alone k b hs
            obtain rfl := key_inj hk' hk
            exact LoopPost.cons (ih n (by omega) src its _ st' hsrc' hinv he)
              (.rfl' _ _) rfl (fun _ => ⟨hh, nofun⟩) hnp
          | none =>
            rw [hs] at he
            simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at he
            have hinv1 : Inv env (its ++ [.call true t])
                { st with standalone := (k, true) :: st.standalone
                          edges := st.edges ++ [.possiblyAmbiguous, t] } := by
              refine ⟨by simp [hinv.edges, Item.encode, mark], ?_, ?_, ?_, ?_, cacheMono _⟩
              · intro j hj
                rcases List.mem_append.1 hj with hj | hj
                · exact hinv.ok j hj
                · cases List.mem_singleton.1 hj; exact hi.1
              · intro pa p h
                rcases List.mem_append.1 h with h | h
                · exact hinv.noProof pa p h
                · exact hnp p pa (List.mem_singleton.1 h).symm
              · intro k' b' h
                simp only [lookup_cons] at h
                split at h
                · rename_i h1; exact ⟨t, by rw [hk, h1], .inl ⟨true, by simp⟩⟩
                · exact aloneMono _ k' b' h
              · intro t'' h
                rcases List.mem_append.1 h with h | h
                · obtain ⟨h1, k', b', h2, h3⟩ := hinv.marked t'' h
                  refine ⟨h1, k', ?_⟩
                  simp only [lookup_cons]
                  split
                  · exact ⟨_, h2, rfl⟩
                  · exact ⟨b', h2, h3⟩
                · cases List.mem_singleton.1 h
                  exact ⟨ht, k, true, hk, by simp⟩
            refine LoopPost.cons (ih n (by omega) src _ _ st' hsrc' hinv1 he)
              ⟨fun _ h => by simp [h], fun k' h => ?_, fun _ h => h⟩ rfl ?_ hnp
            · simp only [lookup_cons]; split
              · rename_i h1; rw [h1, hs] at h; cases h
              · exact h
            · exact fun _ => ⟨.inl ⟨true, by simp⟩, nofun⟩
      · obtain ⟨p, rfl⟩ : ∃ p, t = .proof p := by
          have := hi.1
          cases t <;> simp_all [Item.Ok, isAlone, isPlain]
        cases pa with
        | true => exact absurd rfl (hi.2 p)
        | false =>
        simp only [encodeL_cons, Item.encode, mark, List.cons_append, List.nil_append,
          Bool.false_eq_true, ite_false] at he
        rw [materializeLoop] at he
        have triv : ∀ its st, InState env its st (.call false (.proof p)) := by
          intro _ _ h; simp [isPlain] at h
        split at he
        · rename_i hs
          have hs : p ∈ st.seenProofs := by simpa using hs
          obtain ⟨its', a1, a2, a3, a5⟩ := ih n (by omega) src its _ st' hsrc' hinv he
          refine ⟨its', a1, a2, ?_, a5⟩
          intro j hj
          rcases List.mem_cons.1 hj with rfl | hj
          · exact ⟨triv _ _, by rintro q pa ⟨⟩; exact a2.seen _ hs⟩
          · exact a3 j hj
        · cases h1 : materializeLoop env n false (env.proofEdges p)
              { st with seenProofs := p :: st.seenProofs } with
          | error e => rw [h1] at he; cases he
          | ok st1 =>
            rw [h1] at he
            rw [(hP p).1] at h1
            obtain ⟨its1, b1, b2, b3, b5⟩ := ih n (by omega) (P p) its _ st1 (hP p).2
              (show Inv env its { st with seenProofs := p :: st.seenProofs } from
                ⟨hinv.edges, hinv.ok, hinv.noProof, hinv.alone, hinv.marked, hinv.cache⟩) h1
            obtain ⟨its', a1, a2, a3, a5⟩ := ih n (by omega) src its1 _ st' hsrc' b1 he
            refine ⟨its', a1, (show Ext its st its1 st1 from
              ⟨b2.sub, b2.alone, fun q hq => b2.seen q (List.mem_cons_of_mem _ hq)⟩).trans a2, ?_, ?_⟩
            · intro j hj
              rcases List.mem_cons.1 hj with rfl | hj
              · exact ⟨triv _ _, by rintro q pa ⟨⟩; exact a2.seen _ (b2.seen _ List.mem_cons_self)⟩
              · exact a3 j hj
            · intro q hq
              rcases a5 q hq with hq | hq
              · rcases b5 q hq with hq | hq
                · rcases List.mem_cons.1 hq with rfl | hq
                  · exact .inr fun j hj => (b3 j hj).mono a2
                  · exact .inl hq
                · exact .inr fun j hj => (hq j hj).mono a2
              · exact .inr hq

/-! ### The clean-up loops -/

/-- The first clean-up loop on an item: the marker of a target that was also seen without one
goes away. -/
def clean (sa : List ((Nat × Nat) × Bool)) : Item → Item
  | .call true t => .call (sa.lookup ((key? t).getD (7, 0)) != some false) t
  | i => i

/-- The items the second clean-up loop removes. -/
def isIdentity (env : EdgeEnv) (sa : List ((Nat × Nat) × Bool)) : Item → Bool
  | .sig t x => match miOf env x with
    | some m => (sa.lookup ((key? x).getD (7, 0))).isSome && env.tyEgal t (env.methodSig (env.miDef m))
    | none => false
  | _ => false

theorem drop_step {sa : List ((Nat × Nat) × Bool)} {e : Edge} {rest es : List Edge}
    (h : dropMarkers sa (e :: rest) = .ok es) (he : e ≠ .possiblyAmbiguous) :
    ∃ es', dropMarkers sa rest = .ok es' ∧ es = e :: es' := by
  have : dropMarkers sa (e :: rest) = (dropMarkers sa rest >>= fun r => pure (e :: r)) := by
    cases e <;> first | exact absurd rfl he | rw [dropMarkers]
    all_goals simp
  rw [this] at h
  cases h1 : dropMarkers sa rest with
  | error => rw [h1] at h; cases h
  | ok r => rw [h1] at h; cases h; exact ⟨r, rfl, rfl⟩

theorem drop_targets (sa : List ((Nat × Nat) × Bool)) : ∀ (ts rest es : List Edge),
    (∀ t ∈ ts, isTarget t = true) → dropMarkers sa (ts ++ rest) = .ok es →
    ∃ es', dropMarkers sa rest = .ok es' ∧ es = ts ++ es'
  | [], _, es, _, h => ⟨es, h, rfl⟩
  | t :: ts, rest, es, ht, h => by
    obtain ⟨e1, h1, rfl⟩ := drop_step h
      (by have := ht t (by simp); intro e; subst e; simp [isTarget] at this)
    obtain ⟨e2, h2, rfl⟩ := drop_targets sa ts rest e1 (fun x hx => ht x (by simp [hx])) h1
    exact ⟨e2, h2, rfl⟩

theorem dropMarkers_enc (sa : List ((Nat × Nat) × Bool)) : ∀ (its : List Item) (es : List Edge),
    (∀ i ∈ its, i.Ok) → (∀ t, .call true t ∈ its → isPlain t = true) →
    dropMarkers sa (encodeL its) = .ok es → es = encodeL (its.map (clean sa))
  | [], es, _, _, h => by simp [dropMarkers, pure, Except.pure] at h; simp [h]
  | i :: its, es, hok, hm, h => by
    have hi := hok i (by simp)
    have ih := dropMarkers_enc sa its
    have ih := fun es => ih es (fun j hj => hok j (by simp [hj])) (fun t ht => hm t (by simp [ht]))
    rw [encodeL_cons] at h
    rw [List.map_cons, encodeL_cons]
    cases i with
    | sig t x =>
      simp only [Item.encode, List.cons_append, List.nil_append] at h
      obtain ⟨e1, h1, rfl⟩ := drop_step h (by simp)
      obtain ⟨e2, h2, rfl⟩ := drop_step h1 (by rintro rfl; simp [Item.Ok, isTarget] at hi)
      rw [ih _ h2]; rfl
    | group pa k a ts =>
      have key : ∀ es, dropMarkers sa (.int k :: .ty a :: (ts ++ encodeL its)) = .ok es →
          es = .int k :: .ty a :: (ts ++ encodeL (its.map (clean sa))) := by
        intro es h
        obtain ⟨e1, h1, rfl⟩ := drop_step h (by simp)
        obtain ⟨e2, h2, rfl⟩ := drop_step h1 (by simp)
        obtain ⟨e3, h3, rfl⟩ := drop_targets sa ts _ e2 hi.2 h2
        rw [ih _ h3]
      cases pa with
      | false =>
        simp only [Item.encode, mark, List.cons_append, List.nil_append, Bool.false_eq_true, ite_false] at h
        rw [key es h]; simp [clean, Item.encode, mark]
      | true =>
        simp only [Item.encode, mark, List.cons_append, List.nil_append, ite_true] at h
        rw [dropMarkers] at h
        simp only [pure_bind, Bool.false_eq_true, ite_false] at h
        cases h1 : dropMarkers sa (.int k :: .ty a :: (ts ++ encodeL its)) with
        | error => rw [h1] at h; cases h
        | ok r => rw [h1] at h; cases h; rw [key r h1]; simp [clean, Item.encode, mark]
    | call pa t =>
      have ht : t ≠ .possiblyAmbiguous := by rintro rfl; simp [Item.Ok, isAlone] at hi
      cases pa with
      | false =>
        simp only [Item.encode, mark, List.cons_append, List.nil_append, Bool.false_eq_true, ite_false] at h
        obtain ⟨e1, h1, rfl⟩ := drop_step h ht
        rw [ih _ h1]; rfl
      | true =>
        have hp := hm t (by simp)
        simp only [Item.encode, mark, List.cons_append, List.nil_append, ite_true] at h
        have h' : dropMarkers sa (.possiblyAmbiguous :: t :: encodeL its) =
            (match sa.lookup ((key? t).getD (7, 0)) with
              | some pa => pure !pa
              | none => jlThrow "KeyError" "standalone") >>= fun d =>
            dropMarkers sa (t :: encodeL its) >>= fun r =>
              pure (if d = true then r else .possiblyAmbiguous :: r) := by
          cases t <;> simp only [isPlain, Bool.false_eq_true] at hp <;> rw [dropMarkers]
          all_goals first
            | (cases sa.lookup _ <;> rfl)
            | simp
        rw [h'] at h
        cases hl : sa.lookup ((key? t).getD (7, 0)) with
        | none => rw [hl] at h; cases h
        | some b =>
          rw [hl] at h
          cases h1 : dropMarkers sa (t :: encodeL its) with
          | error => rw [h1] at h; cases h
          | ok r =>
            rw [h1] at h
            cases h
            obtain ⟨e1, h2, rfl⟩ := drop_step h1 ht
            rw [ih _ h2]
            cases b <;> simp [clean, hl, Item.encode, mark]

theorem ident_step (env : EdgeEnv) (sa : List ((Nat × Nat) × Bool)) (e : Edge) (rest : List Edge)
    (h1 : ∀ k, e ≠ .int k) (h2 : ∀ t, e ≠ .ty t) :
    dropIdentities env sa (e :: rest) = e :: dropIdentities env sa rest := by
  cases e <;> first | exact absurd rfl (h1 _) | exact absurd rfl (h2 _) | rw [dropIdentities]
  all_goals simp

theorem dropIdentities_enc (env : EdgeEnv) (sa : List ((Nat × Nat) × Bool)) : ∀ (its : List Item),
    (∀ i ∈ its, i.Ok) →
    dropIdentities env sa (encodeL its) = encodeL (its.filter fun i => !isIdentity env sa i)
  | [], _ => by simp [dropIdentities]
  | i :: its, hok => by
    have hi := hok i (by simp)
    have ih := dropIdentities_enc env sa its fun j hj => hok j (by simp [hj])
    rw [encodeL_cons]
    cases i with
    | sig t x =>
      simp only [Item.encode, List.cons_append, List.nil_append]
      rw [dropIdentities, ih, List.filter_cons]
      cases hm : miOf env x with
      | none => simp [isIdentity, hm, Item.encode]
      | some m =>
        have e : isIdentity env sa (.sig t x) = ((sa.lookup ((key? x).getD (7, 0))).isSome &&
            env.tyEgal t (env.methodSig (env.miDef m))) := by simp [isIdentity, hm]
        cases hb : ((sa.lookup ((key? x).getD (7, 0))).isSome &&
          env.tyEgal t (env.methodSig (env.miDef m)))
        · rw [e, hb]
          simp only [hb]
          simp [Item.encode]
        · rw [e, hb]
          simp only [hb]
          simp
    | group pa k a ts =>
      have ht : List.take k.natAbs (ts ++ encodeL its) = ts := by rw [← hi.1]; simp
      have hd : List.drop k.natAbs (ts ++ encodeL its) = encodeL its := by rw [← hi.1]; simp
      have key : dropIdentities env sa (.int k :: .ty a :: (ts ++ encodeL its)) =
          .int k :: .ty a :: (ts ++ encodeL (its.filter fun i => !isIdentity env sa i)) := by
        rw [dropIdentities]
        simp [ht, hd, ih]
      cases pa <;> simp only [Item.encode, mark, List.cons_append, List.nil_append,
        Bool.false_eq_true, ite_false, ite_true]
      · rw [key]; simp [isIdentity, Item.encode, mark]
      · rw [ident_step _ _ _ _ (by simp) (by simp), key]; simp [isIdentity, Item.encode, mark]
    | call pa t =>
      have h1 := isAlone_ne_int hi
      have h2 : ∀ x, t ≠ .ty x := by rintro x rfl; simp [Item.Ok, isAlone] at hi
      cases pa <;> simp only [Item.encode, mark, List.cons_append, List.nil_append,
        Bool.false_eq_true, ite_false, ite_true]
      · rw [ident_step _ _ _ _ h1 h2, ih]; simp [isIdentity, Item.encode, mark]
      · rw [ident_step _ _ _ _ (by simp) (by simp), ident_step _ _ _ _ h1 h2, ih]
        simp [isIdentity, Item.encode, mark]

/-- The items of a list, and of the proofs reached from it. `P p` are the items of the proof `p`. -/
inductive InSource (P : Nat → List Item) (its : List Item) : Item → Prop
  | here {i} : i ∈ its → InSource P its i
  | proof {p i} : InSource P its (.call false (.proof p)) → i ∈ P p → InSource P its i

/-- What the flat list keeps of an item. A dispatch edge is there, with a marker only if it had
one, or its target is in a lookup without a marker. An `invoke` or missing-method edge is there up
to an equal signature, unless it is the identity edge (`m.sig`) of a target that also has a
dispatch edge or is in such a lookup. -/
def Kept (env : EdgeEnv) (its : List Item) : Item → Prop
  | .call pa t => isPlain t = true → (∃ pa', .call pa' t ∈ its ∧ (pa' = true → pa = true)) ∨
      ∃ k a ts, .group false k a ts ∈ its ∧ t ∈ ts
  | .group pa k a ts => .group pa k a ts ∈ its
  | .sig t x => ∃ t', invokesigEqual env t' t = true ∧ (.sig t' x ∈ its ∨
      (∃ m, miOf env x = some m ∧ env.tyEgal t' (env.methodSig (env.miDef m)) = true) ∧ Has its x)

theorem materialize_kept (env : EdgeEnv) (P : Nat → List Item) (hrefl : ∀ a, env.tyEgal a a = true)
    (hP : ∀ p, env.proofEdges p = encodeL (P p) ∧ ∀ i ∈ P p, SrcOk i) (n : Nat) (its : List Item)
    (es : List Edge) (hok : ∀ i ∈ its, SrcOk i) (h : materialize env n (encodeL its) = .ok es) :
    ∃ its', es = encodeL its' ∧ (∀ i ∈ its', i.Ok) ∧ (∀ pa p, .call pa (.proof p) ∉ its') ∧
      ∀ i, InSource P its i → Kept env its' i := by
  unfold materialize at h
  split at h
  · rename_i hn
    cases h
    have hno : ∀ pa p, .call pa (.proof p) ∉ its := by
      intro pa p hm
      have : Edge.proof p ∈ encodeL its := List.mem_flatMap.2 ⟨_, hm, by simp [Item.encode]⟩
      simp only [Bool.not_eq_true', List.any_eq_false] at hn
      exact hn _ this rfl
    refine ⟨its, rfl, fun i hi => (hok i hi).1, hno, fun i hi => ?_⟩
    have : i ∈ its := by
      induction hi with
      | here h => exact h
      | proof _ _ ih => exact absurd ih (hno _ _)
    cases i with
    | call pa t => exact fun _ => .inl ⟨pa, this, id⟩
    | group => exact this
    | sig t x => exact ⟨t, by simp [invokesigEqual, hrefl], .inl this⟩
  · cases h1 : materializeLoop env n false (encodeL its) {} with
    | error => rw [h1] at h; cases h
    | ok st =>
      rw [h1] at h
      obtain ⟨its1, hinv, -, hsrc, hseen⟩ := loop_spec env P hrefl hP n its [] {} st hok
        ⟨rfl, by simp, by simp, by simp, by simp, by simp⟩ h1
      have hall : ∀ i, InSource P its i → Done env its1 st i := by
        intro i hi
        induction hi with
        | here hi => exact hsrc _ hi
        | @proof p i _ hi ih => exact (hseen p (ih.2 p false rfl)).resolve_left (by simp) i hi
      change (dropMarkers st.standalone st.edges >>= fun r =>
        pure (dropIdentities env st.standalone r)) = .ok es at h
      cases h2 : dropMarkers st.standalone st.edges with
      | error => rw [h2] at h; cases h
      | ok es2 =>
        rw [h2] at h
        cases h
        rw [hinv.edges] at h2
        have h3 := dropMarkers_enc _ its1 es2 hinv.ok (fun t ht => (hinv.marked t ht).1) h2
        have hcok : ∀ i ∈ its1.map (clean st.standalone), i.Ok := by
          intro i hi
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
          have := hinv.ok j hj
          unfold clean
          split
          · exact this
          · exact this
        have hnp : ∀ pa p, .call pa (.proof p) ∉
            (its1.map (clean st.standalone)).filter (fun i => !isIdentity env st.standalone i) := by
          intro pa p h
          obtain ⟨j, hj, h⟩ := List.mem_map.1 (List.mem_filter.1 h).1
          unfold clean at h
          split at h
          · cases h; exact hinv.noProof _ _ hj
          · rw [h] at hj; exact hinv.noProof _ _ hj
        refine ⟨(its1.map (clean st.standalone)).filter (fun i => !isIdentity env st.standalone i),
          by rw [h3]; exact dropIdentities_enc env _ _ hcok,
          fun i hi => hcok i (List.mem_filter.1 hi).1, hnp, fun i hi => ?_⟩
        have hst := (hall i hi).1
        have keepG : ∀ {pa k a ts}, .group pa k a ts ∈ its1 → Item.group pa k a ts ∈
            (its1.map (clean st.standalone)).filter (fun i => !isIdentity env st.standalone i) := by
          intro pa k a ts hm
          exact List.mem_filter.2 ⟨List.mem_map.2 ⟨_, hm, rfl⟩, rfl⟩
        have keepC : ∀ {pa t}, .call pa t ∈ its1 → ∃ pa', Item.call pa' t ∈
            (its1.map (clean st.standalone)).filter (fun i => !isIdentity env st.standalone i) ∧
            (st.standalone.lookup ((key? t).getD (7, 0)) = some false → pa' = false) := by
          intro pa t hm
          cases pa with
          | false => exact ⟨false, List.mem_filter.2 ⟨List.mem_map.2 ⟨_, hm, rfl⟩, rfl⟩, fun _ => rfl⟩
          | true =>
            exact ⟨_, List.mem_filter.2 ⟨List.mem_map.2 ⟨_, hm, rfl⟩, rfl⟩, fun h => by simp [h]⟩
        cases i with
        | group => exact keepG hst
        | call pa t =>
          intro ht
          obtain ⟨hh, hf⟩ := hst ht
          rcases hh with ⟨pa1, hm⟩ | ⟨k, a, ts, hm, htt⟩
          · obtain ⟨pa', hm', hz⟩ := keepC hm
            refine .inl ⟨pa', hm', ?_⟩
            cases pa with
            | true => exact fun _ => rfl
            | false =>
              obtain ⟨k, hk, hl⟩ := hf rfl
              rw [hz (by rw [hk]; exact hl)]; exact id
          · exact .inr ⟨k, a, ts, keepG hm, htt⟩
        | sig t x =>
          obtain ⟨t', he, hm⟩ := hst
          refine ⟨t', he, ?_⟩
          cases hid : isIdentity env st.standalone (.sig t' x) with
          | false => exact .inl (List.mem_filter.2 ⟨List.mem_map.2 ⟨_, hm, rfl⟩, by simp [hid]⟩)
          | true =>
            right
            unfold isIdentity at hid
            simp only at hid
            split at hid
            · rename_i m hmi
              rw [Bool.and_eq_true] at hid
              refine ⟨⟨m, hmi, hid.2⟩, ?_⟩
              obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hid.1
              obtain ⟨k, hk⟩ : ∃ k, key? x = some k := isPlain_key (by
                cases x <;> simp_all [miOf, isPlain])
              rw [hk] at hb
              obtain ⟨x', hk', hh⟩ := hinv.alone _ _ hb
              obtain rfl := key_inj hk' hk
              rcases hh with ⟨pa1, hm⟩ | ⟨k, a, ts, hm, htt⟩
              · obtain ⟨pa', hm', -⟩ := keepC hm
                exact .inl ⟨pa', hm'⟩
              · exact .inr ⟨k, a, ts, keepG hm, htt⟩
            · cases hid

end JuliaLean.Proofs.Compiler.src.stmtinfo
