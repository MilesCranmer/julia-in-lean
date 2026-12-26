import JuliaLean.Registry.Types
import JuliaLean.Proofs.Compiler.src.stmtinfo.Items
import JuliaLean.Proofs.Compiler.src.stmtinfo.Materialize
import JuliaLean.Proofs.Compiler.src.stmtinfo.Walk
import JuliaLean.Compiler.src.typeinfer.edges

/-!
Properties of the inference edges that `Compiler/src/stmtinfo.jl` records. An edge that gets lost
or is read back as another one means that code is not invalidated when a method it depends on
changes. `stmtinfo/Items.lean` has the items an edge list encodes.
-/

namespace JuliaLean.Proofs.Compiler.src.stmtinfo

open JuliaLean.Registry JuliaLean.Compiler.Reinfer JuliaLean.Compiler.StmtInfo

/-! ## What `add_edges!` has to record -/

/-- One request for edges: the parts of a `CallInfo` that record something. -/
inductive Leaf where
  | lookup (info : MatchInfo) (miEdge : Bool)
  | invoke (edge : Option Nat) (m : MatchR) (result : Option ResultR) (atype : Sig) (needsMi : Bool)
  | closure (edge : Option Nat) (m : MatchR) (result : Option ResultR) (needsMi : Bool)
  | code (c : Nat)
  | binding (b : Nat)

mutual
/-- The requests of a `CallInfo`. A `FinalizerInfo` has none: allocating an object with a
finalizer does not call it. -/
def leaves : CallInfo → List Leaf
  | .noCall => []
  | .methodMatch info => [.lookup info false]
  | .unionSplit split => split.map (.lookup · false)
  | .methodResultPure info => leaves info
  | .apply call arginfo => leaves call ++ leavesArgs arginfo
  | .unionSplitApply infos => leavesList infos
  | .invokeCI c => [.code c]
  | .invoke edge m result atype needsMi => [.invoke edge m result atype needsMi]
  | .opaqueClosure edge m result needsMi => [.closure edge m result needsMi]
  | .opaqueClosureCreate info => leaves info
  | .returnType info => leaves info
  | .finalizer _ => []
  | .modifyOp info => leaves info
  | .task info => leaves info
  | .virtualMatch info => [.lookup info true]
  | .virtualSplit split => split.map (.lookup · true)
  | .virtualInvoke edge m result atype _ => [.invoke edge m result atype true]
  | .globalAccess b => [.binding b]

/-- The requests of a list of infos. -/
def leavesList : List CallInfo → List Leaf
  | [] => []
  | info :: rest => leaves info ++ leavesList rest

/-- The requests of `ApplyCallInfo.arginfo`. -/
def leavesArgs : List (Option (List CallInfo)) → List Leaf
  | [] => []
  | none :: rest => leavesArgs rest
  | some each :: rest => leavesList each ++ leavesArgs rest
end

/-- The proof of a result is in the list: its code instance is a target, or the
`LocalInferenceProof` itself is there. -/
def ProofRecorded (its : List Item) (r : ResultR) : Prop :=
  ∀ p, inferenceProof r = .ok p → match p with
    | .ci c => ∃ i ∈ its, i.Lists (.ci c)
    | .local_ p => ∃ i ∈ its, i.Lists (.proof p)

/-- The same signature, up to `==`. -/
def SameSig (env : EdgeEnv) (t a : Sig) : Prop := t = a ∨ env.tyEq t a = true

/-- `edges[1]` of a lookup with one match, or its method instance. -/
def soleTarget (info : MatchInfo) (m : MatchR) : Edge :=
  match info.edges.head?.join with
  | some c => .ci c
  | none => .mi m.mi

/-- The item records the lookup with all its matches. The marker is only there if the lookup was
ambiguous. A target on its own stands for a lookup with one match that covers the signature, whose
`spec_types` are the signature of the target. -/
def LookupItem (env : EdgeEnv) (info : MatchInfo) (miEdge : Bool) : Item → Prop
  | .group pa k a ts => (pa = true → info.ambig = true) ∧ SameSig env a info.atype ∧
      k = (if info.fullmatch then (info.results.length : Int) else -info.results.length) ∧
      ts = matchEdges info miEdge
  | .call pa t => (pa = true → info.ambig = true) ∧ info.fullmatch = true ∧
      ∃ m mi, info.results = [m] ∧ miOf env (soleTarget info m) = some mi ∧
        env.tyEgal (env.miSpec mi) m.specTypes = true ∧ Stronger env t (soleTarget info m)
  | .sig .. => False

/-- The edge of an `invoke` without a code instance. -/
def invokeTarget (edge : Option Nat) (m : MatchR) (result : Option ResultR) (needsMi : Bool) : Edge :=
  match edge with
  | some c => .ci c
  | none => if needsMi || result.isSome then .mi m.mi else .method m.method

/-- The items record the request. -/
def Recorded (env : EdgeEnv) (its : List Item) : Leaf → Prop
  | .lookup info miEdge =>
    (info.fullmatch = false → ∃ t, SameSig env t info.atype ∧ .sig t .methodTable ∈ its) ∧
    (∃ i ∈ its, LookupItem env info miEdge i) ∧
    ∀ r, some r ∈ info.callResults → ProofRecorded its r
  | .invoke edge m result atype needsMi =>
    ((∃ t x, .sig t x ∈ its ∧ SameSig env t atype ∧
        Stronger env x (invokeTarget edge m result needsMi)) ∨
      -- or the list also says that no method matches the signature
      ∃ pa k a, .group pa k a [] ∈ its ∧ env.tyEq a atype = true) ∧
    ∀ r, result = some r → ProofRecorded its r
  | .closure edge m result needsMi =>
    (∀ c, edge = some c → .call false (.ci c) ∈ its) ∧
    (edge = none → (needsMi || result.isSome) = true →
      ∃ t, .call false t ∈ its ∧ Stronger env t (.mi m.mi)) ∧
    ∀ r, result = some r → ProofRecorded its r
  | .code c => ∃ i ∈ its, i.Lists (.ci c)
  | .binding b => .call false (.binding b) ∈ its

/-- What the constructor of `MethodMatchInfo` makes: one place per match. -/
def LeafOk : Leaf → Prop
  | .lookup info _ => info.edges.length = info.results.length ∧
      info.callResults.length = info.results.length
  | _ => True

/-! ## Recorded edges stay recorded -/

theorem Good.lists_ci {env A its its'} (h : Good env A its its') {c}
    (hc : ∃ i ∈ its, i.Lists (.ci c)) : ∃ i ∈ its', i.Lists (.ci c) := by
  obtain ⟨i, hi, hl⟩ := hc
  obtain ⟨i', hi', hc⟩ := h.keeps i hi
  exact ⟨i', hi', hc.lists_ci hl⟩

theorem ProofRecorded.keep {env A its its' r} (h : Good env A its its')
    (hr : ProofRecorded its r) : ProofRecorded its' r := by
  intro p hp
  have := hr p hp
  cases p with
  | ci c => exact h.lists_ci this
  | local_ p =>
    obtain ⟨i, hi, hl⟩ := this
    obtain ⟨i', hi', hc⟩ := h.keeps i hi
    exact ⟨i', hi', hc.lists_proof hl⟩

theorem Good.sig {env A its its'} (h : Good env A its its') {t x} (hx : .sig t x ∈ its) :
    ∃ x', .sig t x' ∈ its' ∧ Stronger env x' x := by
  obtain ⟨i', hi', hc⟩ := h.keeps _ hx
  cases i' <;> simp only [Covers] at hc
  obtain ⟨rfl, hc⟩ := hc
  exact ⟨_, hi', hc⟩

theorem Good.call {env A its its'} (h : Good env A its its') {pa t} (hx : .call pa t ∈ its) :
    ∃ pa' t', .call pa' t' ∈ its' ∧ (pa' = true → pa = true) ∧ Stronger env t' t := by
  obtain ⟨i', hi', hc⟩ := h.keeps _ hx
  cases i' <;> simp only [Covers] at hc
  exact ⟨_, _, hi', hc⟩

theorem Good.group {env A its its'} (h : Good env A its its') {pa k a ts}
    (hx : .group pa k a ts ∈ its) : ∃ pa', .group pa' k a ts ∈ its' ∧ (pa' = true → pa = true) := by
  obtain ⟨i', hi', hc⟩ := h.keeps _ hx
  cases i' <;> simp only [Covers] at hc
  obtain ⟨h1, rfl, rfl, rfl⟩ := hc
  exact ⟨_, hi', h1⟩

theorem Stronger.of_mt {env : EdgeEnv} {e : Edge} (h : Stronger env e .methodTable) :
    e = .methodTable := by
  rcases h with h | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
  · exact h
  · cases h
  · cases h

theorem Stronger.of_binding {env : EdgeEnv} {e : Edge} {b} (h : Stronger env e (.binding b)) :
    e = .binding b := by
  rcases h with h | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
  · exact h
  · cases h
  · cases h

theorem Good.callFalse {env A its its'} (h : Good env A its its') {t} (hx : .call false t ∈ its) :
    ∃ t', .call false t' ∈ its' ∧ Stronger env t' t := by
  obtain ⟨pa, t', hm, hp, hs⟩ := h.call hx
  cases pa with
  | false => exact ⟨t', hm, hs⟩
  | true => exact absurd (hp rfl) (by simp)

theorem Recorded.keep {env A its its'} (h : Good env A its its') {l : Leaf}
    (hr : Recorded env its l) : Recorded env its' l := by
  cases l with
  | lookup info miEdge =>
    obtain ⟨h1, ⟨i, hi, hl⟩, h3⟩ := hr
    refine ⟨fun hf => ?_, ?_, fun r hr => (h3 r hr).keep h⟩
    · obtain ⟨t, ht, hm⟩ := h1 hf
      obtain ⟨x, hx, hs⟩ := h.sig hm
      cases hs.of_mt
      exact ⟨t, ht, hx⟩
    · cases i with
      | sig => exact hl.elim
      | group pa k a ts =>
        obtain ⟨pa', hm, hp⟩ := h.group hi
        exact ⟨_, hm, fun h => hl.1 (hp h), hl.2⟩
      | call pa t =>
        obtain ⟨pa', t', hm, hp, hs⟩ := h.call hi
        obtain ⟨h1, h2, m, mi, h3, h4, h5, h6⟩ := hl
        exact ⟨_, hm, fun h => h1 (hp h), h2, m, mi, h3, h4, h5, hs.trans h6⟩
  | invoke edge m result atype needsMi =>
    obtain ⟨h1, h2⟩ := hr
    refine ⟨?_, fun r hr => (h2 r hr).keep h⟩
    rcases h1 with ⟨t, x, hm, ht, hs⟩ | ⟨pa, k, a, hm, ha⟩
    · obtain ⟨x', hx, hs'⟩ := h.sig hm
      exact .inl ⟨t, x', hx, ht, hs'.trans hs⟩
    · obtain ⟨pa', hm, _⟩ := h.group hm
      exact .inr ⟨pa', k, a, hm, ha⟩
  | closure edge m result needsMi =>
    obtain ⟨h1, h2, h3⟩ := hr
    refine ⟨fun c hc => ?_, fun he hn => ?_, fun r hr => (h3 r hr).keep h⟩
    · obtain ⟨t, hm, hs⟩ := h.callFalse (h1 c hc)
      cases hs.of_ci; exact hm
    · obtain ⟨t, hm, hs⟩ := h2 he hn
      obtain ⟨t', hm', hs'⟩ := h.callFalse hm
      exact ⟨t', hm', hs'.trans hs⟩
  | code c => exact h.lists_ci hr
  | binding b =>
    obtain ⟨t, hm, hs⟩ := h.callFalse hr
    cases hs.of_binding; exact hm

/-! ## The single steps -/

theorem oneNew_enc (e : Edge) (pa : Bool) : oneNew e pa = (Item.call pa e).encode := by
  cases pa <;> rfl

theorem addOneMI_spec (env : EdgeEnv) (A) (its : List Item) (h : ∀ i ∈ its, i.Ok) (m : Nat) (pa : Bool) :
    ∃ its', addOneEdgeMI env (encodeL its) m pa = encodeL its' ∧ Good env A its its' ∧
      ∃ pa' t, .call pa' t ∈ its' ∧ (pa' = true → pa = true) ∧ Stronger env t (.mi m) := by
  obtain ⟨hg, hn⟩ := addItem_good (A := A) (one_mi_up env m pa) (.call pa (.mi m)) its h rfl rfl
  refine ⟨_, by rw [addOneEdgeMI, oneNew_enc, addItem_enc (one_mi_ok env m pa) _ its h], hg, ?_⟩
  rcases hn with hn | ⟨i, i', p, hi, hh, -⟩
  · exact ⟨pa, _, hn, id, .rfl' _ _⟩
  · cases i with
    | group => simp [hitItem] at hh
    | sig t x => simp [hitItem, oneHitMI, prevIsType] at hh
    | call pa0 t =>
      simp only [hitItem, Option.map_eq_some_iff] at hh
      obtain ⟨⟨t', s⟩, hh, rfl⟩ := hh
      generalize (if pa0 = true then some Edge.possiblyAmbiguous else p.map .ty) = q at hh
      unfold oneHitMI at hh
      split at hh
      · rename_i hc
        cases hh
        refine ⟨_, _, hi, by simp, ?_⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        cases t <;> simp only [miOf, Option.some.injEq, reduceCtorEq, false_and] at hc
        · exact .inr (.inl ⟨_, _, rfl, rfl, hc.1⟩)
        · rw [hc.1]; exact .rfl' _ _
      · cases hh

theorem addOneCI_spec (env : EdgeEnv) (A) (its : List Item) (h : ∀ i ∈ its, i.Ok) (c : Nat) (pa : Bool) :
    ∃ its', addOneEdgeCI env (encodeL its) c pa = encodeL its' ∧ Good env A its its' ∧
      ∃ pa', .call pa' (.ci c) ∈ its' ∧ (pa' = true → pa = true) := by
  obtain ⟨hg, hn⟩ := addItem_good (A := A) (one_ci_up env c pa) (.call pa (.ci c)) its h rfl rfl
  refine ⟨_, by rw [addOneEdgeCI, oneNew_enc, addItem_enc (one_ci_ok env c pa) _ its h], hg, ?_⟩
  rcases hn with hn | ⟨i, i', p, hi, hh, -⟩
  · exact ⟨pa, hn, id⟩
  · cases i with
    | group => simp [hitItem] at hh
    | sig t x => simp [hitItem, oneHitCI, prevIsType] at hh
    | call pa0 t =>
      simp only [hitItem, Option.map_eq_some_iff] at hh
      obtain ⟨⟨t', s⟩, hh, rfl⟩ := hh
      generalize (if pa0 = true then some Edge.possiblyAmbiguous else p.map .ty) = q at hh
      unfold oneHitCI at hh
      split at hh
      · cases t <;> simp only [reduceCtorEq] at hh
        · split at hh
          · rename_i hc
            cases hh; rw [beq_iff_eq] at hc; subst hc
            exact ⟨_, hi, by simp⟩
          · cases hh
        · cases hh; exact ⟨_, hi, by simp⟩
      · cases hh

/-- The items after `add_invoke_edge!` have the target under a `==` signature, or have a lookup of
such a signature without matches. -/
def InvokeAdded (env : EdgeEnv) (its : List Item) (atype : Sig) (e : Edge) : Prop :=
  (∃ t x, .sig t x ∈ its ∧ SameSig env t atype ∧ Stronger env x e) ∨
    ∃ pa k a, .group pa k a [] ∈ its ∧ env.tyEq a atype = true

theorem addInvokeMI_spec (env : EdgeEnv) (A) (its : List Item) (h : ∀ i ∈ its, i.Ok) (a : Sig) (e : Edge)
    (he : (∃ m, e = .mi m) ∨ ∃ u, e = .method u) :
    ∃ its', addInvokeEdgeMI env (encodeL its) a e = encodeL its' ∧ Good env A its its' ∧
      InvokeAdded env its' a e := by
  have ht : isTarget e = true := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  obtain ⟨hg, hn⟩ := addItem_good (A := A) (invoke_mi_up env a e) (.sig a e) its h (.inl ht)
    (by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
  refine ⟨_, by rw [addInvokeEdgeMI, ← addItem_enc (invoke_mi_ok env a e) _ its h]; rfl, hg, ?_⟩
  have key : ∀ p x x' s, invokeHitMI env a e p x = some (x', s) →
      prevIsSig env a p = true ∧ Stronger env x' e := by
    intro p x x' s hh
    cases x <;> simp only [invokeHitMI, Bool.false_and, Bool.false_eq_true, ite_false, reduceCtorEq] at hh
    all_goals
      split at hh
      · rename_i hc
        cases hh
        rw [Bool.and_eq_true] at hc
        refine ⟨hc.2, ?_⟩
        rcases he with ⟨m, rfl⟩ | ⟨u, rfl⟩ <;> simp [sameObj, key?] at hc
        all_goals first
          | exact .inr (.inl ⟨_, _, rfl, rfl, hc.1⟩)
          | (rw [hc.1]; exact .rfl' _ _)
      · cases hh
  rcases hn with hn | ⟨i, i', p, hi, hh, hp⟩
  · exact .inl ⟨a, e, hn, .inl rfl, .rfl' _ _⟩
  · cases i with
    | group => simp [hitItem] at hh
    | sig t x =>
      simp only [hitItem, Option.map_eq_some_iff] at hh
      obtain ⟨⟨x', s⟩, hh, rfl⟩ := hh
      have := key _ _ _ _ hh
      exact .inl ⟨t, x', hi, .inr this.1, this.2⟩
    | call pa t =>
      simp only [hitItem, Option.map_eq_some_iff] at hh
      obtain ⟨⟨x', s⟩, hh, rfl⟩ := hh
      have := (key _ _ _ _ hh).1
      cases pa with
      | true => simp [prevIsSig] at this
      | false =>
        cases p with
        | none => simp [prevIsSig] at this
        | some b =>
          obtain ⟨pa, k, hm⟩ := hp b rfl
          exact .inr ⟨pa, k, b, hm, this⟩

theorem addInvokeCI_spec (env : EdgeEnv) (A) (its : List Item) (h : ∀ i ∈ its, i.Ok) (a : Sig) (c : Nat) :
    ∃ its', addInvokeEdgeCI env (encodeL its) a c = encodeL its' ∧ Good env A its its' ∧
      InvokeAdded env its' a (.ci c) ∧ ∃ i ∈ its', i.Lists (.ci c) := by
  obtain ⟨hg, hn⟩ := addItem_good (A := A) (invoke_ci_up env a c) (.sig a (.ci c)) its h (.inl rfl) rfl
  refine ⟨_, by rw [addInvokeEdgeCI, ← addItem_enc (invoke_ci_ok env a c) _ its h]; rfl, hg, ?_⟩
  have key : ∀ p x x' s, invokeHitCI env a c p x = some (x', s) →
      prevIsSig env a p = true ∧ x' = .ci c := by
    intro p x x' s hh
    unfold invokeHitCI at hh
    split at hh
    · rename_i hc
      refine ⟨hc, ?_⟩
      cases x <;> simp only [reduceCtorEq] at hh <;> split at hh <;> cases hh <;> first
        | rfl
        | (rename_i hc; rw [beq_iff_eq.1 hc])
    · cases hh
  rcases hn with hn | ⟨i, i', p, hi, hh, hp⟩
  · exact ⟨.inl ⟨a, _, hn, .inl rfl, .rfl' _ _⟩, _, hn, rfl⟩
  · cases i with
    | group => simp [hitItem] at hh
    | sig t x =>
      simp only [hitItem, Option.map_eq_some_iff] at hh
      obtain ⟨⟨x', s⟩, hh, rfl⟩ := hh
      obtain ⟨h1, rfl⟩ := key _ _ _ _ hh
      exact ⟨.inl ⟨t, _, hi, .inr h1, .rfl' _ _⟩, _, hi, rfl⟩
    | call pa t =>
      simp only [hitItem, Option.map_eq_some_iff] at hh
      obtain ⟨⟨x', s⟩, hh, rfl⟩ := hh
      obtain ⟨h1, rfl⟩ := key _ _ _ _ hh
      refine ⟨?_, _, hi, rfl⟩
      cases pa with
      | true => simp [prevIsSig] at h1
      | false =>
        cases p with
        | none => simp [prevIsSig] at h1
        | some b =>
          obtain ⟨pa, k, hm⟩ := hp b rfl
          exact .inr ⟨pa, k, b, hm, h1⟩

theorem addInlining_spec (env : EdgeEnv) (A) (its : List Item) (h : ∀ i ∈ its, i.Ok) (c : Nat) :
    ∃ its', addInliningEdgeCI env (encodeL its) c = encodeL its' ∧ Good env A its its' ∧
      ∃ i ∈ its', i.Lists (.ci c) := by
  obtain ⟨hg, hn⟩ := addItem_good (A := A) (inline_ci_up env c)
    (.sig (env.methodSig (env.miDef (env.ciMi c))) (.ci c)) its h (.inl rfl) rfl
  refine ⟨_, by rw [addInliningEdgeCI, ← addItem_enc (inline_ci_ok env c) _ its h]; rfl, hg, ?_⟩
  have key : ∀ p x x' s, inlineHitCI env c p x = some (x', s) → x' = .ci c := by
    intro p x x' s hh
    cases x <;> simp only [inlineHitCI, reduceCtorEq] at hh <;> split at hh <;> cases hh <;> first
      | rfl
      | (rename_i hc; rw [beq_iff_eq.1 hc])
  rcases hn with hn | ⟨i, i', p, hi, hh, -⟩
  · exact ⟨_, hn, rfl⟩
  · refine ⟨i', hi, ?_⟩
    cases i <;> simp only [hitItem, Option.map_eq_some_iff, reduceCtorEq] at hh
    all_goals
      obtain ⟨⟨x', s⟩, hh, rfl⟩ := hh
      exact key _ _ _ _ hh

theorem addResultProof_spec (env : EdgeEnv) (A) (its : List Item) (h : ∀ i ∈ its, i.Ok)
    (r : Option ResultR) (paired : Option Edge) (es' : List Edge)
    (hp : ∀ c, paired = some (.ci c) → ∃ i ∈ its, i.Lists (.ci c))
    (he : addResultProof env (encodeL its) r paired = .ok es') :
    ∃ its', es' = encodeL its' ∧ Good env A its its' ∧ ∀ r', r = some r' → ProofRecorded its' r' := by
  cases r with
  | none => cases he; exact ⟨its, rfl, .rfl' h, nofun⟩
  | some r =>
    simp only [addResultProof] at he
    cases hq : inferenceProof r with
    | error e => rw [hq] at he; cases he
    | ok q =>
      rw [hq] at he
      cases he
      cases q with
      | ci c =>
        simp only [addInferenceProof]
        split
        · rename_i hs
          refine ⟨its, rfl, .rfl' h, ?_⟩
          rintro _ ⟨⟩ q hq'
          rw [hq] at hq'; cases hq'
          apply hp
          cases paired with
          | none => simp at hs
          | some e => cases e <;> simp [sameObj, key?] at hs; rw [hs]
        · obtain ⟨its', h1, h2, h3⟩ := addInlining_spec env A its h c
          refine ⟨its', h1, h2, ?_⟩
          rintro _ ⟨⟩ q hq'
          rw [hq] at hq'; cases hq'
          exact h3
      | local_ p =>
        simp only [addInferenceProof]
        split
        · rename_i hs
          refine ⟨its, rfl, .rfl' h, ?_⟩
          rintro _ ⟨⟩ q hq'
          rw [hq] at hq'; cases hq'
          obtain ⟨e, he, hs⟩ := List.any_eq_true.1 hs
          obtain rfl : e = .proof p := by cases e <;> simp [sameObj, key?] at hs; rw [hs]
          obtain ⟨i, hi, hm⟩ := List.mem_flatMap.1 he
          refine ⟨i, hi, ?_⟩
          cases i with
          | call pa t => cases pa <;> simp [Item.encode, mark] at hm <;> exact hm.symm
          | group pa k a ts => cases pa <;> simp [Item.encode, mark] at hm <;> exact hm
          | sig t x => simp [Item.encode] at hm; exact hm.symm
        · have hg := Good.append (env := env) (A := A) h (.call false (.proof p)) rfl (by simp [Item.lookTy])
          refine ⟨_, by simp [Item.encode, mark], hg, ?_⟩
          rintro _ ⟨⟩ q hq'
          rw [hq] at hq'; cases hq'
          exact ⟨.call false (.proof p), by simp, rfl⟩

/-! ## The lookup of a call -/

theorem missing_step (env : EdgeEnv) (its : List Item) (h : ∀ i ∈ its, i.Ok) (info : MatchInfo)
    (nl : Bool) :
    ∃ its', (if (!info.fullmatch && (nl || !hasMissingEdge env info.atype (encodeL its))) = true then
        encodeL its ++ [.ty info.atype, .methodTable] else encodeL its) = encodeL its' ∧
      Good env (· = info.atype) its its' ∧
      (info.fullmatch = false → ∃ t, SameSig env t info.atype ∧ .sig t .methodTable ∈ its') := by
  split
  · refine ⟨its ++ [.sig info.atype .methodTable], by simp [Item.encode],
      Good.append h (.sig info.atype .methodTable) (Or.inr rfl) (by simp [Item.lookTy]), fun _ => ⟨_, .inl rfl, by simp⟩⟩
  · rename_i hc
    refine ⟨its, rfl, .rfl' h, fun hf => ?_⟩
    simp only [hf, missing_enc env _ its h, Bool.not_false, Bool.true_and, Bool.or_eq_true, not_or,
      Bool.not_eq_true, Bool.not_eq_false'] at hc
    obtain ⟨i, hi, hm⟩ := List.any_eq_true.1 hc.2
    unfold isMissing at hm
    split at hm
    · exact ⟨_, .inr hm, hi⟩
    · cases hm

theorem isTarget_matchEdge (info : MatchInfo) (i : Nat) (b : Bool) :
    isTarget (methodMatchEdge info i b) = true := by
  unfold methodMatchEdge
  split
  · rfl
  · simp only; split <;> rfl

theorem sameObj_eq {a b : Edge} (h : sameObj a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [sameObj, key?]

theorem zip_same : ∀ {a b : List Edge}, a.length = b.length →
    ((a.zip b).all fun p => sameObj p.1 p.2) = true → a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    rw [sameObj_eq h.1, zip_same (by simpa using hl) h.2]

theorem matchEdges_length (info : MatchInfo) (b : Bool) :
    (matchEdges info b).length = info.results.length := by simp [matchEdges]

/-- The group part of `_add_edges_impl`: `found` is where the group is, if the list has it. -/
def groupStep (env : EdgeEnv) (edges : List Edge) (info : MatchInfo) (encoded : Int)
    (targets : List Edge) (found : Option (List Edge × List Edge)) : Except String (List Edge) :=
  match found with
  | none =>
    if (targets.zip info.results).all fun (e, m) => match e with
        | .ci c => env.miDef (env.ciMi c) == m.method
        | _ => true then
      pure (edges ++ (if info.ambig then [.possiblyAmbiguous] else []) ++
        .int encoded :: .ty info.atype :: targets)
    else jlThrow "AssertionError" "edge.def.def === info.results[i].method"
  | some (pre, rest) =>
    pure ((if info.ambig then pre else removePossiblyAmbiguous pre).reverse ++ rest)

theorem group_step (env : EdgeEnv) (its : List Item) (h : ∀ i ∈ its, i.Ok) (info : MatchInfo)
    (miEdge nl : Bool) (es' : List Edge) (k : Int)
    (hk : k = if info.fullmatch then (info.results.length : Int) else -info.results.length)
    (he : groupStep env (encodeL its) info k (matchEdges info miEdge)
      (if nl then none else findEncodedLookup env info.atype k (matchEdges info miEdge) []
        (encodeL its)) = .ok es') :
    ∃ its', es' = encodeL its' ∧ Good env (fun a => a = info.atype ∧ k ≤ 0) its its' ∧
      ∃ i ∈ its', LookupItem env info miEdge i ∧ ∃ pa a, i = .group pa k a (matchEdges info miEdge) := by
  have hnat : k.natAbs = info.results.length := by
    rw [hk]; split <;> simp
  have new : groupStep env (encodeL its) info k (matchEdges info miEdge) none = .ok es' →
      ∃ its', es' = encodeL its' ∧ Good env (fun a => a = info.atype ∧ k ≤ 0) its its' ∧
        ∃ i ∈ its', LookupItem env info miEdge i ∧ ∃ pa a, i = .group pa k a (matchEdges info miEdge) := by
    intro he
    simp only [groupStep] at he
    split at he
    · cases he
      refine ⟨its ++ [.group info.ambig k info.atype (matchEdges info miEdge)], ?_,
        Good.append h (.group info.ambig k info.atype (matchEdges info miEdge)) ?_ ?_,
        .group info.ambig k info.atype (matchEdges info miEdge), by simp, ?_, _, _, rfl⟩
      · simp [Item.encode, mark]
      · refine ⟨by rw [matchEdges_length, hnat], ?_⟩
        intro t ht
        simp only [matchEdges, List.mem_map] at ht
        obtain ⟨i, -, rfl⟩ := ht
        exact isTarget_matchEdge _ _ _
      · intro a ha
        simp only [Item.lookTy] at ha
        split at ha
        · rename_i hk; cases ha; exact ⟨rfl, hk⟩
        · cases ha
      · exact ⟨id, .inl rfl, hk, rfl⟩
    · cases he
  cases nl with
  | true => exact new he
  | false =>
    simp only [Bool.false_eq_true, ite_false] at he
    rcases find_enc env info.atype k (matchEdges info miEdge) its [] h with ⟨-, hf⟩ | ⟨x, pa, a, ts, y, rfl, hg, hf⟩
    · rw [hf] at he; exact new he
    · rw [hf] at he
      simp only [groupStep] at he
      cases he
      simp only [isGroup, BEq.rfl, Bool.true_and, Bool.and_eq_true, beq_iff_eq] at hg
      obtain rfl := zip_same hg.1.2 hg.2
      have hok := h (.group pa k a (matchEdges info miEdge)) (by simp)
      have hx : ∀ i ∈ x, i.Ok := fun i hi => h i (by simp [hi])
      refine ⟨x ++ .group (pa && info.ambig) k a (matchEdges info miEdge) :: y, ?_,
        Good.replace x y _ _ h hok ⟨by simp only [Bool.and_eq_true]; exact fun h => h.1, rfl, rfl, rfl⟩
          (fun _ h => h),
        .group (pa && info.ambig) k a (matchEdges info miEdge), by simp,
        ⟨by simp only [Bool.and_eq_true]; exact fun h => h.2, .inr hg.1.1, hk, rfl⟩, _, _, rfl⟩
      have hs : removePossiblyAmbiguous (encodeL x).reverse = (encodeL x).reverse := by
        rcases List.eq_nil_or_concat x with rfl | ⟨x, i, rfl⟩
        · rfl
        · have := PreOk.next (pre := (encodeL x).reverse) i (hx i (by simp))
          simpa using this.strip
      have hc : ∀ l, removePossiblyAmbiguous (.possiblyAmbiguous :: l) = l := fun _ => rfl
      cases pa <;> cases info.ambig <;> simp [mark, Item.encode, hc, hs]

theorem proofs_spec (env : EdgeEnv) (A) (info : MatchInfo) (miEdge : Bool) :
    ∀ (rs : List (Option ResultR)) (i : Nat) (its : List Item) (es' : List Edge),
    (∀ i ∈ its, i.Ok) →
    (∀ j c, i ≤ j → j < i + rs.length → methodMatchEdge info j miEdge = .ci c → ∃ i ∈ its, i.Lists (.ci c)) →
    addMethodMatchProofs.go env info miEdge (encodeL its) rs i = .ok es' →
    ∃ its', es' = encodeL its' ∧ Good env A its its' ∧ ∀ r, some r ∈ rs → ProofRecorded its' r
  | [], i, its, es', h, _, he => by cases he; exact ⟨its, rfl, .rfl' h, by simp⟩
  | r :: rs, i, its, es', h, hp, he => by
    rw [addMethodMatchProofs.go] at he
    cases h1 : addResultProof env (encodeL its) r (some (methodMatchEdge info i miEdge)) with
    | error e => rw [h1] at he; cases he
    | ok es1 =>
      rw [h1] at he
      obtain ⟨its1, rfl, hg1, hr1⟩ := addResultProof_spec env A its h r _ es1
        (fun c hc => hp i c (Nat.le_refl _) (by simp) (Option.some.inj hc)) h1
      obtain ⟨its2, rfl, hg2, hr2⟩ := proofs_spec env A info miEdge rs (i + 1) its1 es' hg1.ok
        (fun j c hj hj' hc => hg1.lists_ci (hp j c (by omega) (by simp only [List.length_cons]; omega) hc)) he
      refine ⟨its2, rfl, hg1.trans hg2, fun r' hr' => ?_⟩
      simp only [List.mem_cons] at hr'
      rcases hr' with rfl | hr'
      · exact (hr1 r' rfl).keep hg2
      · exact hr2 r' hr'

theorem Good.weaken {env : EdgeEnv} {A B : Sig → Prop} {its its'} (h : Good env A its its')
    (hab : ∀ a, A a → B a) : Good env B its its' :=
  ⟨h.ok, h.keeps, fun i hi a ha => (h.look i hi a ha).imp id (hab a)⟩

/-- `n`, the count that encodes a lookup. -/
def encodedCount (info : MatchInfo) : Int :=
  if info.fullmatch then (info.results.length : Int) else -info.results.length

/-- `_add_edges_impl` from the count of the matches on. -/
def matchBody (env : EdgeEnv) (edges : List Edge) (info : MatchInfo) (miEdge : Bool)
    (found : Option (List Edge × List Edge)) : Except String (List Edge) :=
  let rest := do
    addMethodMatchProofs env (← groupStep env edges info (encodedCount info)
      (matchEdges info miEdge) found) info miEdge
  if h : info.results.length = 1 ∧ info.edges.length = 1 ∧ info.fullmatch = true then
    let m := info.results[0]'(by omega)
    match info.edges[0]'(by omega) with
    | some c => if env.tyEgal (env.miSpec (env.ciMi c)) m.specTypes then
        addResultProof env (addOneEdgeCI env edges c info.ambig) (info.callResults[0]?).join
          (some (.ci c)) else rest
    | none => if env.tyEgal (env.miSpec m.mi) m.specTypes then
        addResultProof env (addOneEdgeMI env edges m.mi info.ambig) (info.callResults[0]?).join
          (some (.mi m.mi)) else rest
  else rest

/-- Is the lookup new by its hash? -/
def isNewLookup (env : EdgeEnv) (info : MatchInfo) (seen : Option (List Nat)) : Bool :=
  !info.fullmatch && (match seen with | some s => !s.contains (env.sigHash info.atype) | none => false)

/-- The edges after the missing-method part. -/
def withMissing (env : EdgeEnv) (edges : List Edge) (info : MatchInfo) (nl : Bool) : List Edge :=
  if !info.fullmatch && (nl || !hasMissingEdge env info.atype edges) then
    edges ++ [.ty info.atype, .methodTable] else edges

/-- `seen` after `_add_edges_impl`. -/
def newSeen (env : EdgeEnv) (info : MatchInfo) (seen : Option (List Nat)) : Option (List Nat) :=
  if isNewLookup env info seen then seen.map (env.sigHash info.atype :: ·) else seen

theorem addMethodMatch_eq (env : EdgeEnv) (edges : List Edge) (info : MatchInfo) (miEdge : Bool)
    (seen : Option (List Nat)) :
    addMethodMatch env edges info miEdge seen =
      (matchBody env (withMissing env edges info (isNewLookup env info seen)) info miEdge
        (if isNewLookup env info seen then none else
          findEncodedLookup env info.atype (encodedCount info) (matchEdges info miEdge) []
            (withMissing env edges info (isNewLookup env info seen)))).map (·, newSeen env info seen) := by
  have hrest : ∀ (es : List Edge) (found) (sn : Option (List Nat)),
      (do
        let e ← groupStep env es info (encodedCount info) (matchEdges info miEdge) found
        let e ← addMethodMatchProofs env e info miEdge
        pure (e, sn)) = Except.map (·, sn) (do
          let e ← groupStep env es info (encodedCount info) (matchEdges info miEdge) found
          addMethodMatchProofs env e info miEdge) := by
    intro es found sn
    cases groupStep env es info (encodedCount info) (matchEdges info miEdge) found with
    | error => rfl
    | ok e => cases h : addMethodMatchProofs env e info miEdge <;> simp [h, bind, Except.bind, Except.map, pure, Except.pure]
  unfold addMethodMatch matchBody
  extract_lets k nl seen1 edges1 nm encoded targets found jp1 jp2 rest
  have hnl : nl = isNewLookup env info seen := rfl
  have he1 : edges1 = withMissing env edges info (isNewLookup env info seen) := rfl
  have hjp : jp2 () = Except.map (·, newSeen env info seen) rest := by
    show _ = Except.map (·, seen1) (do
          let e ← groupStep env edges1 info (encodedCount info) (matchEdges info miEdge) found
          addMethodMatchProofs env e info miEdge)
    rw [← hrest]
    show (match found with | none => _ | some (pre, rest) => _) = _
    cases found with
    | none =>
      simp only [groupStep]
      split
      · rename_i hc
        exact (congrArg (fun z : Except String (List Edge) => z >>= jp1) (ite_eq_left hc)).symm
      · rename_i hc
        exact (congrArg (fun z : Except String (List Edge) => z >>= jp1) (ite_eq_right hc)).symm
    | some p => rfl
  split
  · split
    · rename_i c hc
      simp only [hc]
      split
      · cases h : addResultProof env (addOneEdgeCI env edges1 c info.ambig) (info.callResults[0]?).join (some (.ci c)) <;>
          (rw [← he1, h]; rfl)
      · exact hjp
    · rename_i hc
      simp only [hc]
      split
      · cases h : addResultProof env (addOneEdgeMI env edges1 _ info.ambig) (info.callResults[0]?).join (some (.mi _)) <;>
          (rw [← he1, h]; rfl)
      · exact hjp
  · exact hjp

theorem addMethodMatch_spec (env : EdgeEnv) (its : List Item) (h : ∀ i ∈ its, i.Ok) (info : MatchInfo)
    (miEdge : Bool) (seen seen' : Option (List Nat)) (es' : List Edge) (hi : LeafOk (.lookup info miEdge))
    (he : addMethodMatch env (encodeL its) info miEdge seen = .ok (es', seen')) :
    seen' = newSeen env info seen ∧ ∃ its', es' = encodeL its' ∧
      Good env (fun a => a = info.atype ∧ (info.fullmatch = false ∨ info.results = [])) its its' ∧
      Recorded env its' (.lookup info miEdge) := by
  rw [addMethodMatch_eq] at he
  generalize hnl : isNewLookup env info seen = nl at he
  have hnf : nl = true → info.fullmatch = false := by
    rintro rfl
    simp only [isNewLookup, Bool.and_eq_true, Bool.not_eq_true'] at hnl
    exact hnl.1
  obtain ⟨its1, h1, hg1, hm1⟩ := missing_step env its h info nl
  rw [show withMissing env (encodeL its) info nl = encodeL its1 from h1] at he
  generalize hf : (if nl = true then none else _ : Option (List Edge × List Edge)) = found at he
  cases hb : matchBody env (encodeL its1) info miEdge found with
  | error e => rw [hb] at he; cases he
  | ok es =>
    rw [hb] at he
    cases he
    refine ⟨rfl, ?_⟩
    have hg1' : Good env (fun a => a = info.atype ∧ (info.fullmatch = false ∨ info.results = [])) its its1 := by
      cases hfm : info.fullmatch with
      | false => exact hg1.weaken fun a ha => ⟨ha, .inl rfl⟩
      | true =>
        have : its1 = its := by
          have h2 := h1
          simp only [hfm, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false] at h2
          have := congrArg decode h2
          rw [decode_encode _ h, decode_encode _ hg1.ok] at this
          exact (Option.some.inj this).symm
        rw [this]; exact .rfl' h
    suffices hs : ∃ its', es' = encodeL its' ∧
        Good env (fun a => a = info.atype ∧ (info.fullmatch = false ∨ info.results = [])) its1 its' ∧
        (∃ i ∈ its', LookupItem env info miEdge i) ∧
        ∀ r, some r ∈ info.callResults → ProofRecorded its' r by
      obtain ⟨its', h1, h2, h3, h4⟩ := hs
      refine ⟨its', h1, hg1'.trans h2, fun hfm => ?_, h3, h4⟩
      obtain ⟨t, ht, hm⟩ := hm1 hfm
      obtain ⟨x, hx, hs⟩ := h2.sig hm
      cases hs.of_mt
      exact ⟨t, ht, hx⟩
    have rest : (do
          addMethodMatchProofs env (← groupStep env (encodeL its1) info (encodedCount info)
            (matchEdges info miEdge) found) info miEdge) = .ok es' →
        ∃ its', es' = encodeL its' ∧
        Good env (fun a => a = info.atype ∧ (info.fullmatch = false ∨ info.results = [])) its1 its' ∧
        (∃ i ∈ its', LookupItem env info miEdge i) ∧
        ∀ r, some r ∈ info.callResults → ProofRecorded its' r := by
      intro hr
      cases hgs : groupStep env (encodeL its1) info (encodedCount info) (matchEdges info miEdge) found with
      | error e => rw [hgs] at hr; cases hr
      | ok es2 =>
        rw [hgs] at hr
        rw [← hf] at hgs
        obtain ⟨its2, rfl, hg2, i, hi2, hl, pa, a, rfl⟩ :=
          group_step env its1 hg1.ok info miEdge nl es2 (encodedCount info) rfl hgs
        obtain ⟨its3, rfl, hg3, hr3⟩ := proofs_spec env
          (fun a => a = info.atype ∧ (info.fullmatch = false ∨ info.results = []))
          info miEdge info.callResults 0 its2 es' hg2.ok (by
            intro j c _ hj hc
            refine ⟨_, hi2, ?_⟩
            show _ ∈ matchEdges info miEdge
            rw [← hc, matchEdges, List.mem_map]
            exact ⟨j, by simpa [hi.2] using hj, rfl⟩) hr
        refine ⟨its3, rfl, (hg2.weaken fun a ha => ⟨ha.1, ?_⟩).trans hg3, ?_, hr3⟩
        · obtain ⟨pa', hm, hp⟩ := hg3.group hi2
          exact ⟨_, hm, fun h => hl.1 (hp h), hl.2⟩
        · cases hfm : info.fullmatch with
          | false => exact .inl rfl
          | true =>
            right
            have := ha.2
            simp only [encodedCount, hfm, ite_true] at this
            exact List.length_eq_zero_iff.1 (by omega)
    unfold matchBody at hb
    extract_lets rest' at hb
    split at hb
    · rename_i hc
      extract_lets m at hb
      have hsole : info.results = [m] := by
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hc.1
        simp only [m, hx, List.getElem_cons_zero]
      obtain ⟨e0, he0⟩ := List.length_eq_one_iff.1 hc.2.1
      have hcr : ∀ r, some r ∈ info.callResults → (info.callResults[0]?).join = some r := by
        intro r hr
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 (hi.2.trans hc.1)
        rw [hx] at hr ⊢
        simp only [List.mem_singleton] at hr
        simp [← hr]
      simp only [he0, List.getElem_cons_zero] at hb
      cases e0 with
      | some c =>
        have hst : soleTarget info m = .ci c := by simp [soleTarget, he0]
        simp only at hb
        split at hb
        · rename_i hegal
          obtain ⟨its2, h2, hg2, pa', hm2, hp2⟩ := addOneCI_spec env
            (fun a => a = info.atype ∧ (info.fullmatch = false ∨ info.results = [])) its1 hg1.ok c info.ambig
          rw [h2] at hb
          obtain ⟨its3, rfl, hg3, hr3⟩ := addResultProof_spec env _ its2 hg2.ok _ _ es'
            (by rintro c' ⟨⟩; exact ⟨_, hm2, rfl⟩) hb
          refine ⟨its3, rfl, hg2.trans hg3, ?_, fun r hr => hr3 r (hcr r hr)⟩
          obtain ⟨pa3, t3, hm3, hp3, hs3⟩ := hg3.call hm2
          exact ⟨_, hm3, fun h => hp2 (hp3 h), hc.2.2, m, env.ciMi c, hsole, by rw [hst]; rfl, hegal, hst ▸ hs3⟩
        · exact rest hb
      | none =>
        have hst : soleTarget info m = .mi m.mi := by simp [soleTarget, he0]
        simp only at hb
        split at hb
        · rename_i hegal
          obtain ⟨its2, h2, hg2, pa', t, hm2, hp2, hs2⟩ := addOneMI_spec env
            (fun a => a = info.atype ∧ (info.fullmatch = false ∨ info.results = [])) its1 hg1.ok m.mi info.ambig
          rw [h2] at hb
          obtain ⟨its3, rfl, hg3, hr3⟩ := addResultProof_spec env _ its2 hg2.ok _ _ es'
            (by rintro c' ⟨⟩) hb
          refine ⟨its3, rfl, hg2.trans hg3, ?_, fun r hr => hr3 r (hcr r hr)⟩
          obtain ⟨pa3, t3, hm3, hp3, hs3⟩ := hg3.call hm2
          exact ⟨_, hm3, fun h => hp2 (hp3 h), hc.2.2, m, m.mi, hsole, by rw [hst]; rfl, hegal,
            hst ▸ hs3.trans hs2⟩
        · exact rest hb
    · exact rest hb

/-! ## Every `CallInfo` -/

/-- The signatures that `ls` may add as lookups which do not cover them. -/
def LookOf (ls : List Leaf) (a : Sig) : Prop :=
  ∃ info miEdge, .lookup info miEdge ∈ ls ∧ a = info.atype ∧ (info.fullmatch = false ∨ info.results = [])

/-- `es'` encodes items that keep the ones of `its` and record the requests `ls`. -/
def Adds (env : EdgeEnv) (its : List Item) (es' : List Edge) (ls : List Leaf) : Prop :=
  ∃ its', es' = encodeL its' ∧ Good env (LookOf ls) its its' ∧ ∀ l ∈ ls, Recorded env its' l

theorem Adds.nil {env its} (h : ∀ i ∈ its, i.Ok) : Adds env its (encodeL its) [] :=
  ⟨its, rfl, .rfl' h, by simp⟩

theorem Adds.seq {env its es1 es2 l1 l2} (h1 : Adds env its es1 l1)
    (h2 : ∀ its1, (∀ i ∈ its1, i.Ok) → es1 = encodeL its1 → Adds env its1 es2 l2) :
    Adds env its es2 (l1 ++ l2) := by
  obtain ⟨its1, rfl, hg1, hr1⟩ := h1
  obtain ⟨its2, rfl, hg2, hr2⟩ := h2 its1 hg1.ok rfl
  refine ⟨its2, rfl, (hg1.weaken ?_).trans (hg2.weaken ?_), fun l hl => ?_⟩
  · rintro a ⟨i, m, hm, h⟩; exact ⟨i, m, by simp [hm], h⟩
  · rintro a ⟨i, m, hm, h⟩; exact ⟨i, m, by simp [hm], h⟩
  · rcases List.mem_append.1 hl with hl | hl
    · exact (hr1 l hl).keep hg2
    · exact hr2 l hl

theorem lookup_adds {env its info miEdge seen seen' es'} (h : ∀ i ∈ its, i.Ok)
    (hi : LeafOk (.lookup info miEdge))
    (he : addMethodMatch env (encodeL its) info miEdge seen = .ok (es', seen')) :
    Adds env its es' [.lookup info miEdge] := by
  obtain ⟨-, its', rfl, hg, hr⟩ := addMethodMatch_spec env its h info miEdge seen seen' es' hi he
  exact ⟨its', rfl, hg.weaken fun a ha => ⟨info, miEdge, by simp, ha⟩, by simpa using hr⟩

theorem invoke_adds {env its edge m result atype needsMi miEdge es'} (h : ∀ i ∈ its, i.Ok)
    (he : addInvoke env (encodeL its) edge m result atype needsMi miEdge = .ok es') :
    Adds env its es' [.invoke edge m result atype (miEdge || needsMi)] := by
  cases edge with
  | some c =>
    obtain ⟨its1, h1, hg1, ha, hl⟩ := addInvokeCI_spec env (LookOf []) its h atype c
    simp only [addInvoke, h1] at he
    obtain ⟨its2, rfl, hg2, hr2⟩ := addResultProof_spec env (LookOf []) its1 hg1.ok _ _ es'
      (by rintro c' ⟨⟩; exact hl) he
    refine ⟨its2, rfl, (hg1.trans hg2).weaken (by rintro a ⟨_, _, h, _⟩; simp at h), ?_⟩
    simp only [List.mem_singleton, forall_eq]
    have : Recorded env its1 (.invoke (some c) m none atype (miEdge || needsMi)) := ⟨ha, nofun⟩
    exact ⟨(this.keep hg2).1, hr2⟩
  | none =>
    simp only [addInvoke] at he
    have hm : (if (miEdge || needsMi || result.isSome) = true then Edge.mi m.mi else .method m.method) =
        invokeTarget none m result (miEdge || needsMi) := rfl
    rw [hm] at he
    obtain ⟨its1, h1, hg1, ha⟩ := addInvokeMI_spec env (LookOf []) its h atype
      (invokeTarget none m result (miEdge || needsMi)) (by
        rw [← hm]; split
        · exact .inl ⟨_, rfl⟩
        · exact .inr ⟨_, rfl⟩)
    rw [h1] at he
    obtain ⟨its2, rfl, hg2, hr2⟩ := addResultProof_spec env (LookOf []) its1 hg1.ok _ _ es'
      (by intro c hc; rw [← hm] at hc; split at hc <;> cases hc) he
    refine ⟨its2, rfl, (hg1.trans hg2).weaken (by rintro a ⟨_, _, h, _⟩; simp at h), ?_⟩
    simp only [List.mem_singleton, forall_eq]
    refine ⟨?_, hr2⟩
    rcases ha with ⟨t, x, hx, ht, hs⟩ | ⟨pa, k, a, hx, ht⟩
    · obtain ⟨x', hx', hs'⟩ := hg2.sig hx
      exact .inl ⟨t, x', hx', ht, hs'.trans hs⟩
    · obtain ⟨pa', hx', _⟩ := hg2.group hx
      exact .inr ⟨pa', k, a, hx', ht⟩

theorem closure_adds {env its edge m result needsMi es'} (h : ∀ i ∈ its, i.Ok)
    (he : addOpaqueClosure env (encodeL its) edge m result needsMi = .ok es') :
    Adds env its es' [.closure edge m result needsMi] := by
  have wk : ∀ a, LookOf [] a → LookOf [.closure edge m result needsMi] a := by
    rintro a ⟨_, _, h, _⟩; simp at h
  cases edge with
  | some c =>
    obtain ⟨its1, h1, hg1, pa, hl, hp⟩ := addOneCI_spec env (LookOf []) its h c false
    simp only [addOpaqueClosure, h1] at he
    obtain ⟨its2, rfl, hg2, hr2⟩ := addResultProof_spec env (LookOf []) its1 hg1.ok _ _ es'
      (by rintro c' ⟨⟩; exact ⟨_, hl, rfl⟩) he
    refine ⟨its2, rfl, (hg1.trans hg2).weaken wk, ?_⟩
    simp only [List.mem_singleton, forall_eq]
    refine ⟨?_, nofun, hr2⟩
    rintro c' ⟨⟩
    obtain rfl : pa = false := by cases pa <;> simp_all
    obtain ⟨t, hm, hs⟩ := hg2.callFalse hl
    cases hs.of_ci; exact hm
  | none =>
    simp only [addOpaqueClosure] at he
    split at he
    · obtain ⟨its1, h1, hg1, pa, t, hl, hp, hs⟩ := addOneMI_spec env (LookOf []) its h m.mi false
      rw [h1] at he
      obtain ⟨its2, rfl, hg2, hr2⟩ := addResultProof_spec env (LookOf []) its1 hg1.ok _ _ es'
        (by intro c' hc; cases hc) he
      refine ⟨its2, rfl, (hg1.trans hg2).weaken wk, ?_⟩
      simp only [List.mem_singleton, forall_eq]
      refine ⟨nofun, fun _ _ => ?_, hr2⟩
      obtain rfl : pa = false := by cases pa <;> simp_all
      obtain ⟨t', hm, hs'⟩ := hg2.callFalse hl
      exact ⟨t', hm, hs'.trans hs⟩
    · rename_i hn
      obtain ⟨its2, rfl, hg2, hr2⟩ := addResultProof_spec env (LookOf []) its h _ _ es'
        (by intro c hc; cases hc) he
      refine ⟨its2, rfl, hg2.weaken wk, ?_⟩
      simp only [List.mem_singleton, forall_eq]
      exact ⟨nofun, fun _ h => absurd h hn, hr2⟩

theorem unionSplit_adds {env miEdge} : ∀ {split its es'}, (∀ i ∈ its, i.Ok) →
    (∀ l ∈ split.map (Leaf.lookup · miEdge), LeafOk l) →
    addUnionSplit env miEdge (encodeL its) split = .ok es' →
    Adds env its es' (split.map (Leaf.lookup · miEdge))
  | [], its, es', h, _, he => by cases he; exact .nil h
  | info :: split, its, es', h, hl, he => by
    rw [addUnionSplit] at he
    cases h1 : addMethodMatch env (encodeL its) info miEdge none with
    | error e => rw [h1] at he; cases he
    | ok r =>
      obtain ⟨es1, s1⟩ := r
      rw [h1] at he
      refine (lookup_adds h (hl _ (by simp)) h1).seq (l2 := split.map (Leaf.lookup · miEdge)) ?_
      rintro its1 hok rfl
      exact unionSplit_adds hok (fun l hm => hl l (by simp only [List.map_cons, List.mem_cons]; exact .inr hm)) he

mutual
theorem addEdges_adds {env} : ∀ (info : CallInfo) {its es'}, (∀ i ∈ its, i.Ok) →
    (∀ l ∈ leaves info, LeafOk l) → addEdges env (encodeL its) info = .ok es' →
    Adds env its es' (leaves info)
  | .noCall, its, es', h, _, he => by rw [addEdges] at he; cases he; exact .nil h
  | .methodMatch info, its, es', h, hl, he => by
    rw [addEdges] at he
    cases h1 : addMethodMatch env (encodeL its) info false none with
    | error e => rw [h1] at he; cases he
    | ok r => rw [h1] at he; cases he; exact lookup_adds h (hl _ (by simp [leaves])) h1
  | .unionSplit split, its, es', h, hl, he => by
    rw [addEdges] at he; exact unionSplit_adds h hl he
  | .methodResultPure info, its, es', h, hl, he => by
    rw [addEdges] at he; exact addEdges_adds info h hl he
  | .apply call arginfo, its, es', h, hl, he => by
    rw [addEdges] at he
    simp only [leaves, List.mem_append] at hl
    cases h1 : addEdges env (encodeL its) call with
    | error e => rw [h1] at he; cases he
    | ok es1 =>
      rw [h1] at he
      refine (addEdges_adds call h (fun l hm => hl l (.inl hm)) h1).seq ?_
      rintro its1 hok rfl
      exact addEdgesArgs_adds arginfo hok (fun l hm => hl l (.inr hm)) he
  | .unionSplitApply infos, its, es', h, hl, he => by
    rw [addEdges] at he; exact addEdgesList_adds infos h hl he
  | .invokeCI c, its, es', h, _, he => by
    rw [addEdges] at he; cases he
    obtain ⟨its', h1, hg, hr⟩ := addInlining_spec env (LookOf (leaves (.invokeCI c))) its h c
    exact ⟨its', h1, hg, by simpa [leaves, Recorded] using hr⟩
  | .invoke edge m result atype needsMi, its, es', h, _, he => by
    rw [addEdges] at he
    simpa [leaves] using invoke_adds h he
  | .opaqueClosure edge m result needsMi, its, es', h, _, he => by
    rw [addEdges] at he; exact closure_adds h he
  | .opaqueClosureCreate info, its, es', h, hl, he => by
    rw [addEdges] at he; exact addEdges_adds info h hl he
  | .returnType info, its, es', h, hl, he => by
    rw [addEdges] at he; exact addEdges_adds info h hl he
  | .finalizer _, its, es', h, _, he => by rw [addEdges] at he; cases he; exact .nil h
  | .modifyOp info, its, es', h, hl, he => by
    rw [addEdges] at he; exact addEdges_adds info h hl he
  | .task info, its, es', h, hl, he => by
    rw [addEdges] at he; exact addEdges_adds info h hl he
  | .virtualMatch info, its, es', h, hl, he => by
    rw [addEdges] at he
    cases h1 : addMethodMatch env (encodeL its) info true none with
    | error e => rw [h1] at he; cases he
    | ok r => rw [h1] at he; cases he; exact lookup_adds h (hl _ (by simp [leaves])) h1
  | .virtualSplit split, its, es', h, hl, he => by
    rw [addEdges] at he; exact unionSplit_adds h hl he
  | .virtualInvoke edge m result atype needsMi, its, es', h, _, he => by
    rw [addEdges] at he
    simpa [leaves] using invoke_adds h he
  | .globalAccess b, its, es', h, _, he => by
    rw [addEdges] at he; cases he
    refine ⟨its ++ [.call false (.binding b)], by simp [Item.encode, mark],
      Good.append h (.call false (.binding b)) rfl (by simp [Item.lookTy]), by simp [leaves, Recorded]⟩

theorem addEdgesList_adds {env} : ∀ (infos : List CallInfo) {its es'}, (∀ i ∈ its, i.Ok) →
    (∀ l ∈ leavesList infos, LeafOk l) → addEdgesList env (encodeL its) infos = .ok es' →
    Adds env its es' (leavesList infos)
  | [], its, es', h, _, he => by rw [addEdgesList] at he; cases he; exact .nil h
  | info :: rest, its, es', h, hl, he => by
    rw [addEdgesList] at he
    simp only [leavesList, List.mem_append] at hl
    cases h1 : addEdges env (encodeL its) info with
    | error e => rw [h1] at he; cases he
    | ok es1 =>
      rw [h1] at he
      refine (addEdges_adds info h (fun l hm => hl l (.inl hm)) h1).seq ?_
      rintro its1 hok rfl
      exact addEdgesList_adds rest hok (fun l hm => hl l (.inr hm)) he

theorem addEdgesArgs_adds {env} : ∀ (args : List (Option (List CallInfo))) {its es'},
    (∀ i ∈ its, i.Ok) → (∀ l ∈ leavesArgs args, LeafOk l) →
    addEdgesArgs env (encodeL its) args = .ok es' → Adds env its es' (leavesArgs args)
  | [], its, es', h, _, he => by rw [addEdgesArgs] at he; cases he; exact .nil h
  | none :: rest, its, es', h, hl, he => by
    rw [addEdgesArgs] at he; exact addEdgesArgs_adds rest h hl he
  | some each :: rest, its, es', h, hl, he => by
    rw [addEdgesArgs] at he
    simp only [leavesArgs, List.mem_append] at hl
    cases h1 : addEdgesList env (encodeL its) each with
    | error e => rw [h1] at he; cases he
    | ok es1 =>
      rw [h1] at he
      refine (addEdgesList_adds each h (fun l hm => hl l (.inl hm)) h1).seq ?_
      rintro its1 hok rfl
      exact addEdgesArgs_adds rest hok (fun l hm => hl l (.inr hm)) he
end

/-- `add_edges!` records what a `CallInfo` of any type needs and keeps every item of the list. -/
def AddEdgesRecords : Prop :=
  ∀ (env : EdgeEnv) (its : List Item) (info : CallInfo) (es' : List Edge),
    (∀ i ∈ its, i.Ok) → (∀ l ∈ leaves info, LeafOk l) →
    addEdges env (encodeL its) info = .ok es' →
    ∃ its', es' = encodeL its' ∧ decode es' = some its' ∧
      (∀ i ∈ its, ∃ i' ∈ its', Covers env i' i) ∧ ∀ l ∈ leaves info, Recorded env its' l

theorem addEdgesRecords_proven : AddEdgesRecords := by
  intro env its info es' h hl he
  obtain ⟨its', rfl, hg, hr⟩ := addEdges_adds info h hl he
  exact ⟨its', rfl, decode_encode its' hg.ok, hg.keeps, hr⟩

/-- The method an edge stands for. -/
def methodOf (env : EdgeEnv) : Edge → Option Nat
  | .method u => some u
  | e => (miOf env e).map env.miDef

/-- The edge list names every method that a recorded lookup returned. -/
def LookupMethodsListed : Prop :=
  ∀ (env : EdgeEnv) (its : List Item) (info : MatchInfo) (miEdge : Bool),
    Recorded env its (.lookup info miEdge) →
    (∀ m ∈ info.results, env.miDef m.mi = m.method) →
    (∀ (i c : Nat) (m : MatchR), info.edges[i]? = some (some c) → info.results[i]? = some m →
      env.miDef (env.ciMi c) = m.method) →
    ∀ m ∈ info.results, ∃ i ∈ its, ∃ t, i.Lists t ∧ methodOf env t = some m.method

theorem Stronger.methodOf {env : EdgeEnv} {e' e : Edge} (h : Stronger env e' e) :
    stmtinfo.methodOf env e' = stmtinfo.methodOf env e := by
  rcases h with rfl | ⟨m, c, rfl, rfl, h⟩ | ⟨u, m, rfl, h, h'⟩
  · rfl
  · simp [stmtinfo.methodOf, miOf, h]
  · cases e' <;> simp_all [stmtinfo.methodOf, miOf]

theorem lookupMethodsListed_proven : LookupMethodsListed := by
  rintro env its info miEdge ⟨-, ⟨i, hi, hl⟩, -⟩ hmi hci m hm
  cases i with
  | sig => exact hl.elim
  | group pa k a ts =>
    obtain ⟨-, -, -, rfl⟩ := hl
    obtain ⟨j, hj, hjm⟩ := List.getElem_of_mem hm
    refine ⟨_, hi, methodMatchEdge info j miEdge, ?_, ?_⟩
    · simp only [Item.Lists, matchEdges, List.mem_map]
      exact ⟨j, by simpa using hj, rfl⟩
    · unfold methodMatchEdge
      split
      · rename_i c hc
        have : info.edges[j]? = some (some c) := by
          cases h : info.edges[j]? with
          | none => simp [h] at hc
          | some x => simp only [h, Option.join_some] at hc; rw [hc]
        simp [methodOf, miOf, hci j c m this (by rw [← hjm]; exact List.getElem?_eq_getElem hj)]
      · have hg : info.results[j]! = m := by simp [getElem!_pos, hj, hjm]
        simp only [hg]
        split <;> simp [methodOf, miOf, hmi m hm]
  | call pa t =>
    obtain ⟨-, -, m', mi, hr, -, -, hs⟩ := hl
    rw [hr] at hm
    obtain rfl := List.mem_singleton.1 hm
    refine ⟨_, hi, t, rfl, ?_⟩
    rw [hs.methodOf, soleTarget]
    split
    · rename_i c hc
      have : info.edges[0]? = some (some c) := by
        cases h : info.edges with
        | nil => simp [h] at hc
        | cons x l => simp only [h, List.head?_cons, Option.join_some] at hc; simp [hc]
      simp [methodOf, miOf, hci 0 c m this (by simp [hr])]
    · simp [methodOf, miOf, hmi m (by simp [hr])]

/-! ## `seen` in `compute_edges!` -/

/-- `==` types have the same hash. -/
def HashOk (env : EdgeEnv) : Prop := ∀ a b, env.tyEq a b = true → env.sigHash a = env.sigHash b

/-- `seen` has the hash of every signature that a lookup which does not cover it could find. -/
def SeenOk (env : EdgeEnv) (its : List Item) (seen : Option (List Nat)) : Prop :=
  ∀ s, seen = some s → ∀ i ∈ its, ∀ a, i.lookTy = some a → env.sigHash a ∈ s

theorem addMethodMatch_seen {env : EdgeEnv} (hh : HashOk env) {its : List Item}
    (h : ∀ i ∈ its, i.Ok) {seen : Option (List Nat)} (hs : SeenOk env its seen) (info : MatchInfo)
    (miEdge : Bool) :
    (addMethodMatch env (encodeL its) info miEdge seen).map (·.1) =
      (addMethodMatch env (encodeL its) info miEdge none).map (·.1) := by
  have h0 : isNewLookup env info none = false := by simp [isNewLookup]
  simp only [addMethodMatch_eq, h0, Bool.false_eq_true, ite_false]
  cases hn : isNewLookup env info seen with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases matchBody .. <;> rfl
  | true =>
    simp only [isNewLookup, Bool.and_eq_true, Bool.not_eq_true'] at hn
    obtain ⟨hf, hn⟩ := hn
    cases seen with
    | none => simp at hn
    | some s =>
      have hk : ∀ i ∈ its, ∀ a, i.lookTy = some a → env.tyEq a info.atype = false := by
        intro i hi a ha
        cases he : env.tyEq a info.atype with
        | false => rfl
        | true =>
          have := hs s rfl i hi a ha
          rw [hh _ _ he] at this
          simp [this] at hn
      have hm : hasMissingEdge env info.atype (encodeL its) = false := by
        rw [missing_enc _ _ _ h, List.any_eq_false]
        intro i hi hm
        unfold isMissing at hm
        split at hm
        · rw [hk _ hi _ rfl] at hm; cases hm
        · cases hm
      have hw : withMissing env (encodeL its) info true = withMissing env (encodeL its) info false := by
        simp [withMissing, hm]
      have hw' : withMissing env (encodeL its) info false =
          encodeL (its ++ [.sig info.atype .methodTable]) := by
        simp [withMissing, hm, hf, Item.encode]
      have hfind : findEncodedLookup env info.atype (encodedCount info) (matchEdges info miEdge) []
          (withMissing env (encodeL its) info false) = none := by
        rw [hw']
        rcases find_enc env info.atype (encodedCount info) (matchEdges info miEdge)
          (its ++ [.sig info.atype .methodTable]) [] (by
            intro i hi
            rcases List.mem_append.1 hi with hi | hi
            · exact h i hi
            · cases List.mem_singleton.1 hi; exact .inr rfl) with ⟨-, h⟩ | ⟨x, pa, a, ts, y, he, hg, -⟩
        · exact h
        · have hmem : Item.group pa (encodedCount info) a ts ∈ its ++ [.sig info.atype .methodTable] := by
            rw [he]; simp
          simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hmem
          have hle : encodedCount info ≤ 0 := by
            simp only [encodedCount, hf, Bool.false_eq_true, ite_false]; omega
          have := hk _ hmem a (by simp [Item.lookTy, hle])
          simp [isGroup, this] at hg
      simp only [ite_true, hw, hfind]
      cases matchBody .. <;> rfl

/-- `compute_edges!` gives the edges that `add_edges!` on one statement after another gives, so
its set of seen hashes loses nothing. A lookup that covers its signature has a match. -/
def ComputeEdgesSeen : Prop :=
  ∀ (env : EdgeEnv) (limit : Nat) (its : List Item) (infos : List CallInfo),
    HashOk env → (∀ i ∈ its, i.Ok) → (∀ info ∈ infos, ∀ l ∈ leaves info, LeafOk l) →
    (∀ info ∈ infos, ∀ m b, .lookup m b ∈ leaves info → m.fullmatch = true → m.results ≠ []) →
    computeEdges env limit (encodeL its) infos = infos.foldlM (addEdges env) (encodeL its)

theorem computeEdges_go {env : EdgeEnv} (hh : HashOk env) :
    ∀ (infos : List CallInfo) (its : List Item) (seen : Option (List Nat)) (n : Nat),
    (∀ i ∈ its, i.Ok) → SeenOk env its seen → (∀ info ∈ infos, ∀ l ∈ leaves info, LeafOk l) →
    (∀ info ∈ infos, ∀ m b, .lookup m b ∈ leaves info → m.fullmatch = true → m.results ≠ []) →
    computeEdges.go env (encodeL its) seen n infos = infos.foldlM (addEdges env) (encodeL its)
  | [], its, seen, n, _, _, _, _ => by simp [computeEdges.go]
  | info :: infos, its, seen, n, h, hs, hl, hf => by
    rw [List.foldlM_cons]
    have hl' : ∀ info ∈ infos, ∀ l ∈ leaves info, LeafOk l := fun i hi => hl i (by simp [hi])
    have hf' : ∀ info ∈ infos, ∀ m b, .lookup m b ∈ leaves info → m.fullmatch = true → m.results ≠ [] :=
      fun i hi => hf i (by simp [hi])
    have other : (do computeEdges.go env (← addEdges env (encodeL its) info) none n infos) =
        addEdges env (encodeL its) info >>= fun es => infos.foldlM (addEdges env) es := by
      cases h1 : addEdges env (encodeL its) info with
      | error e => rfl
      | ok es1 =>
        obtain ⟨its1, rfl, hg, -⟩ := addEdges_adds info h (hl info (by simp)) h1
        exact computeEdges_go hh infos its1 none n hg.ok nofun hl' hf'
    cases info with
    | noCall =>
      rw [computeEdges.go, computeEdges_go hh infos its seen n h hs hl' hf', addEdges]; rfl
    | methodMatch info =>
      rw [computeEdges.go, addEdges]
      generalize hb : (seen.isNone && decide ((encodeL its).length > n) && !info.fullmatch) = rb
      generalize hsn : (if rb = true then some (seenHashes env (encodeL its)) else seen) = sn
      generalize (if rb = true then 2 * (encodeL its).length else n) = n'
      have hsn' : SeenOk env its sn := by
        rw [← hsn]
        split
        · rintro s ⟨⟩ i hi a ha
          simp only [seenHashes, List.mem_filterMap]
          refine ⟨.ty a, List.mem_flatMap.2 ⟨i, hi, ?_⟩, rfl⟩
          unfold Item.lookTy at ha
          split at ha
          · cases ha; simp [Item.encode]
          · split at ha
            · cases ha; simp [Item.encode]
            · cases ha
          · cases ha
        · exact hs
      have heq := addMethodMatch_seen hh h hsn' info false
      show (do
        let r ← addMethodMatch env (encodeL its) info false sn
        computeEdges.go env r.1 r.2 n' infos) = _
      cases h1 : addMethodMatch env (encodeL its) info false sn with
      | error e =>
        rw [h1] at heq
        cases h2 : addMethodMatch env (encodeL its) info false none with
        | error e' => rw [h2] at heq; cases heq; rfl
        | ok r => rw [h2] at heq; cases heq
      | ok r =>
        obtain ⟨es1, sn1⟩ := r
        rw [h1] at heq
        obtain ⟨hsn1, its1, rfl, hg, -⟩ :=
          addMethodMatch_spec env its h info false sn sn1 es1 (hl (.methodMatch info) (by simp) _ (by simp [leaves])) h1
        have : SeenOk env its1 sn1 := by
          intro s hs1 i hi a ha
          rw [hsn1, newSeen] at hs1
          rcases hg.look i hi a ha with ⟨j, hj, hja⟩ | ⟨rfl, hnf⟩
          · split at hs1
            · cases sn with
              | none => cases hs1
              | some s0 => cases hs1; exact List.mem_cons_of_mem _ (hsn' s0 rfl j hj a hja)
            · exact hsn' s hs1 j hj a hja
          · have hnf : info.fullmatch = false := by
              rcases hnf with hnf | hnf
              · exact hnf
              · cases hfm : info.fullmatch with
                | false => rfl
                | true => exact absurd hnf (hf (.methodMatch info) (by simp) info false (by simp [leaves]) hfm)
            split at hs1
            · cases sn with
              | none => cases hs1
              | some s0 => cases hs1; exact List.mem_cons_self
            · rename_i hnl
              subst hs1
              simpa [isNewLookup, hnf] using hnl
        cases h2 : addMethodMatch env (encodeL its) info false none with
        | error e' => rw [h2] at heq; cases heq
        | ok r2 =>
          rw [h2] at heq
          have : r2.1 = encodeL its1 := (Except.ok.inj heq).symm
          show computeEdges.go env (encodeL its1) sn1 n' infos = infos.foldlM (addEdges env) r2.1
          rw [this]
          exact computeEdges_go hh infos its1 sn1 n' hg.ok ‹_› hl' hf'
    | _ =>
      rw [computeEdges.go]
      · exact other
      all_goals (intros; simp at *)

theorem computeEdgesSeen_proven : ComputeEdgesSeen := by
  intro env limit its infos hh h hl hf
  exact computeEdges_go hh infos its none limit h nofun hl hf

/-! ## Adding an edge again -/

/-- The lists where the item before a target never makes it look like the target of a signature:
no lookup without targets, and no marker before a `Method`. -/
def Plain (its : List Item) : Prop := ∀ i ∈ its, i.endTy = none ∧ ∀ u, i ≠ .call true (.method u)

/-- The test says the same about the edge it put in place. -/
def HitAgain (hit : Option Edge → Edge → Option (Edge × Bool)) : Prop :=
  ∀ p e e' s, hit p e = some (e', s) → ∃ s', hit p e' = some (e', s') ∧ (s' = s ∨ ∃ u, e = .method u)

theorem hitItem_again {hit} (hh : HitOk hit) (ha : HitAgain hit) {i i'}
    (hp : ∀ u, i ≠ .call true (.method u)) (h : hitItem hit none i = some i') :
    hitItem hit none i' = some i' ∧ i'.endTy = none := by
  have hpa : ∀ e, hit (some .possiblyAmbiguous) e = hit none e := fun e => hh.prev _ e rfl
  cases i with
  | group => simp [hitItem] at h
  | sig t x =>
    simp only [hitItem, Option.map_eq_some_iff] at h
    obtain ⟨⟨x', s⟩, h1, rfl⟩ := h
    obtain ⟨s', h2, -⟩ := ha _ _ _ _ h1
    exact ⟨by simp [hitItem, h2], rfl⟩
  | call pa t =>
    have hq : ∀ (pa : Bool) e, hit (if pa = true then some .possiblyAmbiguous else (none : Option Sig).map .ty) e = hit none e := by
      intro pa e; cases pa
      · rfl
      · exact hpa e
    simp only [hitItem, Option.map_eq_some_iff, hq] at h
    obtain ⟨⟨x', s⟩, h1, rfl⟩ := h
    obtain ⟨s', h2, h3⟩ := ha _ _ _ _ h1
    refine ⟨?_, rfl⟩
    simp only [hitItem, hq, h2, Option.map_some, Option.some.injEq, Item.call.injEq, and_true]
    rcases h3 with rfl | ⟨u, rfl⟩
    · cases pa <;> cases s' <;> rfl
    · cases pa with
      | false => rfl
      | true => exact absurd rfl (hp u)

theorem addItem_again {hit} (hh : HitOk hit) (ha : HitAgain hit) (new : Item)
    (hn : hitItem hit none new = some new) : ∀ its : List Item, Plain its →
    addItem hit new (addItem hit new its) = addItem hit new its := by
  have key : ∀ its, Plain its →
      (∀ r, scanItems hit none its = some r → scanItems hit none r = some r) ∧
      (scanItems hit none its = none → scanItems hit none (its ++ [new]) = some (its ++ [new])) := by
    intro its
    induction its with
    | nil => intro _; exact ⟨nofun, fun _ => by simp [scanItems, hn]⟩
    | cons i its ih =>
      intro hp
      have hi := hp i (by simp)
      have ih := ih fun j hj => hp j (by simp [hj])
      constructor
      · intro r hr
        rw [scanItems] at hr
        split at hr
        · rename_i i' h1
          cases hr
          have := hitItem_again hh ha hi.2 h1
          simp [scanItems, this.1]
        · rename_i h1
          rw [hi.1] at hr
          obtain ⟨r', h2, rfl⟩ := Option.map_eq_some_iff.1 hr
          simp [scanItems, h1, hi.1, ih.1 r' h2]
      · intro hr
        rw [scanItems] at hr
        split at hr
        · cases hr
        · rename_i h1
          rw [hi.1, Option.map_eq_none_iff] at hr
          simp [scanItems, h1, hi.1, ih.2 hr]
  intro its hp
  unfold addItem
  cases h : scanItems hit none its with
  | none => simp [(key its hp).2 h]
  | some r => simp [(key its hp).1 r h]

/-- Adding a dispatch, `invoke` or inlining edge again changes nothing. -/
def AddEdgeAgain : Prop :=
  ∀ (env : EdgeEnv) (its : List Item), (∀ i ∈ its, i.Ok) → Plain its →
    (∀ m pa, addOneEdgeMI env (addOneEdgeMI env (encodeL its) m pa) m pa =
      addOneEdgeMI env (encodeL its) m pa) ∧
    (∀ c pa, addOneEdgeCI env (addOneEdgeCI env (encodeL its) c pa) c pa =
      addOneEdgeCI env (encodeL its) c pa) ∧
    (∀ a c, env.tyEq a a = true → addInvokeEdgeCI env (addInvokeEdgeCI env (encodeL its) a c) a c =
      addInvokeEdgeCI env (encodeL its) a c) ∧
    (∀ a m, env.tyEq a a = true →
      addInvokeEdgeMI env (addInvokeEdgeMI env (encodeL its) a (.mi m)) a (.mi m) =
        addInvokeEdgeMI env (encodeL its) a (.mi m)) ∧
    (∀ a u, env.tyEq a a = true →
      addInvokeEdgeMI env (addInvokeEdgeMI env (encodeL its) a (.method u)) a (.method u) =
        addInvokeEdgeMI env (encodeL its) a (.method u)) ∧
    (∀ m, addInliningEdgeMI env (addInliningEdgeMI env (encodeL its) m) m =
      addInliningEdgeMI env (encodeL its) m) ∧
    ∀ c, addInliningEdgeCI env (addInliningEdgeCI env (encodeL its) c) c =
      addInliningEdgeCI env (encodeL its) c

theorem add_again {env hit new its} (hh : HitOk hit) (hu : HitUp env hit) (ha : HitAgain hit)
    (h : ∀ i ∈ its, i.Ok) (hp : Plain its) (hn : hitItem hit none new = some new) (hok : new.Ok)
    (hl : new.lookTy = none) (f : List Edge → List Edge)
    (hf : ∀ es, f es = (scanEdges hit [] es).getD (es ++ new.encode)) :
    f (f (encodeL its)) = f (encodeL its) := by
  have h1 := (addItem_good (A := fun _ => True) hu new its h hok hl).1.ok
  rw [hf (encodeL its), addItem_enc hh new its h, hf, addItem_enc hh new _ h1, addItem_again hh ha new hn its hp]

theorem one_mi_again (env m pa) : HitAgain (oneHitMI env m pa) := by
  intro p e e' s h
  have h' := h
  unfold oneHitMI at h'
  split at h'
  · cases h'; exact ⟨_, h, .inl rfl⟩
  · cases h'

theorem one_ci_again (env c pa) : HitAgain (oneHitCI env c pa) := by
  intro p e e' s h
  unfold oneHitCI at h
  split at h
  · rename_i hc
    have hp := (Bool.and_eq_true _ _ ▸ hc : _ ∧ _).2
    cases e <;> simp only [reduceCtorEq] at h
    · split at h
      · rename_i he
        cases h; exact ⟨_, by unfold oneHitCI; rw [ite_eq_left hc]; simp only [he, ite_true], .inl rfl⟩
      · cases h
    · cases h
      exact ⟨!pa, by simp [oneHitCI, miOf, hp], .inl rfl⟩
  · cases h

theorem invoke_mi_again (env a t) : HitAgain (invokeHitMI env a t) := by
  intro p e e' s h
  have : e' = e := by
    unfold invokeHitMI at h; simp only at h
    generalize (_ && _) = q at h
    cases q <;> simp at h
    exact h.1.symm
  subst this; exact ⟨s, h, .inl rfl⟩

theorem invoke_ci_again (env a c) : HitAgain (invokeHitCI env a c) := by
  intro p e e' s h
  unfold invokeHitCI at h
  split at h
  · rename_i hc
    refine ⟨false, ?_, ?_⟩ <;> cases e <;> simp only [reduceCtorEq] at h <;> split at h <;> cases h <;>
      simp_all [invokeHitCI]
  · cases h

theorem inline_mi_again (env m) : HitAgain (inlineHitMI env m) := by
  intro p e e' s h
  cases e <;> simp only [inlineHitMI, reduceCtorEq] at h <;> split at h <;> cases h <;>
    exact ⟨true, by simp_all [inlineHitMI], by simp⟩

theorem inline_ci_again (env c) : HitAgain (inlineHitCI env c) := by
  intro p e e' s h
  cases e <;> simp only [inlineHitCI, reduceCtorEq] at h <;> split at h <;> cases h <;>
    exact ⟨true, by simp_all [inlineHitCI], by simp⟩

theorem addEdgeAgain_proven : AddEdgeAgain := by
  intro env its h hp
  refine ⟨fun m pa => ?_, fun c pa => ?_, fun a c ha => ?_, fun a m ha => ?_, fun a u ha => ?_,
    fun m => ?_, fun c => ?_⟩
  · exact add_again (new := .call pa (.mi m)) (one_mi_ok env m pa) (one_mi_up env m pa) (one_mi_again env m pa) h hp
      (by cases pa <;> simp [hitItem, oneHitMI, miOf, prevIsType]) rfl rfl
      (fun es => addOneEdgeMI env es m pa) (fun es => by rw [addOneEdgeMI, oneNew_enc])
  · exact add_again (new := .call pa (.ci c)) (one_ci_ok env c pa) (one_ci_up env c pa) (one_ci_again env c pa) h hp
      (by cases pa <;> simp [hitItem, oneHitCI, miOf, prevIsType]) rfl rfl
      (fun es => addOneEdgeCI env es c pa) (fun es => by rw [addOneEdgeCI, oneNew_enc])
  · exact add_again (new := .sig a (.ci c)) (invoke_ci_ok env a c) (invoke_ci_up env a c) (invoke_ci_again env a c) h hp
      (by simp [hitItem, invokeHitCI, prevIsSig, ha]) (.inl rfl) rfl
      (fun es => addInvokeEdgeCI env es a c) (fun es => rfl)
  · exact add_again (new := .sig a (.mi m)) (invoke_mi_ok env a _) (invoke_mi_up env a _) (invoke_mi_again env a _) h hp
      (by simp [hitItem, invokeHitMI, prevIsSig, ha, sameObj, key?]) (.inl rfl) rfl
      (fun es => addInvokeEdgeMI env es a (.mi m)) (fun es => rfl)
  · exact add_again (new := .sig a (.method u)) (invoke_mi_ok env a _) (invoke_mi_up env a _) (invoke_mi_again env a _) h hp
      (by simp [hitItem, invokeHitMI, prevIsSig, ha, sameObj, key?]) (.inl rfl) rfl
      (fun es => addInvokeEdgeMI env es a (.method u)) (fun es => rfl)
  · exact add_again (new := .sig (env.methodSig (env.miDef m)) (.mi m)) (inline_mi_ok env m) (inline_mi_up env m) (inline_mi_again env m) h hp
      (by simp [hitItem, inlineHitMI]) (.inl rfl) rfl
      (fun es => addInliningEdgeMI env es m) (fun es => rfl)
  · exact add_again (new := .sig (env.methodSig (env.miDef (env.ciMi c))) (.ci c)) (inline_ci_ok env c) (inline_ci_up env c) (inline_ci_again env c) h hp
      (by simp [hitItem, inlineHitCI]) (.inl rfl) rfl
      (fun es => addInliningEdgeCI env es c) (fun es => rfl)

/-! ## Backedges -/

/-- The backedge for a target under a signature (`none` for a dispatch edge). -/
def targetBackedge (env : EdgeEnv) (t : Option Sig) (e : Edge) : List (Option Sig × Edge) :=
  match e with
  | .methodTable | .binding _ => [(t, e)]
  | e => ((miOf env e).map fun m => (t, Edge.mi m)).toList

/-- The backedges of an item. -/
def Item.backedges (env : EdgeEnv) : Item → List (Option Sig × Edge)
  | .call _ t => targetBackedge env none t
  | .group _ _ _ ts => ts.flatMap (targetBackedge env none)
  | .sig t x => targetBackedge env (some t) x

theorem fwd_target {env : EdgeEnv} {e : Edge} (he : isAlone e = true) {rest bs}
    (h : forwardBackedges env (e :: rest) = .ok bs) :
    ∃ bs', forwardBackedges env rest = .ok bs' ∧ bs = targetBackedge env none e ++ bs' := by
  cases e <;> simp only [isAlone, Bool.false_eq_true] at he <;> rw [forwardBackedges] at h
  all_goals first
    | exact ⟨bs, h, by simp [targetBackedge, miOf]⟩
    | (cases h1 : forwardBackedges env rest with
       | error => rw [h1] at h; cases h
       | ok bs' => rw [h1] at h; cases h; exact ⟨bs', rfl, by simp [targetBackedge, miOf]⟩)
    | cases h

theorem fwd_targets {env : EdgeEnv} : ∀ {ts : List Edge}, (∀ t ∈ ts, isTarget t = true) → ∀ {rest bs},
    forwardBackedges env (ts ++ rest) = .ok bs →
    ∃ bs', forwardBackedges env rest = .ok bs' ∧ bs = ts.flatMap (targetBackedge env none) ++ bs'
  | [], _, rest, bs, h => ⟨bs, h, by simp⟩
  | t :: ts, ht, rest, bs, h => by
    have h1 : isAlone t = true := by have := ht t (by simp); cases t <;> simp_all [isTarget, isAlone]
    obtain ⟨b1, h2, rfl⟩ := fwd_target h1 h
    obtain ⟨b2, h3, rfl⟩ := fwd_targets (fun x hx => ht x (by simp [hx])) h2
    exact ⟨b2, h3, by simp⟩

theorem fwd_enc {env : EdgeEnv} : ∀ {its : List Item}, (∀ i ∈ its, i.Ok) → ∀ {bs},
    forwardBackedges env (encodeL its) = .ok bs → bs = its.flatMap (Item.backedges env)
  | [], _, bs, h => by simp [forwardBackedges, pure, Except.pure] at h; simp [h]
  | i :: its, hok, bs, h => by
    have hi := hok i (by simp)
    have ih := fun {bs} => fwd_enc (env := env) (its := its) (fun j hj => hok j (by simp [hj])) (bs := bs)
    rw [encodeL_cons] at h
    rw [List.flatMap_cons]
    cases i with
    | call pa t =>
      have : forwardBackedges env (t :: encodeL its) = .ok bs := by
        cases pa <;> simp only [Item.encode, mark, List.cons_append, List.nil_append, ite_true,
          Bool.false_eq_true, ite_false] at h
        · exact h
        · rwa [forwardBackedges] at h
      obtain ⟨b1, h1, rfl⟩ := fwd_target hi this
      rw [ih h1]; rfl
    | group pa k a ts =>
      have : forwardBackedges env (ts ++ encodeL its) = .ok bs := by
        cases pa <;> simp only [Item.encode, mark, List.cons_append, List.nil_append, ite_true,
          Bool.false_eq_true, ite_false] at h
        · rwa [forwardBackedges] at h
        · rwa [forwardBackedges, forwardBackedges] at h
      obtain ⟨b1, h1, rfl⟩ := fwd_targets hi.2 this
      rw [ih h1]; rfl
    | sig t x =>
      simp only [Item.encode, List.cons_append, List.nil_append] at h
      cases x <;> simp only [Item.Ok, isTarget, reduceCtorEq, Bool.false_eq_true, or_self] at hi <;>
        rw [forwardBackedges] at h
      case method => rw [ih h]; rfl
      all_goals
        cases h1 : forwardBackedges env (encodeL its) with
        | error => rw [h1] at h; cases h
        | ok bs' => rw [h1] at h; cases h; rw [ih h1]; rfl

theorem Stronger.backedge {env : EdgeEnv} {e' e : Edge} (h : Stronger env e' e) (t : Option Sig) :
    ∀ b ∈ targetBackedge env t e, b ∈ targetBackedge env t e' := by
  rcases h with rfl | ⟨m, c, rfl, rfl, h⟩ | ⟨u, m, rfl, h, h'⟩
  · exact fun _ h => h
  · simp [targetBackedge, miOf, h]
  · simp [targetBackedge, miOf]

/-- Every backedge of an edge list is still one after `add_edges!`: with the same signature and
the same method instance, binding or method table. -/
def BackedgesKept : Prop :=
  ∀ (env : EdgeEnv) (its : List Item) (info : CallInfo) (es' : List Edge)
    (bs bs' : List (Option Sig × Edge)),
    (∀ i ∈ its, i.Ok) → (∀ l ∈ leaves info, LeafOk l) →
    addEdges env (encodeL its) info = .ok es' →
    forwardBackedges env (encodeL its) = .ok bs → forwardBackedges env es' = .ok bs' →
    ∀ b ∈ bs, b ∈ bs'

theorem backedgesKept_proven : BackedgesKept := by
  intro env its info es' bs bs' h hl he hb hb'
  obtain ⟨its', rfl, hg, -⟩ := addEdges_adds info h hl he
  rw [fwd_enc h hb, fwd_enc hg.ok hb']
  intro b hb
  obtain ⟨i, hi, hb⟩ := List.mem_flatMap.1 hb
  obtain ⟨i', hi', hc⟩ := hg.keeps i hi
  refine List.mem_flatMap.2 ⟨i', hi', ?_⟩
  cases i' <;> cases i <;> simp only [Covers, Item.backedges] at hc hb ⊢ <;> try exact hc.elim
  · exact hc.2.backedge _ _ hb
  · obtain ⟨-, -, -, rfl⟩ := hc; exact hb
  · obtain ⟨rfl, hc⟩ := hc; exact hc.backedge _ _ hb

/-! ## Flattening the proofs -/

/-- `materialize_inference_edges` gives an edge list with every item of the source and of the proofs
reached from it, in the sense of `Kept`. No proof is left in it. -/
def MaterializeKeeps : Prop :=
  ∀ (env : EdgeEnv) (P : Nat → List Item) (fuel : Nat) (its : List Item) (es : List Edge),
    (∀ a, env.tyEgal a a = true) → (∀ p, env.proofEdges p = encodeL (P p) ∧ ∀ i ∈ P p, SrcOk i) →
    (∀ i ∈ its, SrcOk i) → materialize env fuel (encodeL its) = .ok es →
    ∃ its', es = encodeL its' ∧ decode es = some its' ∧ (∀ pa p, .call pa (.proof p) ∉ its') ∧
      ∀ i, InSource P its i → Kept env its' i

theorem materializeKeeps_proven : MaterializeKeeps := by
  intro env P fuel its es hr hP hok h
  obtain ⟨its', rfl, h1, h2⟩ := materialize_kept env P hr hP fuel its es hok h
  exact ⟨its', rfl, decode_encode its' h1, h2⟩

/-- The item checks the dispatch edge to `c` over the whole signature of its method instance.
`sub` is `<:`. -/
def ChecksDispatch (env : EdgeEnv) (sub : Sig → Sig → Bool) (c : Nat) : Item → Prop
  | .call pa t => pa = false ∧ t = .ci c
  | .group pa _ a ts => pa = false ∧ .ci c ∈ ts ∧ sub (env.miSpec (env.ciMi c)) a = true
  | .sig .. => False

/-- A dispatch edge in the source is still checked over its whole signature after the flattening. -/
def MaterializeKeepsDispatch : Prop :=
  ∀ (env : EdgeEnv) (sub : Sig → Sig → Bool) (P : Nat → List Item) (fuel : Nat) (its : List Item)
    (es : List Edge) (c : Nat),
    (∀ a, env.tyEgal a a = true) → (∀ a, sub a a = true) →
    (∀ p, env.proofEdges p = encodeL (P p) ∧ ∀ i ∈ P p, SrcOk i) →
    (∀ i ∈ its, SrcOk i) → materialize env fuel (encodeL its) = .ok es →
    .call false (.ci c) ∈ its → ∃ its', decode es = some its' ∧ ∃ i ∈ its', ChecksDispatch env sub c i

/-- A call of `Tuple{typeof(h), Int}` and one of `Tuple{typeof(h), Any}` with the same target, whose
signature is the second type (`⟨2, _⟩`), and a proof without edges. -/
theorem materializeKeepsDispatch_refuted : ¬ MaterializeKeepsDispatch := by
  intro h
  let env : EdgeEnv :=
    { ciMi := fun c => c, miDef := fun m => m, miSpec := fun _ => ⟨2, .bottom⟩
      methodSig := fun _ => ⟨3, .bottom⟩, tyEq := fun a b => a.oid == b.oid
      tyEgal := fun a b => a.oid == b.oid, sigHash := fun a => a.oid, proofEdges := fun _ => [] }
  let its : List Item :=
    [.group false 1 ⟨1, .bottom⟩ [.ci 0], .call false (.ci 0), .call false (.proof 0)]
  have hs : ∀ i ∈ its, SrcOk i := by
    intro i hi
    simp only [its, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simp [SrcOk, Item.Ok, isAlone, isTarget]
  have he : materialize env 5 (encodeL its) = .ok [.int 1, .ty ⟨1, .bottom⟩, .ci 0] := by
    simp [materialize, its, encodeL, Item.encode, mark, materializeLoop, env, markTargets,
      isStandaloneKind, key?, dropMarkers, dropIdentities, bind, Except.bind, pure, Except.pure,
      List.lookup]
  obtain ⟨its', hd, i, hi, hc⟩ := h env (fun a b => decide (a.oid ≤ b.oid)) (fun _ => []) 5 its _ 0
    (by simp [env]) (by simp) (by simp [env]) hs he (by simp [its])
  have : its' = [.group false 1 ⟨1, .bottom⟩ [.ci 0]] := by
    simpa [decode] using hd.symm
  subst this
  cases List.mem_singleton.1 hi
  simp [ChecksDispatch, env] at hc

/-! ## The two ends of an edge list -/

/-- Reading back what the encoding writes gives the same items, markers and missing-method edges
included. -/
def DecodeEncode : Prop := ∀ its : List Item, (∀ i ∈ its, i.Ok) → decode (encodeL its) = some its

theorem decodeEncode_proven : DecodeEncode := decode_encode

/-- When the first stage of `verify_method` ends with a world range that is not empty, it has
checked every item of the edge list, and the range of each check contains the result. The
validation world is not the require world, as then the stage skips the edges. -/
def WalkChecksItems : Prop :=
  ∀ (O : Oracle) (vw d : Nat) (its : List Item) (s s' : RS Workspace) (initial : InitialState)
    (w : WorkState) (r : ResultState),
    s.ws.initialStates[d - 1]? = some initial → initial.callees.toList = encodeL its →
    (∀ i ∈ its, WalkOk i) → vw ≠ s.heap.requireWorld →
    (initAndProcessCallees O vw d).run s = .ok ((), s') →
    s'.ws.workStates[d - 1]? = some w → w.stage = .recursivePhase →
    s'.ws.resultStates[d - 1]? = some r → r.resultMaxworld ≠ 0 →
    ∃ c, s.heap.ciR initial.codeinst = .ok c ∧ ∀ i ∈ its,
      Checked O s ⟨initial.callees, c.minWorld, vw, initial.image⟩ r.resultMinworld r.resultMaxworld i

theorem walkChecksItems_proven : WalkChecksItems :=
  fun O vw d its s s' initial w r h1 h2 h3 h4 h5 => walk_spec O vw d its s initial h1 h2 h3 h4 () s' h5 w r

/-- `record_invoke_edge!` with a cache of the pairs in `its` skips a pair only if `its` has the
same target under an equal signature, and otherwise the cache afterwards holds the new pair too. -/
def RecordInvokeSkips : Prop :=
  ∀ (env : EdgeEnv) (its : List Item) (cache : EdgeCache) (t : Sig) (x : Edge),
    (Item.sig t x).Ok → (∀ i ∈ its, i.Ok) →
    let CacheOf := fun (its : List Item) (cache : EdgeCache) => ∀ k sigs, cache.lookup k = some sigs →
      ∀ t ∈ sigs, ∃ x, Item.sig t x ∈ its ∧ cacheKey env t x = k
    CacheOf its cache →
    ((recordInvokeEdge env cache t x).2 = false →
      ∃ t', invokesigEqual env t' t = true ∧ .sig t' x ∈ its) ∧
    CacheOf (its ++ [.sig t x]) (recordInvokeEdge env cache t x).1

theorem recordInvokeSkips_proven : RecordInvokeSkips := by
  intro env its cache t x hx hok CacheOf hc
  obtain ⟨h1, h2⟩ := record_spec env its cache t x hx (fun t x h => hok _ h) hc
  exact ⟨fun h => (h1 h).2, h2 _ (fun i hi => by simp [hi]) (by simp)⟩

def entries : List Entry := [
  { id := "compiler-edges-add-edges-records", juliaFile := "Compiler/src/stmtinfo.jl",
    juliaFns := ["add_edges_impl(::Vector{Any}, ::NoCallInfo)", "add_edges_impl(edges::Vector{Any}, info::MethodMatchInfo)", "_add_edges_impl(edges::Vector{Any}, info::MethodMatchInfo, mi_edge::Bool=false, seen::Union{Nothing,IdSet{UInt}}=nothing)", "add_edges_impl(edges::Vector{Any}, info::UnionSplitInfo)", "_add_edges_impl(edges::Vector{Any}, info::UnionSplitInfo, mi_edge::Bool=false)", "add_edges_impl(edges::Vector{Any}, info::MethodResultPure)", "add_edges_impl(edges::Vector{Any}, info::ApplyCallInfo)", "add_edges_impl(edges::Vector{Any}, info::UnionSplitApplyCallInfo)", "add_edges_impl(edges::Vector{Any}, info::InvokeCICallInfo)", "add_edges_impl(edges::Vector{Any}, info::InvokeCallInfo)", "_add_edges_impl(edges::Vector{Any}, info::InvokeCallInfo, mi_edge::Bool=false)", "add_edges_impl(edges::Vector{Any}, info::OpaqueClosureCallInfo)", "add_edges_impl(edges::Vector{Any}, info::OpaqueClosureCreateInfo)", "add_edges_impl(edges::Vector{Any}, info::ReturnTypeCallInfo)", "add_edges_impl(::Vector{Any}, ::FinalizerInfo)", "add_edges_impl(edges::Vector{Any}, info::ModifyOpInfo)", "add_edges_impl(edges::Vector{Any}, info::TaskCallInfo)", "add_edges_impl(edges::Vector{Any}, info::VirtualMethodMatchInfo)", "add_edges_impl(edges::Vector{Any}, info::GlobalAccessInfo)", "add_inference_proof!(edges::Vector{Any}, proof::CodeInstance, @nospecialize(paired_edge=nothing))", "add_inference_proof!(edges::Vector{Any}, proof::LocalInferenceProof, @nospecialize(paired_edge=nothing))", "add_result_proof!(edges::Vector{Any}, result::Union{Nothing,InferredCallResult}, @nospecialize(paired_edge=nothing))", "method_match_edge(info::MethodMatchInfo, i::Int, mi_edge::Bool)", "find_encoded_lookup(edges::Vector{Any}, info::MethodMatchInfo, encoded_nmatches::Int, mi_edge::Bool)", "add_method_match_proofs!(edges::Vector{Any}, info::MethodMatchInfo, mi_edge::Bool)", "has_missing_edge(edges::Vector{Any}, @nospecialize(atype))", "remove_possibly_ambiguous!(edges::Vector{Any}, i::Int)", "add_one_edge!(edges::Vector{Any}, edge::MethodInstance, possibly_ambiguous::Bool=false)", "add_one_edge!(edges::Vector{Any}, edge::CodeInstance, possibly_ambiguous::Bool=false)", "add_invoke_edge!(edges::Vector{Any}, @nospecialize(atype), edge::Union{MethodInstance,Method})", "add_invoke_edge!(edges::Vector{Any}, @nospecialize(atype), edge::CodeInstance)"],
    statement := "add_edges! on a CallInfo of any type gives a well-formed edge list that verify_method's walk reads back, keeps every earlier item (the target at most becomes more specific and a possibly-ambiguous marker at most goes away), and records everything the info needs: a lookup with its count, signature, targets and marker, a missing-method edge when the matches do not cover the signature, the invoke edges, the bindings, and the proof of every constant-propagation result.",
    source := "Compiler/src/stmtinfo.jl:309-361 (what the edges of a method lookup must encode), read back at Compiler/src/reinfer.jl:283-370",
    status := .proven, prop := ``AddEdgesRecords, thm := some ``addEdgesRecords_proven,
    notes := "Types are opaque with == and === as parameters. The list before the call may be any well-formed one. Recorded has one more case for invoke edges: a lookup of the same signature that found nothing takes the place of the signature. No caller makes it, since an invoke with that signature has a method." },
  { id := "compiler-edges-lookup-methods-listed", juliaFile := "Compiler/src/stmtinfo.jl",
    juliaFns := ["_add_edges_impl(edges::Vector{Any}, info::MethodMatchInfo, mi_edge::Bool=false, seen::Union{Nothing,IdSet{UInt}}=nothing)", "add_one_edge!(edges::Vector{Any}, edge::MethodInstance, possibly_ambiguous::Bool=false)", "add_one_edge!(edges::Vector{Any}, edge::CodeInstance, possibly_ambiguous::Bool=false)"],
    statement := "After a method lookup is recorded, the edge list names every method that the lookup returned.",
    source := "Compiler/src/stmtinfo.jl:309-361 (the encoded lookup lists its matches)",
    status := .proven, prop := ``LookupMethodsListed, thm := some ``lookupMethodsListed_proven,
    notes := "Assumes that the match's method instance, and the code instance inference put in its place, belong to the match's method." },
  { id := "compiler-edges-add-again", juliaFile := "Compiler/src/stmtinfo.jl",
    juliaFns := ["remove_possibly_ambiguous!(edges::Vector{Any}, i::Int)", "add_one_edge!(edges::Vector{Any}, edge::MethodInstance, possibly_ambiguous::Bool=false)", "add_one_edge!(edges::Vector{Any}, edge::CodeInstance, possibly_ambiguous::Bool=false)", "add_invoke_edge!(edges::Vector{Any}, @nospecialize(atype), edge::Union{MethodInstance,Method})", "add_invoke_edge!(edges::Vector{Any}, @nospecialize(atype), edge::CodeInstance)", "add_inlining_edge!(edges::Vector{Any}, edge::MethodInstance)", "add_inlining_edge!(edges::Vector{Any}, edge::CodeInstance)"],
    statement := "Adding the same dispatch, invoke or inlining edge a second time changes nothing.",
    source := "Compiler/src/stmtinfo.jl:371-414, 567-684 (each function returns when the edge is already there)",
    status := .proven, prop := ``AddEdgeAgain, thm := some ``addEdgeAgain_proven,
    notes := "For lists without a lookup that has no targets and without a marker before a Method. After such an empty lookup a dispatch edge can be there twice, which is harmless." },
  { id := "compiler-edges-decode-encode", juliaFile := "Compiler/src/stmtinfo.jl",
    juliaFns := ["_add_edges_impl(edges::Vector{Any}, info::MethodMatchInfo, mi_edge::Bool=false, seen::Union{Nothing,IdSet{UInt}}=nothing)", "add_one_edge!(edges::Vector{Any}, edge::MethodInstance, possibly_ambiguous::Bool=false)", "add_one_edge!(edges::Vector{Any}, edge::CodeInstance, possibly_ambiguous::Bool=false)"],
    statement := "Reading an edge list back with the steps of verify_method gives the items it was made of: none is lost or read as another one, and the possibly-ambiguous markers and the missing-method edges are the same.",
    source := "Compiler/src/stmtinfo.jl:309-361 with the walk at Compiler/src/reinfer.jl:283-356",
    status := .proven, prop := ``DecodeEncode, thm := some ``decodeEncode_proven,
    notes := "compiler-edges-walk-checks-items joins the encoding with the model of the real walk." },
  { id := "compiler-edges-walk-checks-items", juliaFile := "Compiler/src/reinfer.jl",
    juliaFns := ["verify_method(codeinst::CodeInstance, validation_world::UInt, workspace::VerifyMethodWorkspace)"],
    statement := "When the first stage of verify_method ends with a nonempty world range, it has checked every item that the edge list encodes: verify_call with the signature of the target for a dispatch edge, verify_call with the count, signature, targets and marker of a lookup group, verify_invokesig with the signature and method of an invoke edge, and the access range of a binding. The range of each check contains the result.",
    source := "Compiler/src/reinfer.jl:283-370 (verify every edge)",
    status := .proven, prop := ``WalkChecksItems, thm := some ``walkChecksItems_proven,
    notes := "Items are those of compiler-edges-add-edges-records without a proof or a Method on its own: materialize_inference_edges leaves no proof, and the walk throws on a Method that is on its own. A missing-method edge is skipped by the walk; the lookup group next to it is what gets checked. When the validation world is the require world the stage skips all edges." },
  { id := "compiler-edges-materialize-keeps", juliaFile := "Compiler/src/stmtinfo.jl",
    juliaFns := ["record_invoke_edge!(cache::EdgeCacheIdDict, @nospecialize(signature), @nospecialize(target))", "_materialize_inference_edges!(edges::Vector{Any}, source::Union{Vector{Any},SimpleVector}, seen_proofs::IdSet{LocalInferenceProof}, standalone::IdDict{Any,Bool}, invokes::EdgeCacheIdDict)", "materialize_inference_edges(source::Union{Vector{Any},SimpleVector})"],
    statement := "materialize_inference_edges gives a well-formed list without proofs that keeps every item of the source and of all proofs reached from it: lookup groups as they are, an invoke edge under an equal signature or as the method's own signature with the target present, and a dispatch edge either as it is or as a target of an unmarked lookup group.",
    source := "Compiler/src/stmtinfo.jl:93-177 (flattening the proofs must keep their edges)",
    status := .proven, prop := ``MaterializeKeeps, thm := some ``materializeKeeps_proven,
    notes := "A target in a lookup group is not enough to keep a dispatch edge; see compiler-edges-group-covers-wider-target. The case with a marker directly before a proof is excluded; nothing makes it." },
  { id := "compiler-edges-group-covers-wider-target", juliaFile := "Compiler/src/stmtinfo.jl",
    juliaFns := ["_materialize_inference_edges!(edges::Vector{Any}, source::Union{Vector{Any},SimpleVector}, seen_proofs::IdSet{LocalInferenceProof}, standalone::IdDict{Any,Bool}, invokes::EdgeCacheIdDict)"],
    statement := "After materialize_inference_edges, a dispatch edge of the source is still checked over the whole signature of its target.",
    source := "comment Compiler/src/stmtinfo.jl:120-122 (an identical standalone proof edge can be omitted)",
    status := .refuted, prop := ``MaterializeKeepsDispatch, thm := some ``materializeKeepsDispatch_refuted,
    issue := "none found (queries listed in bugs/compiler-edges-group-covers-wider-target.yaml)",
    notes := "Counterexample: a lookup group for a narrow signature, then a dispatch edge to its target, whose signature is wider. The dispatch edge is dropped. Reproduced with two packages: the cached caller returns the old result." },
  { id := "compiler-edges-record-invoke-skips", juliaFile := "Compiler/src/stmtinfo.jl",
    juliaFns := ["record_invoke_edge!(cache::EdgeCacheIdDict, @nospecialize(signature), @nospecialize(target))"],
    statement := "record_invoke_edge! returns false only when an edge with the same target and an equal signature was recorded before, and otherwise adds the edge to its cache.",
    source := "Compiler/src/stmtinfo.jl:66-84",
    status := .proven, prop := ``RecordInvokeSkips, thm := some ``recordInvokeSkips_proven },
  { id := "compiler-edges-compute-edges-seen", juliaFile := "Compiler/src/typeinfer.jl",
    juliaFns := ["compute_edges!(sv::InferenceState)"],
    statement := "compute_edges! gives the same edge list as add_edges! on one statement after another: the set of seen signature hashes only saves scans and loses no edge.",
    source := "Compiler/src/typeinfer.jl:1076-1101 with Compiler/src/stmtinfo.jl:309-361 (the seen set only skips the scan)",
    status := .proven, prop := ``ComputeEdgesSeen, thm := some ``computeEdgesSeen_proven,
    notes := "Assumes that == types have the same edge_sig_hash, and that a lookup that covers its signature has a match. The edges of the source itself (sv.src.edges), which are appended last, are not modelled." },
  { id := "compiler-edges-backedges-kept", juliaFile := "Compiler/src/typeinfer.jl",
    juliaFns := ["Base.iterate(it::ForwardToBackedgeIterator, i::Int = 1)"],
    statement := "Every backedge that ForwardToBackedgeIterator gives for an edge list is still given after add_edges!, with the same signature and the same method instance, binding or method table.",
    source := "Compiler/src/typeinfer.jl:936-991",
    status := .proven, prop := ``BackedgesKept, thm := some ``backedgesKept_proven }
]

end JuliaLean.Proofs.Compiler.src.stmtinfo
