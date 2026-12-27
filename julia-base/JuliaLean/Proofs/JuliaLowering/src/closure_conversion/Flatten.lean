import JuliaLean.Proofs.JuliaLowering.src.closure_conversion.Check

/-!
`flatten_blocks`, the last step of closure conversion, keeps what a program does.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.closure_conversion

open JuliaLean.JuliaLowering.scope

/-- The program with the bodies of its methods flattened. -/
def ProgT.flat (P : ProgT) : ProgT :=
  { P with methods := P.methods.map fun (k, m) => (k, { m with body := flattenBlocks m.body }) }

/-- When `r` ends, `g` ends in the same way from some fuel on. -/
def Rn (r : Res φ) (g : Nat → Res φ) : Prop := ∀ x, r = some x → Ev g (some x)

theorem Rn.same (r : Res φ) : Rn r fun _ => r := fun _ h => h ▸ .const _

theorem Rn.mat {r : Res φ} {g : Nat → Res φ} (F : Res φ → Res ψ) (F' : Nat → Res φ → Res ψ) (h : Rn r g)
    (hn : F none = none) (hs : ∀ x, Rn (F (some x)) fun n => F' n (some x)) : Rn (F r) fun n => F' n (g n) := by
  intro x hx
  cases r with
  | none => rw [hn] at hx; cases hx
  | some y => exact (h y rfl).bind (hs y x hx)

theorem Rn.bindV {r : Res φ} {g : Nat → Res φ} {k : Val → Sta φ → Res φ} {k' : Nat → Val → Sta φ → Res φ}
    (h : Rn r g) (hk : ∀ v s, Rn (k v s) fun n => k' n v s) : Rn (bindV r k) fun n => bindV (g n) (k' n) :=
  h.mat (fun r => JuliaLowering.scope.bindV r k) (fun n r => JuliaLowering.scope.bindV r (k' n)) rfl fun (o, s) => by
    cases o <;> first | exact hk _ s | exact .same _

theorem Rn.congr {r : Res φ} {g g' : Nat → Res φ} (h : Rn r g) (e : ∀ n, g' n = g n) : Rn r g' :=
  fun x hx => (h x hx).congr e

theorem finally_flat (o : Out) {r : Res φ} {g : Nat → Res φ} (h : Rn r g) :
    Rn (match r with | some (.val _, s) => some (o, s) | r => r) fun n =>
      match g n with | some (.val _, s) => some (o, s) | r => r :=
  h.mat (fun r => match r with | some (.val _, s) => some (o, s) | r => r)
    (fun _ r => match r with | some (.val _, s) => some (o, s) | r => r) rfl fun _ => .same _

theorem head_mk : (Syn.mk h a cs).head = h := rfl
theorem attr_mk : (Syn.mk h a cs).attr = a := rfl
theorem children_mk : (Syn.mk h a cs).children = cs := rfl

theorem flat_head : (flattenBlocks e).head = e.head := by
  obtain ⟨h, a, cs⟩ := e
  unfold flattenBlocks; split <;> rfl

theorem flat_attr : (flattenBlocks e).attr = e.attr := by
  obtain ⟨h, a, cs⟩ := e
  unfold flattenBlocks; split <;> rfl

theorem flat_node (h1 : h ≠ .block) (h2 : isQuoted (.mk h a cs) = false) :
    flattenBlocks (.mk h a cs) = .mk h a (cs.map flattenBlocks) := by
  have : ∀ cs, flattenBlocksL cs = cs.map flattenBlocks := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [flattenBlocksL, ih]; rfl
  rw [flattenBlocks, if_neg h1, h2, ← this]; rfl

theorem flat_core (e : flattenBlocks x = .mk .core a cs) : x = .mk .core a cs := by
  have h : x.head = .core := by rw [← flat_head, e]; rfl
  obtain ⟨_, a', cs'⟩ := x
  cases h
  have q : isQuoted (.mk .core a' cs') = true := rfl
  rwa [flattenBlocks, if_neg (by simp), if_pos q] at e

/-- The `nothing` for a block that ends in an empty block. -/
def extra (cs : List Syn) : List Syn :=
  match cs.getLast? with
  | some (.mk .block _ []) => [nothingL]
  | _ => []

theorem flat_block : flattenBlocks (.mk .block a cs) = .mk .block a (flattenInL cs ++ extra cs) := by
  rw [flattenBlocks, if_pos rfl]; rfl

theorem flattenIn_block : flattenIn (.mk .block a cs) = flattenInL cs ++ extra cs := by
  rw [flattenIn, if_pos rfl]; rfl

theorem flattenIn_node (h : e.head ≠ .block) : flattenIn e = [flattenBlocks e] := by
  obtain ⟨h', a, cs⟩ := e
  have h : h' ≠ .block := h
  rw [flattenIn, if_neg h, flattenBlocks, if_neg h]

theorem extra_cons (h : es ≠ []) : extra (e :: es) = extra es := by
  cases es with
  | nil => exact absurd rfl h
  | cons b bs => unfold extra; rw [List.getLast?_cons_cons]

mutual
theorem flattenIn_ne : (e : Syn) → flattenIn e = [] → ∃ a, e = .mk .block a []
  | .mk h a cs, q => by
    by_cases hb : h = .block
    · subst hb
      rw [flattenIn_block] at q
      cases cs with
      | nil => exact ⟨a, rfl⟩
      | cons c cs => exact absurd q (flattenInL_ne (c :: cs) (by simp))
    · rw [flattenIn_node (e := .mk h a cs) hb] at q; cases q
theorem flattenInL_ne : (cs : List Syn) → cs ≠ [] → flattenInL cs ++ extra cs ≠ []
  | [], h, _ => h rfl
  | [e], _, q => by
    simp only [flattenInL, List.append_nil, List.append_eq_nil_iff] at q
    obtain ⟨a, rfl⟩ := flattenIn_ne e q.1
    cases q.2
  | e :: c :: cs, _, q => by
    rw [extra_cons (by simp), flattenInL, List.append_assoc] at q
    exact flattenInL_ne (c :: cs) (by simp) (List.append_eq_nil_iff.1 q).2
end

/-! ### Statements -/

theorem seqV_append (ev : Syn → Sta φ → Res φ) : ∀ xs ys v s,
    seqV ev (xs ++ ys) v s = bindV (seqV ev xs v s) (seqV ev ys)
  | [], ys, v, s => rfl
  | [x], [], v, s => by
    show ev x s = bindV (ev x s) fun v s => some (.val v, s)
    cases ev x s with
    | none => rfl
    | some p => obtain ⟨o, s⟩ := p; cases o <;> rfl
  | [x], y :: ys, v, s => rfl
  | x :: x' :: xs, ys, v, s => by
    show bindV (ev x s) (seqV ev (x' :: xs ++ ys)) = bindV (bindV (ev x s) (seqV ev (x' :: xs))) (seqV ev ys)
    cases ev x s with
    | none => rfl
    | some p =>
      obtain ⟨o, s⟩ := p
      cases o with
      | val v => exact seqV_append ev (x' :: xs) ys v s
      | _ => rfl

theorem seqV_first (ev : Syn → Sta φ → Res φ) (h : es ≠ []) : seqV ev es v s = seqV ev es v' s := by
  match es, h with
  | [_], _ => rfl
  | _ :: _ :: _, _ => rfl

section
variable {ev : Syn → Sta φ → Res φ} {ev' : Nat → Syn → Sta φ → Res φ}

/-- `ev'` does for a flattened tree what `ev` does for the tree. -/
def FlatEv (ev : Syn → Sta φ → Res φ) (ev' : Nat → Syn → Sta φ → Res φ) : Prop :=
  ∀ e s, Rn (ev e s) fun k => ev' k (flattenBlocks e) s

/-- The same for the statements of a block, when the value of the block is used. -/
def FlatSeq (ev : Syn → Sta φ → Res φ) (ev' : Nat → Syn → Sta φ → Res φ) : Prop :=
  ∀ cs v s, Rn (seqV ev cs v s) fun k => seqV (ev' k) (flattenInL cs ++ extra cs) v s

theorem argsV_flat (H : FlatEv ev ev') {k : List Val → Sta φ → Res φ} {k' : Nat → List Val → Sta φ → Res φ}
    (hk : ∀ vs s, Rn (k vs s) fun n => k' n vs s) : ∀ es vs s,
    Rn (argsV ev es vs s k) fun n => argsV (ev' n) (es.map flattenBlocks) vs s (k' n)
  | [], _, _ => hk _ _
  | _ :: es, _, _ => (H _ _).bindV fun _ _ => argsV_flat H hk es _ _

theorem termsV_flat (H : FlatEv ev ev') : ∀ es s,
    Rn (termsV ev stop es s) fun n => termsV (ev' n) stop (es.map flattenBlocks) s
  | [], _ => .same _
  | [_], _ => H _ _
  | e :: e' :: es, _ => (H _ _).bindV fun v s => by
    cases v with
    | bool b =>
      dsimp only
      by_cases h : b = stop
      · simp only [h, if_true]; exact .same _
      · simp only [h, if_false]; exact termsV_flat H (e' :: es) s
    | _ => exact .same _

theorem condV_flat {y n : Sta φ → Res φ} {y' n' : Nat → Sta φ → Res φ} (hy : ∀ s, Rn (y s) fun k => y' k s)
    (hn : ∀ s, Rn (n s) fun k => n' k s) (v : Val) (s : Sta φ) : Rn (condV v s y n) fun k => condV v s (y' k) (n' k) := by
  match v with
  | .bool true => exact hy s
  | .bool false => exact hn s
  | .int _ | .str _ | .sym _ | .nothing | .fn _ | .ty _ | .box _ | .obj .. | .clo .. => exact .same _

/-- Every form apart from a block. -/
theorem control_flat {app : Val → List Val → Sta φ → Res φ} {app' : Nat → Val → List Val → Sta φ → Res φ}
    (H : FlatEv ev ev') (ha : ∀ f vs s, Rn (app f vs s) fun n => app' n f vs s) {h : JuliaLowering.scope.H} {a : Attr} {cs : List Syn} (hb : h ≠ .block)
    (hq : isQuoted (.mk h a cs) = false) (s : Sta φ) :
    Rn (JuliaLowering.scope.control ev app (.mk h a cs) s) fun n => JuliaLowering.scope.control (ev' n) (app' n) (.mk h a (cs.map flattenBlocks)) s := by
  have He : ∀ s, Rn (ev (.mk h a cs) s) fun n => ev' n (.mk h a (cs.map flattenBlocks)) s := by
    intro s; have := H (.mk h a cs) s; rwa [flat_node hb hq] at this
  unfold JuliaLowering.scope.control
  simp only [Syn.head, Syn.children] at *
  split
  · exact absurd rfl hb
  · exact argsV_flat H (fun vs s => by cases vs <;> first | exact ha _ _ _ | exact .same _) _ _ _
  · exact termsV_flat H _ _
  · exact termsV_flat H _ _
  · next el => 
    refine (H _ _).bindV fun v s => condV_flat (H _) (fun s => ?_) v s
    cases el with
    | nil => exact .same _
    | cons => exact H _ _
  · next el => 
    refine (H _ _).bindV fun v s => condV_flat (H _) (fun s => ?_) v s
    cases el with
    | nil => exact .same _
    | cons => exact H _ _
  · exact (H _ _).bindV fun v s => condV_flat (fun s => (H _ s).bindV fun _ s => He s) (fun s => .same _) v s
  · exact (H _ _).bindV fun _ s => (H _ s).bindV fun v s => condV_flat He (fun s => .same _) v s
  · next l body => 
    simp only [List.map_cons, List.map_nil, flat_attr]
    refine (H body s).mat (fun r => match r with
      | some (.brk l' v, s) => some (if l.attr.str = l' then .val v else .brk l' v, s)
      | r => r) (fun _ r => match r with
      | some (.brk l' v, s) => some (if l.attr.str = l' then .val v else .brk l' v, s)
      | r => r) rfl fun x => .same _
  · simp only [List.map_cons, List.map_nil, flat_attr]; exact .same _
  · simp only [List.map_cons, List.map_nil, flat_attr]; exact (H _ _).bindV fun _ _ => .same _
  · exact (H _ _).bindV fun _ _ => .same _
  · exact H _ _
  · next t c el => 
    refine (H t s).mat (fun r => match r, el with
      | some (.thr _, s), _ => ev c s
      | some (.val _, s), el :: _ => ev el s
      | r, _ => r) (fun n r => match r, el.map flattenBlocks with
      | some (.thr _, s), _ => ev' n (flattenBlocks c) s
      | some (.val _, s), el :: _ => ev' n el s
      | r, _ => r) (by cases el <;> rfl) fun (o, s) => ?_
    cases o <;> cases el <;> first | exact H _ _ | exact .same _
  · next t f => 
    refine (H t s).mat (fun r => match r with
      | some (.stuck, s) => some (.stuck, s)
      | some (.bad, s) => some (.bad, s)
      | some (o, s) => match ev f s with
        | some (.val _, s) => some (o, s)
        | r => r
      | none => none) (fun n r => match r with
      | some (.stuck, s) => some (.stuck, s)
      | some (.bad, s) => some (.bad, s)
      | some (o, s) => match ev' n (flattenBlocks f) s with
        | some (.val _, s) => some (o, s)
        | r => r
      | none => none) rfl fun (o, s) => ?_
    cases o <;> first
      | exact .same _
      | exact finally_flat _ (H f s)
  · refine Rn.congr (.same _) fun n => ?_
    split
    all_goals first | rfl | (exfalso; simp_all [List.map_eq_cons_iff]; done) | (exfalso; simp_all [List.map_eq_cons_iff]; grind)

theorem flatSeq (H : FlatEv ev ev') (Hb : ∀ a cs s, ev (.mk .block a cs) s = none ∨ ∃ ev₀, FlatSeq ev₀ ev' ∧
    ev (.mk .block a cs) s = seqV ev₀ cs .nothing s) (Hn : ∀ s, Ev (fun k => ev' k nothingL s) (some (.val .nothing, s))) :
    FlatSeq ev ev'
  | [], v, s => .same _
  | [e], v, s => by
    show Rn (ev e s) _
    by_cases h : e.head = .block
    · obtain ⟨_, a, cs⟩ := e
      cases h
      rcases Hb a cs s with q | ⟨ev₀, h, q⟩
      · intro x hx; rw [q] at hx; cases hx
      · rw [q]
        cases cs with
        | nil => intro x hx; cases hx; exact Hn s
        | cons c cs =>
          refine (h (c :: cs) .nothing s).congr fun n => ?_
          show seqV _ ((flattenIn _ ++ []) ++ []) _ _ = _
          rw [List.append_nil, List.append_nil, flattenIn_block]
          exact seqV_first _ (flattenInL_ne _ (by simp))
    · have x : extra [e] = [] := by
        obtain ⟨h', a, cs⟩ := e
        unfold extra
        split
        · next q => cases q; exact absurd rfl h
        · rfl
      refine (H e s).congr fun n => ?_
      rw [x, flattenInL, flattenInL, flattenIn_node h]; rfl
  | e :: c :: cs, v, s => by
    have ih := flatSeq H Hb Hn (c :: cs)
    show Rn (bindV (ev e s) fun v s => seqV ev (c :: cs) v s) _
    rw [extra_cons (by simp), flattenInL, List.append_assoc]
    simp only [seqV_append _ (flattenIn e)]
    by_cases h : e.head = .block
    · obtain ⟨_, a, cs'⟩ := e
      cases h
      rcases Hb a cs' s with q | ⟨ev₀, h, q⟩
      · intro x hx; rw [q] at hx; cases hx
      · rw [q, flattenIn_block]
        cases cs' with
        | nil =>
          refine (ih .nothing s).congr fun n => seqV_first _ (flattenInL_ne _ (by simp))
        | cons c' cs' =>
          refine Rn.congr ((h (c' :: cs') .nothing s).bindV fun v s => ih v s) fun n => ?_
          rw [seqV_first _ (flattenInL_ne _ (by simp))]
    · rw [flattenIn_node h]
      exact (H e s).bindV fun v s => ih v s

end

theorem pick_flat (ms : List (Nat × Meth)) (same : Nat → Bool) (n : Nat) :
    pick (ms.map fun (k, m) => (k, { m with body := flattenBlocks m.body })) same n =
      (pick ms same n).map fun m => { m with body := flattenBlocks m.body } := by
  unfold pick
  rw [List.filter_map, List.getLast?_map, Option.map_map, Option.map_map]
  rfl

theorem arities_flat (P : ProgT) : armsT (ProgT.flat P) = armsT P := by
  funext v
  cases v <;> try rfl
  show aritiesOf (P.methods.map _) _ = aritiesOf P.methods _
  unfold aritiesOf
  rw [List.filter_map, List.map_map]
  rfl

theorem returned_flat {r : Res φ} {g : Nat → Res φ} (h : Rn r g) (fr : ψ) :
    Rn (returned r fr) fun n => returned (g n) fr :=
  h.mat (fun r => returned r fr) (fun _ r => returned r fr) rfl fun _ => .same _

variable {P : ProgT} {ev : Syn → StT → Res (List (Nat × Val))} {ev' : Nat → Syn → StT → Res (List (Nat × Val))}

theorem callT_flat (H : FlatEv ev ev') (f : Val) (vs : List Val) (s : StT) :
    Rn (callT P ev f vs s) fun n => callT (ProgT.flat P) (ev' n) f vs s := by
  unfold callT
  split
  · next ty fs =>
    simp only [ProgT.flat, pick_flat]
    cases pick P.methods (fun x => decide (x = ty)) vs.length with
    | none => exact .same _
    | some m => exact returned_flat (H _ _) _
  · exact .same _

theorem callAuto_flat (H : FlatEv ev ev') (f : Val) (s : StT) :
    Rn (callAuto (armsT P) (callT P ev) f s) fun n => callAuto (armsT P) (callT (ProgT.flat P) (ev' n)) f s := by
  unfold callAuto
  dsimp only
  repeat' split
  all_goals first | exact .same _ | exact callT_flat H _ _ _

theorem callEach_flat (H : FlatEv ev ev') : ∀ (fs : List Val) (s : StT),
    Rn (callEach (armsT P) (callT P ev) fs s) fun n => callEach (armsT P) (callT (ProgT.flat P) (ev' n)) fs s
  | [], _ => .same _
  | _ :: fs, _ => (callAuto_flat H _ _).bindV fun _ _ => callEach_flat H fs _

theorem applyV_flat (H : FlatEv ev ev') (f : Val) (vs : List Val) (s : StT) :
    Rn (applyV (armsT P) (callT P ev) f vs s) fun n => applyV (armsT (ProgT.flat P)) (callT (ProgT.flat P) (ev' n)) f vs s := by
  rw [arities_flat]
  unfold applyV
  split
  · exact callAuto_flat H _ _
  · dsimp only
    split
    · exact callEach_flat H _ _
    · exact .same _
  · exact .same _
  · exact callT_flat H _ _ _

theorem stepT_flat (H : FlatEv ev ev') {h : JuliaLowering.scope.H} {a : Attr} {cs : List Syn} (hb : h ≠ .block) (s : StT) :
    Rn (stepT P ev (.mk h a cs) s) fun n => stepT (ProgT.flat P) (ev' n) (flattenBlocks (.mk h a cs)) s := by
  have app : ∀ f vs s, Rn (match primT P f vs s.w with
      | some (o, w) => some (o, { s with w })
      | none => applyV (armsT P) (callT P ev) f vs s) fun n => (match primT (ProgT.flat P) f vs s.w with
      | some (o, w) => some (o, { s with w })
      | none => applyV (armsT (ProgT.flat P)) (callT (ProgT.flat P) (ev' n)) f vs s) := by
    intro f vs s
    show Rn _ fun n => (match primT P f vs s.w with | some (o, w) => _ | none => _)
    cases primT P f vs s.w with
    | none => exact applyV_flat H f vs s
    | some p => exact .same _
  by_cases hq : isQuoted (.mk h a cs) = true
  · have e : flattenBlocks (.mk h a cs) = .mk h a cs := by rw [flattenBlocks, if_neg hb, if_pos hq]
    rw [e]
    unfold isQuoted at hq
    simp only [Syn.head] at hq
    split at hq <;> first | contradiction | exact .same _
  · have hq : isQuoted (.mk h a cs) = false := by simpa using hq
    rw [flat_node hb hq]
    unfold stepT
    simp only [head_mk, children_mk, attr_mk]
    split
    · exact .same _
    · simp only [List.map_cons, List.map_nil, flat_attr, flat_head]
      exact (H _ _).bindV fun _ _ => .same _
    · simp only [List.map_cons, List.map_nil, flat_attr]; exact .same _
    · simp only [List.map_cons, List.map_nil, flat_attr]; exact .same _
    · exact argsV_flat H (fun _ _ => .same _) _ _ _
    · exact .same _
    · exact .same _
    · refine Rn.congr (control_flat H app hb hq s) fun n => ?_
      clear app H hq
      split
      all_goals first
        | rfl
        | (exfalso; simp_all [List.map_eq_cons_iff]; done)
        | skip
      case h_2 =>
        rename_i q _ _ _ k _ _ _
        obtain ⟨x, l, rfl, -, q⟩ := List.map_eq_cons_iff.1 q
        obtain ⟨y, l, rfl, -, q⟩ := List.map_eq_cons_iff.1 q
        cases List.map_eq_nil_iff.1 q
        exact (k _ _ rfl rfl).elim
      case h_7 =>
        rename_i q _ _ _ _ _ _ k
        obtain ⟨x, l, rfl, e, -⟩ := List.map_eq_cons_iff.1 q
        exact (k _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl (by rw [flat_core e])).elim

theorem evalT_flat (P : ProgT) : ∀ n, FlatEv (evalT P n) (evalT (ProgT.flat P)) ∧ FlatSeq (evalT P n) (evalT (ProgT.flat P))
  | 0 => by
    have h : FlatEv (evalT P 0) (evalT (ProgT.flat P)) := fun _ _ _ h => by cases h
    exact ⟨h, flatSeq h (fun _ _ _ => .inl rfl) fun _ => .succ (.const _)⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := evalT_flat P n
    have h : FlatEv (evalT P (n + 1)) (evalT (ProgT.flat P)) := by
      rintro ⟨h, a, cs⟩ s x hx
      by_cases hb : h = .block
      · subst hb
        rw [flat_block]
        exact .succ (h2 cs .nothing s x hx)
      · exact .succ (stepT_flat h1 hb s x hx)
    exact ⟨h, flatSeq h (fun _ cs s => .inr ⟨_, h2, rfl⟩) fun _ => .succ (.const _)⟩

/-- `flatten_blocks` keeps the run of a program. -/
theorem convRun_flat {out out' : Syn} (hm : (ProgT.of cs out').methods = (ProgT.flat (ProgT.of cs out)).methods)
    (hb : arg out' 3 = flattenBlocks (arg out 3)) (h : convRun n cs out oracle = some r) :
    ∃ n', convRun n' cs out' oracle = some r := by
  have hP : ProgT.of cs out' = ProgT.flat (ProgT.of cs out) := by
    show ProgT.mk _ _ _ = ProgT.mk _ _ _
    congr 1
  unfold convRun at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  have H := (evalT_flat (ProgT.of cs out) n).1
  obtain ⟨m, hm⟩ := ((H _ _).bindV fun f s => (applyV_flat H f [] s).bindV fun v s =>
    (applyV_flat H (.fn "callall") [] s).bindV fun _ s => .same _) x hx
  refine ⟨m, ?_⟩
  unfold convRun
  dsimp only
  rw [hP, hb]
  have e : mainRes (evalT (ProgT.flat (ProgT.of cs out)) m) (applyV (armsT (ProgT.flat (ProgT.of cs out)))
      (callT (ProgT.flat (ProgT.of cs out)) (evalT (ProgT.flat (ProgT.of cs out)) m))) (flattenBlocks (arg out 3))
      { fr := [], w := { oracle } } = some x := hm m (Nat.le_refl _)
  rw [e]
  rfl

deriving instance DecidableEq for Meth

/-- Does the proof cover the program `ex` and what the pass made from it? `raw` is the output before
`flatten_blocks`. -/
def covered (st : St) (ex : Syn) (cs : CSt) (raw : Syn) : Bool :=
  accepted st (prepS ex) cs (prepT raw) && (prepS ex).children.length = 4 &&
    (prepT (flattenBlocks raw)).children.length = 4 &&
    arg (prepT (flattenBlocks raw)) 3 = flattenBlocks (arg (prepT raw) 3) &&
    (ProgT.of cs (prepT (flattenBlocks raw))).methods = (ProgT.flat (ProgT.of cs (prepT raw))).methods

theorem four {l : List Syn} (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

theorem covered_runs (h : covered st ex cs raw = true) (hr : refRun fuel st (prepS ex) oracle = some (o, r))
    (hg : Good o = true) :
    runS fuel st ex oracle = some r ∧ ∃ fuel', runT fuel' cs (flattenBlocks raw) oracle = some r := by
  simp only [covered, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨_, _, _, _, h2⟩ := four h2
  obtain ⟨_, _, _, _, h3⟩ := four h3
  refine ⟨by rw [runS_eq h2, hr]; rfl, ?_⟩
  obtain ⟨k, hk⟩ := accepted_runs h1 hr hg
  obtain ⟨n, hn⟩ := convRun_flat h5 h4 hk
  exact ⟨n, by rw [runT_eq h3, hn]⟩

end JuliaLean.Proofs.JuliaLowering.src.closure_conversion
