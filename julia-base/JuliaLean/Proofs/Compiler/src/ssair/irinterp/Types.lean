import JuliaLean.Proofs.Compiler.src.ssair.irinterp.Steps

/-! Semi-concrete evaluation only makes types narrower, if abstract interpretation is monotone. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.irinterp

open JuliaLean.Compiler.Optimize hiding Stmt
open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR JuliaLean.Compiler.ssair.irinterp
open JuliaLean.Proofs.Compiler.src.inferencestate

/-- Each type of the first list is no wider than the one in the second list. -/
inductive AllLe (I : Interp) : List Ty → List Ty → Prop
  | nil : AllLe I [] []
  | cons {t t' ts ts'} : I.le t t' = true → AllLe I ts ts' → AllLe I (t :: ts) (t' :: ts')

/-- Abstract interpretation is monotone: narrower operands give a narrower type. -/
structure Monotone (I : Interp) : Prop where
  refl : ∀ t, I.le t t = true
  trans : ∀ a b c, I.le a b = true → I.le b c = true → I.le a c = true
  bottom : ∀ t, I.le .bottom t = true
  upper : ∀ a b, I.le a (I.tmerge a b) = true
  tmerge : ∀ a a' b b', I.le a a' = true → I.le b b' = true → I.le (I.tmerge a b) (I.tmerge a' b') = true
  tmeet : ∀ a a' t, I.le a a' = true → I.le (I.tmeet a t) (I.tmeet a' t) = true
  call : ∀ f tys tys' rt' fl', AllLe I tys tys' → I.call f tys' = .ok (rt', fl') →
    ∃ rt fl, I.call f tys = .ok (rt, fl) ∧ I.le rt rt' = true

/-- Statement `st` can be interpreted in `ir`, with a type no wider than `ty` if it has one. -/
def FitsIn (I : Interp) (ir : IRCode) (st : Stmt) (ty : Ty) : Prop :=
  ∃ o, evalStmt I ir st = .ok o ∧ ∀ rt, o = some rt → I.le rt ty = true

/-- Every statement can be interpreted, and the interpreter gives it no wider type than it has. -/
def Inferred (I : Interp) (ir : IRCode) : Prop :=
  ∀ idx inst, at? ir.stmts idx = some inst → FitsIn I ir inst.stmt inst.ty

/-- For a monotone interpreter, IR whose types it could have given, and argument types that are no
wider than those of the IR, the type of every statement only gets narrower, and the types of the
result are again types that the interpreter could have given. -/
def TypesNarrow : Prop :=
  ∀ (I : Interp) (fuel : Nat) (ir : IRCode) (given : Array Ty) (r : Result), Monotone I → Inferred I ir →
    given.size = ir.argtypes.size →
    (∀ n t t', at? given n = some t → at? ir.argtypes n = some t' → I.le t t' = true) →
    run I fuel ir given = .ok r →
    Inferred I r.sv.ir ∧ ∀ idx old, at? ir.stmts idx = some old →
      ∃ new, at? r.sv.ir.stmts idx = some new ∧ I.le new.ty old.ty = true

/-- The types of `ir` are no wider than those of `ir'`. -/
structure Narrower (I : Interp) (ir ir' : IRCode) : Prop where
  pending : ir.newNodes = #[]
  pending' : ir'.newNodes = #[]
  size : ir.stmts.size = ir'.stmts.size
  insts : ∀ j a b, instAt ir j = some a → instAt ir' j = some b → I.le a.ty b.ty = true
  argsize : ir.argtypes.size = ir'.argtypes.size
  args : ∀ n a b, at? ir.argtypes n = some a → at? ir'.argtypes n = some b → I.le a b = true

section
variable {I : Interp} {ir ir' : IRCode}

theorem Narrower.argextype (L : Monotone I) (N : Narrower I ir ir') {v : Opnd} {t' : Ty}
    (h : ir'.argextype v = .ok t') : ∃ t, ir.argextype v = .ok t ∧ I.le t t' = true := by
  cases v with
  | ssa id =>
    simp only [IRCode.argextype] at h
    obtain ⟨b, h1, h2⟩ := bok.mp h
    cases pok.mp h2
    have h3 := get_ok N.pending' h1
    obtain ⟨a, h4⟩ := at?_of_range (a := ir.stmts) (i := id) (by rw [N.size]; exact at?_range h3)
    exact ⟨a.ty, by simp only [IRCode.argextype, get_of N.pending h4]; rfl, N.insts id a b h4 h3⟩
  | arg n =>
    simp only [IRCode.argextype] at h ⊢
    split at h
    · rename_i hn
      obtain ⟨a, h4⟩ := at?_of_range (a := ir.argtypes) (i := n) (by rw [N.argsize]; exact hn)
      rw [ite_eq_left (by rw [N.argsize]; exact hn), aget_some h4]
      exact ⟨a, rfl, N.args n a t' h4 (aget_iff.mp h)⟩
    · exact (nok h).elim
  | lit v => cases pok.mp h; exact ⟨_, rfl, L.refl _⟩
  | old id => exact (nok h).elim
  | new id => exact (nok h).elim

theorem Narrower.mapM (L : Monotone I) (N : Narrower I ir ir') : ∀ {args : List Opnd} {tys' : List Ty},
    args.mapM ir'.argextype = .ok tys' → ∃ tys, args.mapM ir.argextype = .ok tys ∧ AllLe I tys tys'
  | [], tys', h => by
    simp only [List.mapM_nil] at h; cases pok.mp h
    exact ⟨[], rfl, .nil⟩
  | v :: vs, tys', h => by
    simp only [List.mapM_cons] at h
    obtain ⟨t', h1, h⟩ := bok.mp h
    obtain ⟨ts', h2, h⟩ := bok.mp h
    cases pok.mp h
    obtain ⟨t, h3, h4⟩ := N.argextype L h1
    obtain ⟨ts, h5, h6⟩ := N.mapM L h2
    exact ⟨t :: ts, by simp only [List.mapM_cons, h3, h5, bind, Except.bind]; rfl, .cons h4 h6⟩

theorem Narrower.evalPhi (L : Monotone I) (N : Narrower I ir ir') : ∀ (vs : List (Option Opnd)) (a a' rt' : Ty),
    I.le a a' = true → evalPhi I ir' a' vs = .ok rt' → ∃ rt, evalPhi I ir a vs = .ok rt ∧ I.le rt rt' = true
  | [], a, a', rt', hl, h => by cases pok.mp h; exact ⟨a, rfl, hl⟩
  | none :: vs, a, a', rt', hl, h => N.evalPhi L vs a a' rt' hl h
  | some v :: vs, a, a', rt', hl, h => by
    simp only [irinterp.evalPhi] at h
    obtain ⟨t', h1, h⟩ := bok.mp h
    obtain ⟨t, h2, h3⟩ := N.argextype L h1
    obtain ⟨rt, h4, h5⟩ := N.evalPhi L vs _ _ rt' (L.tmerge _ _ _ _ hl h3) h
    exact ⟨rt, by simp only [irinterp.evalPhi, h2, bind, Except.bind]; exact h4, h5⟩

/-- Operands with narrower types give a narrower type. -/
theorem Narrower.fits (L : Monotone I) (N : Narrower I ir ir') {st : Stmt} {ty : Ty}
    (h : FitsIn I ir' st ty) : FitsIn I ir st ty := by
  obtain ⟨o, h, hl⟩ := h
  have some_ : ∀ {rt rt'}, evalStmt I ir st = .ok (some rt) → I.le rt rt' = true → o = some rt' →
      FitsIn I ir st ty := fun h1 h2 h3 => ⟨_, h1, fun _ e => by cases e; exact L.trans _ _ _ h2 (hl _ h3)⟩
  unfold evalStmt at h
  split at h
  · obtain ⟨tys', h1, h⟩ := bok.mp h
    obtain ⟨⟨t, fl⟩, h2, h⟩ := bok.mp h
    obtain ⟨tys, h3, h4⟩ := N.mapM L h1
    obtain ⟨rt, fl', h5, h6⟩ := L.call _ _ _ _ _ h4 h2
    exact some_ (by simp only [evalStmt, h3, h5, bind, Except.bind]; rfl) h6 (pok.mp h).symm
  · obtain ⟨t, h1, h⟩ := mok.mp h
    obtain ⟨rt, h2, h3⟩ := N.evalPhi L _ _ _ _ (L.refl _) h1
    exact some_ (by simp only [evalStmt, h2]; rfl) h3 h.symm
  · obtain ⟨t, h1, h⟩ := mok.mp h
    obtain ⟨rt, h2, h3⟩ := N.argextype L h1
    exact some_ (by simp only [evalStmt, h2]; rfl) h3 h.symm
  · obtain ⟨t, h1, h⟩ := bok.mp h
    obtain ⟨rt, h2, h3⟩ := N.argextype L h1
    exact some_ (by simp only [evalStmt, h2, bind, Except.bind]; rfl) (L.tmeet _ _ _ h3) (pok.mp h).symm
  · split at h
    · rename_i hn
      cases pok.mp h
      exact ⟨none, by simp only [evalStmt, hn]; rfl, by simp⟩
    · rename_i hn
      obtain ⟨t, h1, h⟩ := mok.mp h
      obtain ⟨rt, h2, h3⟩ := N.argextype L h1
      exact some_ (by simp only [evalStmt, hn, h2]; rfl) h3 h.symm
  · cases pok.mp h
    refine ⟨none, ?_, by simp⟩
    unfold evalStmt; split <;> first | rfl | (exfalso; simp_all; done)

/-- A φ-node with fewer values has a narrower type. -/
theorem evalPhi_erase (L : Monotone I) : ∀ (vs : List (Option Opnd)) (k : Nat) (a a' rt' : Ty),
    I.le a a' = true → evalPhi I ir a' vs = .ok rt' →
    ∃ rt, evalPhi I ir a (vs.eraseIdx k) = .ok rt ∧ I.le rt rt' = true := by
  have mono : ∀ (vs : List (Option Opnd)) (a a' rt' : Ty), I.le a a' = true →
      evalPhi I ir a' vs = .ok rt' → ∃ rt, evalPhi I ir a vs = .ok rt ∧ I.le rt rt' = true := by
    intro vs
    induction vs with
    | nil => intro a a' rt' hl h; cases pok.mp h; exact ⟨a, rfl, hl⟩
    | cons v vs ih =>
      intro a a' rt' hl h
      cases v with
      | none => exact ih a a' rt' hl h
      | some v =>
        simp only [evalPhi] at h ⊢
        obtain ⟨t, h1, h⟩ := bok.mp h
        rw [h1]
        exact ih _ _ _ (L.tmerge _ _ _ _ hl (L.refl _)) h
  intro vs
  induction vs with
  | nil => intro k a a' rt' hl h; rw [List.eraseIdx_nil]; exact mono [] a a' rt' hl h
  | cons v vs ih =>
    intro k a a' rt' hl h
    cases k with
    | zero =>
      rw [List.eraseIdx_cons_zero]
      cases v with
      | none => exact mono vs a a' rt' hl h
      | some v =>
        simp only [evalPhi] at h
        obtain ⟨t', h2, h⟩ := bok.mp h
        exact mono vs a _ rt' (L.trans _ _ _ hl (L.upper _ _)) h
    | succ k =>
      rw [List.eraseIdx_cons_succ]
      cases v with
      | none => exact ih k a a' rt' hl h
      | some v =>
        simp only [evalPhi] at h ⊢
        obtain ⟨t, h1, h⟩ := bok.mp h
        rw [h1]
        exact ih k _ _ _ (L.tmerge _ _ _ _ hl (L.refl _)) h

/-- One edit of a statement whose type the interpreter could have given. -/
theorem Edit.narrower (L : Monotone I) {M : Int → Prop} {idx : Int} {old new : Inst}
    (e : Edit I M ir idx old new) (C : FitsIn I ir old.stmt old.ty) :
    I.le new.ty old.ty = true ∧ FitsIn I ir new.stmt new.ty := by
  have quiet : ∀ {st : Stmt} {ty : Ty}, evalStmt I ir st = .ok none → FitsIn I ir st ty :=
    fun h => ⟨none, h, by simp⟩
  cases e with
  | effects | visited | branch => exact ⟨L.refl _, C⟩
  | type h1 =>
    obtain ⟨o, h2, h3⟩ := C
    rw [h1] at h2; cases h2
    exact ⟨h3 _ rfl, _, h1, fun rt e => by cases e; exact L.refl _⟩
  | undef h1 => exact ⟨L.bottom _, quiet (by simp only [h1]; rfl)⟩
  | @const v h0 h1 h2 =>
    refine ⟨L.refl _, ?_⟩
    by_cases hn : (Stmt.val (.lit v)).isNothing = true
    · exact quiet (by simp only [evalStmt, hn]; rfl)
    · exact ⟨some (.const v), by simp only [evalStmt, hn]; rfl,
        fun rt e => by cases e; show I.le _ old.ty = true; rw [h2]; exact L.refl _⟩
  | drop | branchTrue | branchFalse | stop => exact ⟨L.refl _, quiet rfl⟩
  | @edge es vs k h1 =>
    refine ⟨L.refl _, ?_⟩
    obtain ⟨o, h2, h3⟩ := C
    rw [h1] at h2
    obtain ⟨t, h4, h5⟩ := mok.mp h2
    obtain ⟨rt, h6, h7⟩ := evalPhi_erase L vs k _ _ _ (L.refl _) h4
    exact ⟨some rt, by simp only [evalStmt, h6]; rfl,
      fun _ e => by cases e; exact L.trans _ _ _ h7 (h3 _ h5.symm)⟩

theorem Step.narrower (L : Monotone I) {M : Int → Prop} (hp : ir.newNodes = #[]) (s : Step I M ir ir')
    (C : Inferred I ir) : Narrower I ir' ir ∧ Inferred I ir' := by
  cases s with
  | @edit idx old new ho e S =>
    obtain ⟨h1, h2⟩ := e.narrower L (C idx old ho)
    have N : Narrower I ir' ir := by
      refine ⟨S.pending, hp, S.size, fun j a b h h' => ?_, by rw [S.argtypes], fun n a b h h' => ?_⟩
      · rw [S.stmts] at h
        split at h
        · rename_i hj; subst hj
          cases h; rw [ho] at h'; cases h'; exact h1
        · rw [h] at h'; cases h'; exact L.refl _
      · rw [S.argtypes, h'] at h; cases h; exact L.refl _
    refine ⟨N, fun j inst h => N.fits L ?_⟩
    have h : instAt ir' j = some inst := h
    rw [S.stmts] at h
    split at h
    · cases h; exact h2
    · exact C j inst h
  | @kill bb b hb hr hk =>
    obtain ⟨b', hb', h1, -⟩ := killBlock_ok hp hk
    rw [hb] at hb'; cases hb'
    obtain ⟨g1, g2, g3, g4, g5⟩ := h1 hr
    have N : Narrower I ir' ir := by
      refine ⟨g1, hp, g4, fun j a c h h' => ?_, by rw [g3], fun n a c h h' => ?_⟩
      · rw [g5, h'] at h
        split at h
        · cases h; exact L.bottom _
        · cases h; exact L.refl _
      · rw [g3, h'] at h; cases h; exact L.refl _
    refine ⟨N, fun j inst h => N.fits L ?_⟩
    have h : instAt ir' j = some inst := h
    rw [g5] at h
    split at h
    · obtain ⟨old, -, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [killed]
      split <;> exact ⟨none, rfl, by simp⟩
    · exact C j inst h
  | @cfg blocks h =>
    subst h
    have N : Narrower I { ir with cfg := withBlocks ir.cfg blocks } ir :=
      ⟨hp, hp, rfl, fun j a b h h' => by
        have : instAt ir j = some a := h
        rw [this] at h'; cases h'; exact L.refl _, rfl, fun n a b h h' => by
        have : at? ir.argtypes n = some a := h
        rw [this] at h'; cases h'; exact L.refl _⟩
    exact ⟨N, fun j inst h => N.fits L (C j inst h)⟩

theorem Steps.narrower (L : Monotone I) {M : Int → Prop} (hp : ir.newNodes = #[]) (S : Steps I M ir ir')
    (C : Inferred I ir) : Inferred I ir' ∧ ∀ idx old, instAt ir idx = some old →
      ∃ new, instAt ir' idx = some new ∧ I.le new.ty old.ty = true := by
  induction S with
  | refl => exact ⟨C, fun idx old h => ⟨old, h, L.refl _⟩⟩
  | @tail b c S s ih =>
    obtain ⟨C1, h1⟩ := ih
    obtain ⟨N, C2⟩ := s.narrower L (S.pending hp) C1
    refine ⟨C2, fun idx old h => ?_⟩
    obtain ⟨mid, h2, h3⟩ := h1 idx old h
    obtain ⟨new, h4⟩ := at?_of_range (a := c.stmts) (i := idx) (by rw [N.size]; exact at?_range h2)
    exact ⟨new, h4, L.trans _ _ _ (N.insts idx new mid h4 h2) h3⟩
end

/-- A small monotone interpreter. It gives `Any` for every call that can run, so constants come from
arguments, φ-nodes and `PiNode`s. -/
def flatInterp : Interp where
  call _ tys := pure (if tys.contains .bottom then .bottom else .any, 0)
  isCall _ := true
  tmerge a b := if a == .bottom then b else if b == .bottom || a == b then a else .any
  le a b := a == .bottom || b == .any || a == b
  tmeet a _ := a

/-- The assumption of `TypesNarrow` is not empty. -/
theorem flatInterp_monotone : Monotone flatInterp := by
  have le_iff : ∀ a b, flatInterp.le a b = true ↔ a = .bottom ∨ b = .any ∨ a = b := by
    intro a b; simp [flatInterp, or_assoc]
  have m_eq : ∀ a b, flatInterp.tmerge a b =
      if a = .bottom then b else if b = .bottom ∨ a = b then a else .any := by
    intro a b; simp [flatInterp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; rw [le_iff]; simp
  · intro a b c; simp only [le_iff]; rintro (h | h | h) (h' | h' | h') <;> simp_all
  · intro t; rw [le_iff]; simp
  · intro a b; rw [le_iff, m_eq]; grind
  · intro a a' b b'; simp only [le_iff, m_eq]; grind
  · intro a a' t h; exact h
  · intro f tys tys' rt' fl' h h'
    refine ⟨_, _, rfl, ?_⟩
    cases pok.mp h'
    have hb : tys'.contains .bottom = true → tys.contains .bottom = true := by
      clear h'
      induction h with
      | nil => exact id
      | @cons t t' ts ts' h1 _ ih =>
        rw [le_iff] at h1
        simp only [List.contains_iff_mem, List.mem_cons] at ih ⊢
        grind
    rw [le_iff]
    grind

theorem typesNarrow : TypesNarrow := by
  intro I fuel ir given r L C hs ha h
  obtain ⟨hp, S, -, -⟩ := run_steps h
  have N : Narrower I { ir with argtypes := given } ir :=
    ⟨hp, hp, rfl, fun j a b h h' => by
      have : instAt ir j = some a := h
      rw [this] at h'; cases h'; exact L.refl _, hs, ha⟩
  exact Steps.narrower (ir := { ir with argtypes := given }) L hp S fun idx inst h => N.fits L (C idx inst h)

end JuliaLean.Proofs.Compiler.src.ssair.irinterp
