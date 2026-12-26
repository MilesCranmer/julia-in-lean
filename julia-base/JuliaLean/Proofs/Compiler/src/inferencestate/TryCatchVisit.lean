import JuliaLean.Proofs.Compiler.src.inferencestate.TryCatchWalk

/-! One pass of the second loop of `ComputeTryCatch` keeps the invariant, and fails only on code
that is not well-formed. -/

namespace JuliaLean.Proofs.Compiler.src.inferencestate

open JuliaLean.Compiler.ssair JuliaLean.Compiler.inferencestate

/-- `pc` is in block `bb`. -/
def InBlock (bbs : Option (Array TCBlock)) (bb pc : Int) : Prop :=
  ∀ bs, bbs = some bs → ∃ B, at? bs bb = some B ∧ B.first ≤ pc ∧ pc ≤ B.last

/-- The stack `ip` holds the statements `P`, each as its jump target. -/
def Waits (bbs : Option (Array TCBlock)) (ip P : List Int) : Prop :=
  ip.map (startOf bbs) = P.map some

def isGoto : TCStmt → Bool
  | .goto _ => true
  | _ => false

/-- Control flow goes on from `pc`. -/
def Flows (bbs : Option (Array TCBlock)) (pc : Int) (stmt : TCStmt) : Prop :=
  isGoto stmt = true ∨ ¬ Stops bbs pc

/-- The second half of `visit`. -/
def finish (code : Array TCStmt) (bbs : Option (Array TCBlock)) (pc : Int) (stmt : TCStmt) :
    Option (Walk × Int × Int × (Int × Int)) → Walk → JM (Walk × Option (Int × Int))
  | none, w => return (w, none)
  | some (w, next, bb, cur), _ => do
    match ← blockEnd bbs pc bb stmt with
    | none => return (w, none)
    | some bb =>
      if next > code.size then return (w, none)
      if ← aget w.reached next then
        if (← aget w.handlerAt next) != cur then throw "julia:AssertionError"
        return (w, none)
      let w := { w with
        handlerAt := ← aset w.handlerAt next cur, reached := ← aset w.reached next true }
      return (w, some (next, bb))

theorem visit_eq (code : Array TCStmt) (bbs : Option (Array TCBlock)) (hs : Array Int)
    (pc bb : Int) (w : Walk) :
    visit code bbs hs pc bb w = (do
      let cur ← aget w.handlerAt pc
      let stmt ← aget code pc
      let r ← transfer code bbs hs pc bb cur w stmt
      finish code bbs pc stmt r w) := by
  unfold visit
  congr 1; funext cur
  congr 1; funext stmt
  congr 1; funext r
  cases r with
  | none => rfl
  | some r => rfl

section
variable {code : Array TCStmt} {bbs : Option (Array TCBlock)} {hs : Array Int}
  {hat₀ : Array (Int × Int)} {w : Walk} {P : List Int}

/-- What a pass of the inner loop leaves. -/
def Post (code : Array TCStmt) (bbs : Option (Array TCBlock)) (hs : Array Int)
    (hat₀ : Array (Int × Int)) : JM (Walk × Option (Int × Int)) → Prop
  | .ok (w', none) => ∃ P', Inv code bbs hs hat₀ w' none P' ∧ Waits bbs w'.ip P'
  | .ok (w', some (pc', bb')) => ∃ P', Inv code bbs hs hat₀ w' none (pc' :: P') ∧
      Waits bbs w'.ip P' ∧ InBlock bbs bb' pc'
  | .error _ => ¬ WellFormed code bbs

/-- What `transfer` leaves. -/
structure Moved (code : Array TCStmt) (bbs : Option (Array TCBlock)) (hs : Array Int)
    (hat₀ : Array (Int × Int)) (pc : Int) (stmt : TCStmt) (w₁ : Walk) (next bb₁ : Int)
    (cur₁ : Int × Int) (P₁ : List Int) : Prop where
  inv : Inv code bbs hs hat₀ w₁ (some pc) P₁
  waits : Waits bbs w₁.ip P₁
  block : (isGoto stmt = true ∧
      ∀ bs, bbs = some bs → ∃ B, at? bs bb₁ = some B ∧ B.first = next) ∨
    (isGoto stmt = false ∧ next = pc + 1 ∧ InBlock bbs bb₁ pc)
  good₁ : GoodId hs w₁ P₁ cur₁.1
  good₂ : GoodId hs w₁ P₁ cur₁.2
  done : ∀ w₂, Ext w₁ w₂ → (next ≤ code.size → Flows bbs pc stmt → Val w₂ next cur₁) →
    Done code bbs hs w₂ pc
  wit : Flows bbs pc stmt → Witness code bbs hs w₁ next cur₁
  pos : WellFormed code bbs → 1 ≤ next

/-- `blockEnd` says whether control flow goes on, and into which block. -/
theorem blockEnd_spec (hbs : BlocksOK code.size bbs) {pc next bb₁ : Int} {stmt : TCStmt}
    (h : (isGoto stmt = true ∧
        ∀ bs, bbs = some bs → ∃ B, at? bs bb₁ = some B ∧ B.first = next) ∨
      (isGoto stmt = false ∧ next = pc + 1 ∧ InBlock bbs bb₁ pc)) :
    match blockEnd bbs pc bb₁ stmt with
    | .ok none => ¬ Flows bbs pc stmt
    | .ok (some bb') => Flows bbs pc stmt ∧ (next ≤ code.size → InBlock bbs bb' next)
    | .error _ => False := by
  cases bbs with
  | none =>
    refine ⟨.inr ?_, fun _ bs h => by cases h⟩
    rintro ⟨bs, _, _, h, _⟩; cases h
  | some bs =>
    obtain ⟨-, h2, h3, h4⟩ := hbs
    rcases h with ⟨hg, h⟩ | ⟨hg, rfl, h⟩
    · obtain ⟨B, hB, hf⟩ := h bs rfl
      have hs' : ∃ l, stmt = .goto l := by cases stmt <;> simp [isGoto] at hg ⊢
      obtain ⟨l, rfl⟩ := hs'
      simp only [blockEnd, aget_some hB, bind, Except.bind, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ite_false, pure, Except.pure]
      refine ⟨.inl rfl, fun _ bs' h => ?_⟩
      cases h
      have := (h2 _ _ hB).2.1
      exact ⟨B, hB, by omega, by omega⟩
    · obtain ⟨B, hB, hf, hl⟩ := h bs rfl
      have hbe : blockEnd (some bs) pc bb₁ stmt = if pc = B.last then
          (if B.noSuccs = true then .ok none else .ok (some (bb₁ + 1))) else .ok (some bb₁) := by
        cases stmt <;> first
          | (simp [isGoto] at hg; done)
          | simp only [blockEnd, aget_some hB, bind, Except.bind, Bool.not_false, Bool.and_true,
              pure, Except.pure, beq_iff_eq]
      have hnot : ¬ (pc = B.last ∧ B.noSuccs = true) → ¬ Stops (some bs) pc := by
        rintro hn ⟨bs', b', B', he, hb', hl', hns⟩
        cases he
        have hr := h2 _ _ hb'
        have := h4 _ _ _ _ pc hB hb' hf hl (by omega) (by omega)
        subst this
        rw [hB] at hb'; cases hb'
        exact hn ⟨hl'.symm, hns⟩
      rw [hbe]
      by_cases hp : pc = B.last
      · rw [ite_eq_left hp]
        cases hns : B.noSuccs
        · simp only [Bool.false_eq_true, ite_false]
          refine ⟨.inr (hnot (by simp [hns])), fun hn bs' h => ?_⟩
          cases h
          obtain ⟨B', hB', hf'⟩ := h3 _ _ hB (by omega)
          have := (h2 _ _ hB').2.1
          exact ⟨B', hB', by omega, by omega⟩
        · simp only [ite_true]
          rintro (h | h)
          · rw [hg] at h; cases h
          · exact h ⟨bs, _, B, rfl, hB, hp.symm, hns⟩
      · rw [ite_eq_right hp]
        refine ⟨.inr (hnot fun h => hp h.1), fun hn bs' h => ?_⟩
        cases h
        exact ⟨B, hB, by omega, by omega⟩

theorem finish_spec (hinj : ∀ i j k, at? hs i = some k → at? hs j = some k → i = j)
    (hbs : BlocksOK code.size bbs) {pc : Int} {stmt : TCStmt} {w₁ : Walk} {next bb₁ : Int}
    {cur₁ : Int × Int} {P₁ : List Int} (w : Walk)
    (M : Moved code bbs hs hat₀ pc stmt w₁ next bb₁ cur₁ P₁) :
    Post code bbs hs hat₀ (finish code bbs pc stmt (some (w₁, next, bb₁, cur₁)) w) := by
  have hb := blockEnd_spec hbs M.block
  simp only [finish]
  split at hb
  · rename_i h; rw [h]
    exact ⟨P₁, M.inv.leave (M.done _ (Ext.refl _) fun _ hf => (hb hf).elim), M.waits⟩
  · rename_i bb' h; rw [h]
    simp only [bind, Except.bind]
    by_cases hn : next > code.size
    · rw [ite_eq_left hn]
      exact ⟨P₁, M.inv.leave (M.done _ (Ext.refl _) fun h _ => by omega), M.waits⟩
    rw [ite_eq_right hn]
    cases hr : at? w₁.reached next with
    | none =>
      rw [aget_none hr]
      intro wf
      exact at?_none hr ⟨M.pos wf, by rw [M.inv.sizeR]; omega⟩
    | some r =>
      rw [aget_some hr]
      cases r with
      | true =>
        obtain ⟨a, b, hv⟩ := M.inv.val hr
        simp only [aget_some hv.2, ite_true]
        by_cases he : (a, b) = cur₁
        · subst he
          simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
          exact ⟨P₁, M.inv.leave (M.done _ (Ext.refl _) fun _ _ => hv), M.waits⟩
        · have : ((a, b) != cur₁) = true := by simpa using he
          simp only [this, ite_true]
          exact fun wf => he ((M.inv.wit _ _ hv).unique hinj wf (M.wit hb.1))
      | false =>
        obtain ⟨hat', r', e1, e2, -, h3⟩ := M.inv.mark hr M.good₁ M.good₂ (M.wit hb.1)
        simp only [Bool.false_eq_true, ite_false, e1, e2]
        obtain ⟨I2, hx, hv⟩ := h3 w₁.ip
        exact ⟨P₁, I2.leave (M.done _ hx fun _ _ => hv), M.waits, hb.2 (by omega)⟩
  · exact hb.elim

theorem HandlerChain.drop {hat : Array (Int × Int)} {w : Walk} (he : w.handlerAt = hat) :
    ∀ {k a a' h}, LeaveTo hs w k a a' → HandlerChain hs hat a h → k ≤ h.length →
      HandlerChain hs hat a' (h.drop k)
  | 0, _, _, _, h1, h2, _ => by cases h1; exact h2
  | k + 1, _, _, [], _, _, h3 => by simp at h3
  | k + 1, _, _, _ :: _, ⟨x, v, h1, hv, h2⟩, ⟨h3, v', h4, h5⟩, h6 => by
    rw [h1] at h3; cases h3
    have := hv.2; rw [he, h4] at this; cases this
    rw [List.drop_succ_cons]
    exact HandlerChain.drop he h2 h5 (by simpa using h6)

/-- An exception of a chain was reached, and the rest of the chain is its own. -/
theorem ExcChain.split {hat : Array (Int × Int)} {tok : Int} {e₂ : List Int} :
    ∀ {e₁ b}, ExcChain hs hat b (e₁ ++ tok :: e₂) →
      InExc hs hat b tok ∧ ∃ v, at? hat tok = some v ∧ ExcChain hs hat v.2 e₂
  | [], _, ⟨h1, v, h2, h3⟩ => ⟨.here h1, v, h2, h3⟩
  | _ :: _, _, ⟨h1, _, h2, h3⟩ => let ⟨h4, h5⟩ := ExcChain.split h3; ⟨.outer h1 h2 h4, h5⟩

/-- What `transfer` leaves, for each result. -/
def TPost (code : Array TCStmt) (bbs : Option (Array TCBlock)) (hs : Array Int)
    (hat₀ : Array (Int × Int)) (pc : Int) (stmt : TCStmt) (w : Walk) :
    JM (Option (Walk × Int × Int × (Int × Int))) → Prop
  | .ok none => Done code bbs hs w pc
  | .ok (some (w₁, next, bb₁, cur₁)) => ∃ P₁, Moved code bbs hs hat₀ pc stmt w₁ next bb₁ cur₁ P₁
  | .error _ => ¬ WellFormed code bbs

theorem Val.eq {x : Int} {v v' : Int × Int} (h : Val w x v) (h' : at? w.handlerAt x = some v') :
    v' = v := by have := h.2; rw [h'] at this; exact Option.some.inj this

theorem transfer_spec (S : Scanned code bbs (code.size + 1) hs hat₀)
    (hbs : BlocksOK code.size bbs) (own : OwnBlocks code bbs) (pops : PopsCaught code bbs)
    {pc bb : Int} (I₀ : Inv code bbs hs hat₀ w none (pc :: P)) (hw : Waits bbs w.ip P)
    (hb : InBlock bbs bb pc) {cur : Int × Int} (hv : Val w pc cur) {stmt : TCStmt}
    (hst : at? code pc = some stmt) :
    TPost code bbs hs hat₀ pc stmt w (transfer code bbs hs pc bb cur w stmt) := by
  have I := I₀.enter
  have g := I.good pc cur.1 cur.2 hv
  obtain ⟨h, e, hR, hH, hE⟩ := I.wit pc cur hv
  have hpc := at?_range hst
  -- the statements that just go on to `pc + 1`
  have plain : isGoto stmt = false → (∀ w₂, Ext w w₂ →
      (pc + 1 ≤ code.size → Flows bbs pc stmt → Val w₂ (pc + 1) cur) → Done code bbs hs w₂ pc) →
      (Flows bbs pc stmt → Witness code bbs hs w (pc + 1) cur) →
      Moved code bbs hs hat₀ pc stmt w (pc + 1) bb cur P := fun h1 h2 h3 =>
    ⟨I, hw, .inr ⟨h1, rfl, hb⟩, g.1, g.2, h2, h3, fun _ => by omega⟩
  have hflow : isGoto stmt = false → (Flows bbs pc stmt ↔ ¬ Stops bbs pc) := by
    intro h; simp [Flows, h]
  cases stmt with
  | goto l =>
    simp only [transfer, target_eq]
    cases ht : startOf bbs l with
    | none =>
      intro wf
      obtain ⟨t, h1, -⟩ := wf.jump _ _ _ _ hR (.inl hst)
      rw [ht] at h1; cases h1
    | some t =>
      refine ⟨P, I, hw, .inl ⟨rfl, ?_⟩, g.1, g.2, ?_, fun _ => ⟨h, e, .step hR (.goto hst ht), hH, hE⟩,
        fun wf => ?_⟩
      · rintro bs rfl
        simp only [startOf, Option.map_eq_some_iff] at ht
        exact ht
      · intro w₂ hx hn a b hab
        have := (hx _ _ hv).eq hab
        simp only [hst]
        intro t' ht' hle
        rw [ht] at ht'; cases ht'
        rw [this]; exact hn hle (.inl rfl)
      · obtain ⟨t', h1, h2, -⟩ := wf.jump _ _ _ _ hR (.inl hst)
        rw [ht] at h1; cases h1; exact h2
  | gotoIfNot l =>
    simp only [transfer, target_eq]
    cases ht : startOf bbs l with
    | none =>
      intro wf
      obtain ⟨t, h1, -⟩ := wf.jump _ _ _ _ hR (.inr hst)
      rw [ht] at h1; cases h1
    | some t =>
      simp only [bind, Except.bind]
      have W : Witness code bbs hs w t cur := ⟨h, e, .step hR (.branch hst ht), hH, hE⟩
      cases hr : at? w.reached t with
      | none =>
        rw [aget_none hr]
        intro wf
        obtain ⟨t', h1, h2⟩ := wf.jump _ _ _ _ hR (.inr hst)
        rw [ht] at h1; cases h1
        exact at?_none hr (by rw [I.sizeR]; exact h2)
      | some r =>
        rw [aget_some hr]
        have dn : ∀ w₂, Ext w w₂ → Val w₂ t cur →
            (pc + 1 ≤ code.size → Flows bbs pc (.gotoIfNot l) → Val w₂ (pc + 1) cur) →
            Done code bbs hs w₂ pc := by
          intro w₂ hx hvt hn a b hab
          have := (hx _ _ hv).eq hab
          simp only [hst]; rw [this]
          exact ⟨fun t' ht' => by rw [ht] at ht'; cases ht'; exact hvt,
            fun h1 h2 => hn h1 (.inr h2)⟩
        cases r with
        | true =>
          obtain ⟨a, b, hvt⟩ := I.val hr
          simp only [aget_some hvt.2, ite_true]
          by_cases he : (a, b) = cur
          · subst he
            simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
            exact ⟨P, plain rfl (fun w₂ hx hn => dn w₂ hx (hx _ _ hvt) hn) fun hf =>
              ⟨h, e, .step hR (.noBranch hst ((hflow rfl).mp hf)), hH, hE⟩⟩
          · have : ((a, b) != cur) = true := by simpa using he
            simp only [this, ite_true]
            exact fun wf => he ((I.wit _ _ hvt).unique S.inj wf W)
        | false =>
          obtain ⟨hat', r', e1, e2, -, h3⟩ := I.mark hr g.1 g.2 W
          simp only [Bool.false_eq_true, ite_false, e1, e2]
          obtain ⟨I1, hx1, hvt⟩ := h3 (l :: w.ip)
          have g1 := I1.good pc cur.1 cur.2 (hx1 _ _ hv)
          refine ⟨t :: P, I1, ?_, .inr ⟨rfl, rfl, hb⟩, g1.1, g1.2,
            fun w₂ hx hn => dn w₂ (hx1.trans hx) (hx _ _ hvt) hn, fun hf =>
              Witness.mono I hx1 g.1 g.2
                ⟨h, e, .step hR (.noBranch hst ((hflow rfl).mp hf)), hH, hE⟩, fun _ => by omega⟩
          simp only [Waits, List.map_cons, ht] at hw ⊢
          rw [hw]
  | ret hasVal =>
    simp only [transfer]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne] at hc
      obtain ⟨rfl, hc⟩ := hc
      intro wf
      cases wf.ret _ _ _ hR hst
      exact hc hH
    · intro a b _; simp only [hst]
  | enter c =>
    have hpcP : pc ∉ pc :: P → False := fun h => h (List.mem_cons_self ..)
    -- no good index stands for `pc`, which still waits in `I₀`
    have notId : ∀ {i}, GoodId hs w (pc :: P) i → at? hs i = some pc → False := by
      intro i gi hi
      exact hpcP (gi.val I₀ hi).2
    have gpc : ∀ {i}, at? hs i = some pc → GoodId hs w P i := by
      intro i hi
      refine .inr ⟨pc, hi, hv.1, ?_⟩
      have := I.nodup
      simp only [Option.toList, List.singleton_append, List.nodup_cons] at this
      exact this.1
    obtain ⟨i, x, hi, hix⟩ := S.tryBlock pc c (by omega) hst
    -- the second half: into the `try` block
    have second : ∀ w₁ P₁, Inv code bbs hs hat₀ w₁ (some pc) P₁ → Waits bbs w₁.ip P₁ → Ext w w₁ →
        at? w₁.reached (pc + 1) = at? w.reached (pc + 1) → GoodId hs w₁ P₁ i →
        (∀ t, c ≠ 0 → startOf bbs c = some t → ∃ j, at? hs j = some pc ∧ Val w₁ t (cur.1, j)) →
        TPost code bbs hs hat₀ pc (.enter c) w (do
          if ← aget w₁.reached (pc + 1) then throw "julia:AssertionError"
          return some (w₁, pc + 1, bb, ((← aget w₁.handlerAt (pc + 1)).1, cur.2))) := by
      intro w₁ P₁ I1 hw1 hx1 hr1 g1 hcatch
      simp only [bind, Except.bind]
      cases hr : at? w.reached (pc + 1) with
      | none =>
        rw [hr] at hr1; rw [aget_none hr1]
        intro wf
        exact at?_none hr ⟨by omega, by rw [I.sizeR]; exact (wf.enter _ _ hst).1⟩
      | some r =>
        rw [hr] at hr1; rw [aget_some hr1]
        cases r with
        | true =>
          simp only [ite_true]
          intro wf
          obtain ⟨a, b, hvn⟩ := I₀.val hr
          obtain ⟨h', e', hR', hH', -⟩ := I₀.wit _ _ hvn
          have := (wf.agree _ _ _ _ _ hR' (.step hR (.enterTry hst (wf.enter _ _ hst).2.1))).1
          cases h' with
          | nil => cases this
          | cons k h' =>
            cases this
            exact notId (I₀.good _ _ _ hvn).1 hH'.1
        | false =>
          have := I1.init _ hr1
          rw [hix] at this
          simp only [Bool.false_eq_true, ite_false, aget_some this]
          have gp := I1.good pc cur.1 cur.2 (hx1 _ _ hv)
          refine ⟨P₁, I1, hw1, .inr ⟨rfl, rfl, hb⟩, g1, gp.2, ?_, fun hf => ?_, fun _ => by omega⟩
          · intro w₂ hx hn a b hab
            have he := (hx _ _ (hx1 _ _ hv)).eq hab
            simp only [hst]
            have h1 : a = cur.1 := congrArg Prod.fst he
            have h2 : b = cur.2 := congrArg Prod.snd he
            subst h1; subst h2
            exact ⟨fun t hc ht => let ⟨j, h4, h5⟩ := hcatch t hc ht; ⟨j, h4, hx _ _ h5⟩,
              i, hi, fun h1 h2 => hn h1 (.inr h2)⟩
          · exact ⟨pc :: h, e, .step hR (.enterTry hst ((hflow rfl).mp hf)),
              ⟨hi, cur, (hx1 _ _ hv).2, hH.mono I hx1 g.1⟩, hE.mono I hx1 g.2⟩
    by_cases hc0 : c = 0
    · subst hc0
      have := second w P I hw (Ext.refl _) rfl (gpc hi) (fun _ h => (h rfl).elim)
      simpa only [transfer, bne_self_eq_false, Bool.false_eq_true, ite_false, pure_bind] using this
    · have hcb : (c != 0) = true := by simp [hc0]
      simp only [transfer, hcb, ite_true, target_eq]
      obtain ⟨j, y, t, ht, hj, hjt⟩ := S.catchBlock pc c (by omega) hst hc0
      have ht0 : (t != 0) = true := by simpa using startOf_ne_zero hbs hc0 ht
      have W : Reachable code bbs ⟨t, h, pc :: e⟩ := .step hR (.enterCatch hst hc0 ht)
      have hrt := at?_range hjt
      rw [S.size] at hrt
      obtain ⟨r, hr⟩ := at?_of_range (a := w.reached) (i := t) (by rw [I.sizeR]; exact hrt)
      cases r with
      | true =>
        simp only [ht, bind, Except.bind, ht0, ite_true, aget_some hr]
        intro wf
        obtain ⟨a, b, hvn⟩ := I₀.val hr
        obtain ⟨h', e', hR', -, hE'⟩ := I₀.wit _ _ hvn
        have := (wf.agree _ _ _ _ _ hR' W).2
        cases e' with
        | nil => cases this
        | cons k e' =>
          cases this
          exact notId (I₀.good _ _ _ hvn).2 hE'.1
      | false =>
        have hhat := I.init _ hr
        rw [hjt] at hhat
        obtain ⟨hat', r', e1, e2, ho, h3⟩ := I.mark (v := (cur.1, j)) hr g.1 (gpc hj)
          ⟨h, pc :: e, W, hH, hj, cur, hv.2, hE⟩
        obtain ⟨I1, hx1, hvt⟩ := h3 (c :: w.ip)
        have hne : pc + 1 ≠ t := fun h => own.catch_ne_try _ _ _ _ _ hst hc0 ht hst h.symm
        have hpt : pc ≠ t := by
          rintro rfl; have := hv.1; rw [hr] at this; cases this
        have g1 : GoodId hs ⟨hat', r', c :: w.ip⟩ (t :: P) i := by
          rcases gpc hi with h | ⟨k, h1, h2, h3⟩
          · exact .inl h
          · rw [hi] at h1; cases h1
            refine .inr ⟨pc, hi, (hx1 _ _ hv).1, ?_⟩
            simp only [List.mem_cons, not_or]; exact ⟨hpt, h3⟩
        have := second ⟨hat', r', c :: w.ip⟩ (t :: P) I1
          (by simp only [Waits, List.map_cons, ht] at hw ⊢; rw [hw]) hx1 (ho _ hne) g1
          (fun t' _ ht' => by rw [ht] at ht'; cases ht'; exact ⟨j, hj, hvt⟩)
        simpa only [ht, bind, Except.bind, ht0, ite_true, aget_some hr, Bool.false_eq_true, ite_false,
          aget_some hhat, e1, e2, pure, Except.pure] using this
  | leave args =>
    simp only [transfer]
    have h1 := countLeave_spec (code := code) args
    split at h1
    · rename_i k hk; rw [hk]
      simp only [bind, Except.bind]
      have h2 := leaveHandlers_spec I k cur.1 g.1
      split at h2
      · rename_i a' ha; rw [ha]
        refine ⟨P, I, hw, .inr ⟨rfl, rfl, hb⟩, h2.2.1, g.2, ?_, fun hf => ?_, fun _ => by omega⟩
        · intro w₂ hx hn a b hab
          have he := (hx _ _ hv).eq hab
          simp only [hst]
          have h3 : a = cur.1 := congrArg Prod.fst he
          have h4 : b = cur.2 := congrArg Prod.snd he
          subst h3; subst h4; rw [← h1]
          exact ⟨a', h2.1.mono hx, fun h1 h2 => hn h1 (.inr h2)⟩
        · have := h2.2.2 h hH
          rw [h1] at this
          exact ⟨_, e, .step hR (.leave hst ((hflow rfl).mp hf) this.1), this.2, hE⟩
      · rename_i s ha; rw [ha]
        intro wf
        exact h2.2 h hH (h1 ▸ (wf.leave _ _ _ _ hR hst).1)
    · rename_i s hk; rw [hk]
      exact fun wf => h1.2 (wf.leave _ _ _ _ hR hst).2
  | popException tok =>
    obtain ⟨e₁, e₂, rfl⟩ := List.append_of_mem (pops _ _ _ _ hR hst)
    obtain ⟨hin, v, hvt, hE2⟩ := hE.split
    obtain ⟨-, v', hv'⟩ := hin.back I (Ext.refl w) g.2
    cases hv'.eq hvt
    simp only [transfer, bind, Except.bind, aget_some hvt]
    refine ⟨P, I, hw, .inr ⟨rfl, rfl, hb⟩, g.1, (I.good _ _ _ hv').2, ?_, fun hf => ?_,
      fun _ => by omega⟩
    · intro w₂ hx hn a b hab
      have he := (hx _ _ hv).eq hab
      simp only [hst]
      have h3 : a = cur.1 := congrArg Prod.fst he
      subst h3
      exact ⟨v.2, fun h1 h2 => hn h1 (.inr h2), fun _ => ⟨v, (hx _ _ hv').2, rfl⟩⟩
    · exact ⟨h, e₂, .step hR (.popException hst ((hflow rfl).mp hf)), hH, hE2⟩
  | nothing =>
    refine ⟨P, plain rfl (fun w₂ hx hn a b hab => ?_) fun hf =>
      ⟨h, e, .step hR (.nothing hst ((hflow rfl).mp hf)), hH, hE⟩⟩
    have := (hx _ _ hv).eq hab
    simp only [hst]; rw [this]
    exact fun h1 h2 => hn h1 (.inr h2)
  | other =>
    refine ⟨P, plain rfl (fun w₂ hx hn a b hab => ?_) fun hf =>
      ⟨h, e, .step hR (.other hst ((hflow rfl).mp hf)), hH, hE⟩⟩
    have := (hx _ _ hv).eq hab
    simp only [hst]; rw [this]
    exact fun h1 h2 => hn h1 (.inr h2)

/-- One pass of the inner loop. -/
theorem visit_spec (S : Scanned code bbs (code.size + 1) hs hat₀)
    (hbs : BlocksOK code.size bbs) (own : OwnBlocks code bbs) (pops : PopsCaught code bbs)
    {pc bb : Int} (I₀ : Inv code bbs hs hat₀ w none (pc :: P)) (hw : Waits bbs w.ip P)
    (hb : InBlock bbs bb pc) : Post code bbs hs hat₀ (visit code bbs hs pc bb w) := by
  obtain ⟨a, b, hv⟩ := I₀.val (I₀.pending pc (List.mem_cons_self ..))
  obtain ⟨stmt, hst⟩ := at?_of_range (a := code) (i := pc)
    (by have := at?_range hv.1; rw [I₀.sizeR] at this; exact this)
  have ht := transfer_spec S hbs own pops I₀ hw hb hv hst
  rw [visit_eq]
  simp only [aget_some hv.2, aget_some hst, bind, Except.bind]
  cases hr : transfer code bbs hs pc bb (a, b) w stmt with
  | error s => rw [hr] at ht; exact ht
  | ok r =>
    rw [hr] at ht
    cases r with
    | none => exact ⟨P, I₀.enter.leave ht, hw⟩
    | some r =>
      obtain ⟨w₁, next, bb₁, cur₁⟩ := r
      obtain ⟨P₁, M⟩ := ht
      exact finish_spec S.inj hbs w M

end

end JuliaLean.Proofs.Compiler.src.inferencestate
