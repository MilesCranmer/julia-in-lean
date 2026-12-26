import JuliaLean.Proofs.Compiler.src.ssair.irinterp.Steps

/-! The `nothrow` and `noub` that `ir_abstract_constant_propagation` returns. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.irinterp

open JuliaLean.Compiler.Optimize hiding Stmt
open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR JuliaLean.Compiler.ssair.irinterp
open JuliaLean.Proofs.Compiler.src.inferencestate

/-- Why statement `old` of the input can count as having `flag`: it came with the flag, or it is a
branch (`nothrow` only, and the condition was found to be a constant `Bool`), or the effects of the
call for some types of its operands say so. -/
inductive Justified (I : Interp) (flag : UInt32) (old : Inst) : Prop
  | kept : hasFlag old.flag flag = true → Justified I flag old
  | branch {c d} : flag = IR_FLAG_NOTHROW → old.stmt = .gotoifnot c d → Justified I flag old
  | call {f args tys rt flags} : old.stmt = .expr f args → I.call f tys = .ok (rt, flags) →
      hasFlag flags flag = true → Justified I flag old

/-- When semi-concrete evaluation returns `nothrow`, each statement of the input became `nothing` or
an unreachable `ReturnNode()`, or its `nothrow` is justified. The same for `noub`, where a
`ReturnNode()` needs a reason too. -/
def EffectsSound : Prop :=
  ∀ (I : Interp) (fuel : Nat) (ir : IRCode) (given : Array Ty) (r : Result), run I fuel ir given = .ok r →
    ∀ idx old, at? ir.stmts idx = some old → ∃ new, at? r.sv.ir.stmts idx = some new ∧
      (r.nothrow = true → new.stmt = .nothing ∨ new.stmt = .ret none ∨ Justified I IR_FLAG_NOTHROW old) ∧
      (r.noub = true → new.stmt = .nothing ∨ Justified I IR_FLAG_NOUB old)

/-! ## Flags of one bit -/

theorem hasFlag_bit {x F : UInt32} {k : Nat} (hF : F.toBitVec = BitVec.twoPow 32 k) (hk : k < 32) :
    hasFlag x F = x.toBitVec.getLsbD k := by
  have h : (x &&& F).toBitVec = if x.toBitVec.getLsbD k then F.toBitVec else 0#32 := by
    rw [UInt32.toBitVec_and, hF, BitVec.and_twoPow]
  unfold hasFlag
  cases hb : x.toBitVec.getLsbD k with
  | true => rw [hb] at h; simp only [ite_true] at h; simpa using UInt32.toBitVec_inj.mp h
  | false =>
    rw [hb] at h
    simp only [Bool.false_eq_true, ite_false] at h
    apply beq_false_of_ne
    intro e
    rw [e, hF] at h
    have := congrArg (·.getLsbD k) h
    simp [BitVec.getLsbD_twoPow, hk] at this

/-- `IR_FLAG_NOTHROW` or `IR_FLAG_NOUB`. -/
def EffectFlag (F : UInt32) : Prop := F = IR_FLAG_NOTHROW ∨ F = IR_FLAG_NOUB

theorem EffectFlag.bit {F : UInt32} (h : EffectFlag F) :
    ∃ k, k < 32 ∧ F.toBitVec = BitVec.twoPow 32 k := by
  rcases h with rfl | rfl
  · exact ⟨5, by decide, by decide⟩
  · exact ⟨10, by decide, by decide⟩

theorem hasFlag_or {x y F : UInt32} (hF : EffectFlag F) (h : hasFlag (x ||| y) F = true) :
    hasFlag x F = true ∨ hasFlag y F = true := by
  obtain ⟨k, hk, hb⟩ := hF.bit
  rw [hasFlag_bit hb hk] at h ⊢
  rw [hasFlag_bit hb hk]
  simpa [UInt32.toBitVec_or, BitVec.getLsbD_or] using h

theorem hasFlag_and {x y F : UInt32} (hF : EffectFlag F) (h : hasFlag (x &&& y) F = true) :
    hasFlag x F = true := by
  obtain ⟨k, hk, hb⟩ := hF.bit
  rw [hasFlag_bit hb hk] at h ⊢
  rw [UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_eq_true] at h
  exact h.1

/-! ## One statement -/

/-- `new` is what is left of `old`. -/
structure FlagRel (I : Interp) (F : UInt32) (old new : Inst) : Prop where
  flag : hasFlag new.flag F = true →
    Justified I F old ∨ (F = IR_FLAG_NOTHROW ∧ (new.stmt = .nothing ∨ new.stmt = .ret none))
  expr : ∀ f args, new.stmt = .expr f args → old.stmt = .expr f args
  branch : ∀ c d, new.stmt = .gotoifnot c d → old.stmt = .gotoifnot c d

theorem FlagRel.edit {I : Interp} {M : Int → Prop} {F : UInt32} (hF : EffectFlag F) {ir : IRCode}
    {idx : Int} {old mid new : Inst} (R : FlagRel I F old mid) (e : Edit I M ir idx mid new) :
    FlagRel I F old new := by
  cases e with
  | @effects f args tys rt flags h1 h2 h3 =>
    refine ⟨fun h => ?_, R.expr, R.branch⟩
    rcases hasFlag_or hF h with h | h
    · exact R.flag h
    · exact .inl (.call (R.expr f args h1) h3 h)
  | visited => exact ⟨fun h => R.flag (hasFlag_and hF h), R.expr, R.branch⟩
  | type | undef => exact ⟨R.flag, R.expr, R.branch⟩
  | const h1 h2 =>
    refine ⟨fun h => ?_, by simp, by simp⟩
    rcases R.flag h with h | ⟨-, h | h⟩
    · exact .inl h
    · rw [h] at h2; cases h2
    · rw [h] at h1; cases h1
  | drop => exact ⟨fun h => (R.flag h).imp id fun h => ⟨h.1, .inl rfl⟩, by simp, by simp⟩
  | branch h1 =>
    refine ⟨fun h => ?_, R.expr, R.branch⟩
    rcases hasFlag_or hF h with h | h
    · exact R.flag h
    · rcases hF with rfl | rfl
      · exact .inl (.branch rfl (R.branch _ _ h1))
      · exact absurd h (by decide)
  | branchTrue => exact ⟨fun h => (R.flag h).imp id fun h => ⟨h.1, .inl rfl⟩, by simp, by simp⟩
  | branchFalse h1 =>
    refine ⟨fun h => ?_, by simp, by simp⟩
    rcases R.flag h with h | ⟨-, h | h⟩
    · exact .inl h
    · rw [h] at h1; cases h1
    · rw [h] at h1; cases h1
  | stop => exact ⟨fun h => (R.flag h).imp id fun h => ⟨h.1, .inr rfl⟩, by simp, by simp⟩
  | edge h1 =>
    refine ⟨fun h => ?_, by simp, by simp⟩
    rcases R.flag h with h | ⟨-, h | h⟩
    · exact .inl h
    · rw [h] at h1; cases h1
    · rw [h] at h1; cases h1

theorem FlagRel.killed {I : Interp} {F : UInt32} (hF : EffectFlag F) (old mid : Inst) (l j : Int) :
    FlagRel I F old (killed l j mid) := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · rcases hF with rfl | rfl
    · refine .inr ⟨rfl, ?_⟩
      simp only [irinterp.killed]; split <;> simp
    · exact absurd h (by simp only [irinterp.killed]; decide)
  · intro f args h; simp only [irinterp.killed] at h; split at h <;> cases h
  · intro f args h; simp only [irinterp.killed] at h; split at h <;> cases h

theorem Steps.flags {I : Interp} {M : Int → Prop} {F : UInt32} (hF : EffectFlag F) {ir ir' : IRCode}
    (hp : ir.newNodes = #[]) (S : Steps I M ir ir') :
    ∀ idx old, instAt ir idx = some old → ∃ new, instAt ir' idx = some new ∧ FlagRel I F old new := by
  induction S with
  | refl => intro idx old h; exact ⟨old, h, fun h => .inl (.kept h), fun _ _ h => h, fun _ _ h => h⟩
  | @tail b c S s ih =>
    intro idx old h
    obtain ⟨mid, h1, R⟩ := ih idx old h
    cases s with
    | edit ho e S1 =>
      rw [S1.stmts]
      split
      · rename_i hi
        subst hi
        rw [h1] at ho; cases ho
        exact ⟨_, rfl, R.edit hF e⟩
      · exact ⟨mid, h1, R⟩
    | kill hb hr hk =>
      obtain ⟨b', hb', h2, -⟩ := killBlock_ok (S.pending hp) hk
      rw [hb] at hb'; cases hb'
      rw [(h2 hr).2.2.2.2, h1]
      split
      · exact ⟨_, rfl, .killed hF old mid _ _⟩
      · exact ⟨mid, rfl, R⟩
    | cfg hc => rw [hc]; exact ⟨mid, h1, R⟩

theorem effectsSound : EffectsSound := by
  intro I fuel ir given r h idx old ho
  obtain ⟨hp, S, h1, h2⟩ := run_steps h
  obtain ⟨new, h3, R⟩ := S.flags (.inl rfl) (by exact hp) idx old ho
  obtain ⟨new', h4, R'⟩ := S.flags (.inr rfl) (by exact hp) idx old ho
  rw [h3] at h4; cases h4
  have all : ∀ F, allFlags r.sv.ir F = true → new.stmt = .nothing ∨ hasFlag new.flag F = true := by
    intro F h
    unfold allFlags at h
    have hm : new ∈ r.sv.ir.stmts := by
      unfold instAt at? at h3
      split at h3
      · exact Array.mem_of_getElem? h3
      · cases h3
    have := Array.all_eq_true_iff_forall_mem.mp h new hm
    simpa [Stmt.isNothing] using this
  refine ⟨new, h3, fun h => ?_, fun h => ?_⟩
  · rcases all _ (h1 ▸ h) with h | h
    · exact .inl h
    · rcases R.flag h with h | ⟨-, h | h⟩
      · exact .inr (.inr h)
      · exact .inl h
      · exact .inr (.inl h)
  · rcases all _ (h2 ▸ h) with h | h
    · exact .inl h
    · rcases R'.flag h with h | ⟨h, -⟩
      · exact .inr h
      · exact absurd h (by decide)

end JuliaLean.Proofs.Compiler.src.ssair.irinterp
