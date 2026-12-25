import JuliaLean.Proofs.base.rational.HalfIntegerHash

namespace JuliaLean.Proofs.base.rational.IOParseProof
open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
open JuliaLean.Statements.rational.Layer16

/-- A successful native constructor call represents the exact input ratio. -/
private theorem ctorOkRepresents (t : IntTy) (n d : JInt t) (r : Rat t)
    (h : exactDivideIntsSource (JuliaLean.Proofs.base.rational.Layer4.rational (.bits t)) n d = .ok r) :
    JuliaLean.Proofs.base.rational.Layer4.Represents (.bits t) r n.val d.val := by
  unfold exactDivideIntsSource at h
  obtain ⟨h1, h2, h3, h4⟩ := JuliaLean.Proofs.base.rational.Layer4.native_constructor_aux t n d
  have hg : Nat.gcd n.val.natAbs d.val.natAbs ≠ 0 := fun hg =>
    (h1 hg).elim (fun _ hm => by rw [h] at hm; cases hm)
  have hneg : ¬ _ := fun hn => (h2 hg hn).elim (fun _ hm => by rw [h] at hm; cases hm)
  have hconv : _ := Classical.byContradiction fun hc =>
    (h3 hg hneg hc).elim (fun _ hm => by rw [h] at hm; cases hm)
  have hnorm : _ := Classical.byContradiction fun hc =>
    ((h4 hg hneg hconv).2 hc).elim (fun _ hm => by rw [h] at hm; cases hm)
  obtain ⟨q, hq, hrep⟩ := (h4 hg hneg hconv).1 hnorm
  rw [h] at hq
  cases hq
  exact hrep

private theorem sbind {S α β : Type} {x : JuliaLean.base.strings.util.SplitM S JlError α}
    {f : α → JuliaLean.base.strings.util.SplitM S JlError β}
    {s s' : JuliaLean.base.array.MutableMemory (JuliaLean.base.strings.substring.SubString S)} {a : α}
    (h : x.run s = some (.ok a, s')) : (x >>= f).run s = (f a).run s' := by
  have h' : StateT.run (ExceptT.run x) s = some (.ok a, s') := h
  show StateT.run (ExceptT.run (x >>= f)) s = StateT.run (ExceptT.run (f a)) s'
  rw [ExceptT.run_bind, StateT.run_bind, h']
  rfl

private theorem liftOk {S α : Type} (v : α)
    (s : JuliaLean.base.array.MutableMemory (JuliaLean.base.strings.substring.SubString S)) :
    (liftRationalParse (S := S) (.ok v)).run s = some (.ok v, s) := rfl

theorem io_read_parse_proven : io_read_parse := by
  refine ⟨?_, ?_⟩
  · intro t ltoh io
    dsimp only
    refine ⟨fun e out h => ?_, fun n after e out h1 h2 => ?_⟩
    · simp only [JuliaLean.Proofs.base.rational.Layer6.readUnsignedRational, readRationalSource,
        Bind.bind, EStateM.bind, h]
    · simp only [JuliaLean.Proofs.base.rational.Layer6.readUnsignedRational, readRationalSource,
        Bind.bind, EStateM.bind, h1, h2]
  · intro t S R CU CT prim errs layout liftA parseOriginal parseFragment parseChopped str initial
    dsimp only
    have hch : UInt32.ofNat ('/' : Char).toNat = UInt32.ofNat 47 := rfl
    refine ⟨fun ns denText splitState n denParsed chopped constructorResult hsplit hns hden hdiv => ?_,
      fun only splitState n constructorResult hsplit horig hsingle => ?_⟩
    · refine ⟨splitState, ?_, ctorOkRepresents t n denParsed constructorResult hdiv⟩
      unfold rationalParseActual parseRationalSource
      dsimp only
      rw [hch, sbind hsplit]
      have hi1 : (JInt.lit IntTy.i64 1).val = 1 := by decide
      have hi2 : (JInt.lit IntTy.i64 2).val = 2 := by decide
      rcases hden with ⟨hsw, hpf⟩ | ⟨hsw, hchop, hpc⟩
      · have hsw' : startsWithRationalChar prim errs denText 47 = .ok false := hsw
        simp [liftRationalParse, hsw', hns, hpf, hdiv, hi1, hi2, ExceptT.bind, ExceptT.pure, ExceptT.mk, ExceptT.bindCont, ExceptT.run, StateT.bind, StateT.pure,
          StateT.run, Bind.bind, Pure.pure, Option.bind, throw, throwThe, MonadExceptOf.throw]
      · have hsw' : startsWithRationalChar prim errs denText 47 = .ok true := hsw
        have hchop' : chopRationalField prim errs denText 1 0 = .ok chopped := hchop
        simp [liftRationalParse, hsw', hns, hchop', hpc, hdiv, hi1, hi2, ExceptT.bind, ExceptT.pure, ExceptT.mk, ExceptT.bindCont, ExceptT.run, StateT.bind, StateT.pure,
          StateT.run, Bind.bind, Pure.pure, Option.bind, throw, throwThe, MonadExceptOf.throw]
    · have hc : constructorResult = ⟨n, JInt.lit t 1⟩ := by
        simp [rationalIntAsSource, unsafeRationalTypeSource, Bind.bind, Except.bind, Pure.pure,
          Except.pure] at hsingle
        exact hsingle.symm
      subst hc
      refine ⟨splitState, ?_, ?_⟩
      · unfold rationalParseActual parseRationalSource
        dsimp only
        rw [hch, sbind hsplit]
        simp [liftRationalParse, horig, hsingle, ExceptT.bind, ExceptT.pure, ExceptT.mk, ExceptT.bindCont, ExceptT.run, StateT.bind, StateT.pure,
          StateT.run, Bind.bind, Pure.pure, Option.bind, throw, throwThe, MonadExceptOf.throw]
      · have hone : (JInt.lit t 1).val = 1 := by cases t <;> decide
        refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
        · show (0 : Int) ≤ (JInt.lit t 1).val
          rw [hone]; decide
        · show Nat.gcd n.val.natAbs (JInt.lit t 1).val.natAbs = 1
          rw [hone]; simp
        · show n.val * 1 = n.val * (JInt.lit t 1).val
          rw [hone]
        · intro _
          show (JInt.lit t 1).val > 0
          rw [hone]; decide
        · intro h; exact absurd h (by decide)

end JuliaLean.Proofs.base.rational.IOParseProof
