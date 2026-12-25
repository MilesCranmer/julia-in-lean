import JuliaLean.base.toml.parser

namespace JuliaLean.Proofs.base.toml.parser.InvalidEscapeLeaf

open JuliaLean JuliaLean.base.toml.parser

variable {X Y E D CI CF : Type} (o : Ops X Y E D CI CF)

private theorem bindRun {A B : Type} (act : PM o A) (next : A → PM o B)
    (p : Parser X D CI CF) :
    runP o (act >>= next) p =
      match runP o act p with
      | none => none
      | some (.error e) => some (.error e)
      | some (.ok (.error e, q)) => some (.ok (.error e, q))
      | some (.ok (.ok a, q)) => runP o (next a) q := by
  cases h : act p with
  | none => simp only [runP, Bind.bind, ExceptT.bind, StateT.bind, StateT.run, ExceptT.run,
      ExceptT.mk, Option.bind, h, Pure.pure, ExceptT.pure, StateT.pure]
  | some result =>
    cases result with
    | error e => simp only [runP, Bind.bind, ExceptT.bind, StateT.bind, StateT.run, ExceptT.run,
        ExceptT.mk, Option.bind, h, ExceptT.bindCont, Pure.pure, ExceptT.pure, StateT.pure]
    | ok pair =>
      rcases pair with ⟨result, q⟩
      cases result <;> simp only [runP, Bind.bind, ExceptT.bind, StateT.bind, StateT.run,
        ExceptT.run, ExceptT.mk, Option.bind, h, ExceptT.bindCont, Pure.pure, ExceptT.pure,
        StateT.pure]

private theorem pureRun {A : Type} (a : A) (p : Parser X D CI CF) :
    runP o (pure a) p = some (.ok (.ok a, p)) := rfl

private theorem peekRun (p : Parser X D CI CF) :
    runP o (peek o) p = some (.ok (.ok p.current_char, p)) := rfl

private theorem throwBindRun {A B : Type} (err : ParserError) (next : A → PM o B)
    (p : Parser X D CI CF) :
    runP o (throwP o err >>= next) p = some (.ok (.error err, p)) := rfl

private theorem discardRun {A : Type} (act : PM o A) (p q : Parser X D CI CF) (a : A)
    (h : runP o act p = some (.ok (.ok a, q))) :
    runP o (discard act) p = some (.ok (.ok PUnit.unit, q)) := by
  change runP o ((fun _ => PUnit.unit) <$> act) p = _
  cases he : act p with
  | none =>
    change act p = _ at h
    rw [he] at h
    cases h
  | some r =>
    have hr : r = .ok (.ok a, q) := Option.some.inj (he.symm.trans h)
    simp [runP, Functor.map, ExceptT.map, Bind.bind, ExceptT.bind, StateT.bind,
      StateT.run, ExceptT.run, ExceptT.mk, Option.bind, he, hr, ExceptT.bindCont,
      Pure.pure, ExceptT.pure, StateT.pure]

def hexEscape (c : JChar) : Bool := c == jc 'x' || c == jc 'u' || c == jc 'U'

def invalidSimpleEscape (c : JChar) : Bool :=
  c != jc 'b' && c != jc 't' && c != jc 'n' && c != jc 'f' && c != jc 'r' && c != jc 'e' &&
    c != jc '"' && c != jc '\\'

private theorem runIfFalse {A : Type} (b : Bool) (yes no : PM o A)
    (p : Parser X D CI CF) (h : b = false) :
    runP o (if b then yes else no) p = runP o no p := by
  cases h
  rfl

private theorem runIfTrue {A : Type} (b : Bool) (yes no : PM o A)
    (p : Parser X D CI CF) (h : b = true) :
    runP o (if b then yes else no) p = runP o yes p := by
  cases h
  rfl

private theorem bindOk {A B : Type} (act : PM o A) (next : A → PM o B)
    (p q : Parser X D CI CF) (value : A)
    (h : runP o act p = some (.ok (.ok value, q))) :
    runP o (act >>= next) p = runP o (next value) q := by
  rw [bindRun, h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem run (p q after : Parser X D CI CF) (start : JInt64)
    (c : JChar)
    (heof : (p.current_char == EOF_CHAR) = false)
    (hnl : (p.current_char == jc '\n') = false)
    (hslash : (p.current_char == jc '\\') = true)
    (hbatch : runP o (accept_batch o (.fn stop_candidates_singleline)) p =
      some (.ok (.ok false, p)))
    (heat : runP o (eat_char o) p = some (.ok (.ok p.current_char, q)))
    (hline : (q.current_char == jc '\n' || q.current_char == jc '\r') = false)
    (hnext : runP o (eat_char o) q = some (.ok (.ok c, after)))
    (hhex : hexEscape c = false) (hinvalid : invalidSimpleEscape c = true) :
    runP o (parse_string_continue_loop o false false (jc '"') 1 start false) p =
      some (.ok (.error (ParserError_1 .ErrInvalidEscapeCharacter), after)) := by
  have hb := discardRun o _ p p false hbatch
  refine (congrArg (fun act => runP o act p)
    (parse_string_continue_loop.eq_def o false false (jc '"') 1 start false)).trans ?_
  as_aux_lemma =>
    conv => lhs; rw [bindRun, peekRun]; dsimp only
    simp only [heof, Bool.false_eq_true, ↓reduceIte]
    conv => lhs; rw [bindRun, hb]; dsimp only
    as_aux_lemma =>
      conv => lhs; rw [bindRun, peekRun]; dsimp only
      simp only [hnl, Bool.false_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte]
      as_aux_lemma =>
        try rw [bindRun, pureRun]
        try (conv => lhs; rw [bindRun, peekRun]; dsimp only)
        simp only [hslash, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        as_aux_lemma =>
          try rw [bindRun, pureRun]
          rw [bindOk o _ _ p q p.current_char heat]
          simp only [hslash, Bool.not_false, Bool.true_and, ↓reduceIte]
          rw [bindOk o _ _ q q q.current_char (peekRun o q)]
          rw [runIfFalse o _ _ _ q hline]
          rw [bindOk o _ _ q after c hnext]
          rw [runIfFalse o _ _ _ after (show (c == jc 'x' || c == jc 'u' || c == jc 'U') = false from hhex)]
          rw [runIfTrue o _ _ _ after (show (c != jc 'b' && c != jc 't' && c != jc 'n' &&
             c != jc 'f' && c != jc 'r' && c != jc 'e' && c != jc '"' && c != jc '\\') = true from hinvalid)]
          exact throwBindRun o _ _ after

end JuliaLean.Proofs.base.toml.parser.InvalidEscapeLeaf
