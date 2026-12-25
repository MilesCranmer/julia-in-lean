import JuliaLean.Proofs.base.shell.ShellCmdRegistry
import JuliaLean.Proofs.base.shell.misc_coverage
import JuliaLean.Reasonable

namespace JuliaLean.ShellCmd.ExtendedContracts

open JuliaLean JuliaLean.Registry JuliaLean.Reasonable

private abbrev small (n : Nat) : Prop := ReasonableInt (n : Int)
private abbrev text (s : JS) : Prop := small s.length ∧ ReasonableInt (ncu s)
private abbrev words (xs : List JS) : Prop := small xs.length ∧ ∀ x ∈ xs, text x

/-- Trimming can remove only a suffix, including for invalid UTF-8. -/
def TrimPrefix : Prop := ∀ s : JS, ∃ tail, rstripShell s ++ tail = s

def TrimPrefixReasonable : Prop := ∀ s : JS, text s → ∃ tail, rstripShell s ++ tail = s

theorem trimPrefix_proven : TrimPrefix := fun s =>
  ⟨s.drop (rstripKeep none s.reverse), List.take_append_drop _ _⟩

theorem trimPrefix_weaken (h : TrimPrefix) : TrimPrefixReasonable := fun s _ => h s

theorem trimPrefix_reasonable : TrimPrefixReasonable := trimPrefix_weaken trimPrefix_proven

/-- The quoted command splits back into its input words, even with custom metacharacters. -/
def SplitEscapeReasonable : Prop := ∀ (xs : List JS) (special : JS), words xs → text special →
  shellSplit (shellEscape xs special) = .ok xs

theorem splitEscape_weaken (h : ShellSplitEscape) : SplitEscapeReasonable := fun xs special _ _ => h xs special

theorem splitEscape_reasonable : SplitEscapeReasonable := splitEscape_weaken shellSplitEscape_proven

/-- Single-word printing survives splitting as exactly one word. -/
def PrintWord : Prop := ∀ word special : JS, shellSplit (printShellWord word special) = .ok [word]

def PrintWordReasonable : Prop := ∀ word special : JS, text word → text special →
  shellSplit (printShellWord word special) = .ok [word]

theorem printWord_proven : PrintWord := by
  intro word special
  simpa [shellEscape, joinSp] using shellSplitEscape_proven [word] special

theorem printWord_weaken (h : PrintWord) : PrintWordReasonable := fun w s _ _ => h w s

theorem printWord_reasonable : PrintWordReasonable := printWord_weaken printWord_proven

/-- The POSIX printer's output round-trips through word recognition and quote removal. -/
def PosixReasonable : Prop := ∀ xs : List JS, words xs → posixSplit (shellEscapePosixly xs) = some xs

theorem posix_weaken (h : PosixlyRoundTrip) : PosixReasonable := fun xs _ => h xs

theorem posix_reasonable : PosixReasonable := posix_weaken posixlyRoundTrip_proven

/-- The C-shell stream printer leaves nonempty plain words unchanged and joins them in order. -/
def CshPlainWords : Prop := ∀ xs : List JS,
  (∀ x ∈ xs, x.isEmpty = false ∧ x.all cshPlain = true) → cshIO xs = joinSp xs

def CshPlainWordsReasonable : Prop := ∀ xs : List JS, words xs →
  (∀ x ∈ xs, x.isEmpty = false ∧ x.all cshPlain = true) → cshIO xs = joinSp xs

private theorem cshReplace (x : JS) (h : x.all cshPlain = true) :
    replaceC x (A '\n') [A '\\', A '\n'] = x := by
  unfold replaceC
  induction x with
  | nil => rfl
  | cons c cs ih =>
    have hc := List.all_eq_true.mp h c (by simp)
    have hn : c ≠ A '\n' := by
      intro he
      subst c
      exact (by decide : cshPlain (A '\n') ≠ true) hc
    have ht : cs.all cshPlain = true := List.all_eq_true.mpr
      (fun d hd => List.all_eq_true.mp h d (by simp [hd]))
    have hb : (c == A '\n') ≠ true := fun he => hn (beq_iff_eq.mp he)
    rw [List.flatMap_cons, if_neg hb, ih ht]
    rfl

theorem cshPlainWords_proven : CshPlainWords := by
  intro xs h
  unfold cshIO
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hn, ha⟩ := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    change cshLoop (x.length + 1) x :: List.map (fun a => cshLoop (a.length + 1) a) xs = x :: xs
    rw [ht]
    congr 1
    rw [cshLoop]
    simp only [hn, Bool.not_false, ha, Bool.true_and, ↓reduceIte, List.isEmpty_nil,
      cshReplace x ha, List.nil_append, List.append_nil]

theorem cshPlainWords_weaken (h : CshPlainWords) : CshPlainWordsReasonable := fun xs _ => h xs

theorem cshPlainWords_reasonable : CshPlainWordsReasonable := cshPlainWords_weaken cshPlainWords_proven

/-- The C-shell string function agrees with the stream on every nonempty argument list. -/
def CshStream : Prop := ∀ xs : List JS, xs ≠ [] → shellEscapeCsh xs = .ok (cshIO xs)

def CshStreamReasonable : Prop := ∀ xs : List JS, words xs → xs ≠ [] → shellEscapeCsh xs = .ok (cshIO xs)

theorem cshStream_proven : CshStream := by
  intro xs h
  cases xs with
  | nil => exact (h rfl).elim
  | cons => rfl

theorem cshStream_weaken (h : CshStream) : CshStreamReasonable := fun xs _ => h xs

theorem cshStream_reasonable : CshStreamReasonable := cshStream_weaken cshStream_proven

def WincmdReasonable : Prop := ∀ s : JS, text s →
  A '%' ∉ s → A '\r' ∉ s → A '\n' ∉ s → A '\x00' ∉ s →
  ∃ e, shellEscapeWincmd s = .ok e ∧ cmdLine e = some s

theorem wincmd_weaken (h : WincmdRoundTrip) : WincmdReasonable := fun s _ => h s

theorem wincmd_reasonable : WincmdReasonable := wincmd_weaken wincmdRoundTrip_proven

def MicrosoftReasonable : Prop := ∀ xs : List JS, words xs → xs ≠ [] →
  ∃ e, escapeMicrosoftCArgs xs = .ok e ∧ msParse e = xs

theorem microsoft_weaken (h : MsArgsRoundTrip) : MicrosoftReasonable := fun xs _ => h xs

theorem microsoft_reasonable : MicrosoftReasonable := microsoft_weaken msArgsRoundTrip_proven

namespace Parser

open JuliaLean.MiscCov.Shell

def SliceAndCursor : Prop :=
  ∀ (s : JS) (st : List (Nat × JC)) (arg : List SEx) (i j : Int) (x : JS),
    slice s i (prevind s j) = .ok x →
    JuliaLean.MiscCov.Shell.consumeUpto s st arg i j =
      .ok (if x.isEmpty then arg else arg ++ [.lit x], peekIdx s st)

def SliceAndCursorReasonable : Prop :=
  ∀ (s : JS) (st : List (Nat × JC)) (arg : List SEx) (i j : Int) (x : JS),
    text s → small st.length → small arg.length → ReasonableInt i → ReasonableInt j →
    slice s i (prevind s j) = .ok x →
    JuliaLean.MiscCov.Shell.consumeUpto s st arg i j =
      .ok (if x.isEmpty then arg else arg ++ [.lit x], peekIdx s st)

theorem sliceAndCursor_proven : SliceAndCursor := wordHelpers_proven.2.1

theorem sliceAndCursor_weaken (h : SliceAndCursor) : SliceAndCursorReasonable :=
  fun s st arg i j x _ _ _ _ _ => h s st arg i j x

theorem sliceAndCursor_reasonable : SliceAndCursorReasonable := sliceAndCursor_weaken sliceAndCursor_proven

def RedirectWords : Prop := ∀ ws : List SEx, ws.length ≠ 1 →
  redirectWordExpr ws = .call "Base.cmd_interpolate" ws

def RedirectWordsReasonable : Prop := ∀ ws : List SEx, small ws.length → ws.length ≠ 1 →
  redirectWordExpr ws = .call "Base.cmd_interpolate" ws

theorem redirectWords_proven : RedirectWords := redirectWord_proven.2.2

theorem redirectWords_weaken (h : RedirectWords) : RedirectWordsReasonable := fun ws _ => h ws

theorem redirectWords_reasonable : RedirectWordsReasonable := redirectWords_weaken redirectWords_proven

/-- Closing a word always adds one outer element and preserves the preceding words. -/
def WordBoundary : Prop := ∀ (xs : List (List SEx)) (x : List SEx),
  (JuliaLean.MiscCov.Shell.append2to1 xs x).length = xs.length + 1 ∧
  (JuliaLean.MiscCov.Shell.append2to1 xs x).take xs.length = xs

def WordBoundaryReasonable : Prop := ∀ (xs : List (List SEx)) (x : List SEx),
  small xs.length → small x.length →
  (JuliaLean.MiscCov.Shell.append2to1 xs x).length = xs.length + 1 ∧
  (JuliaLean.MiscCov.Shell.append2to1 xs x).take xs.length = xs

theorem wordBoundary_proven : WordBoundary := by
  intro xs x
  simp [JuliaLean.MiscCov.Shell.append2to1, List.take_append]

theorem wordBoundary_weaken (h : WordBoundary) : WordBoundaryReasonable := fun xs x _ _ => h xs x

theorem wordBoundary_reasonable : WordBoundaryReasonable := wordBoundary_weaken wordBoundary_proven

/-- A successful interpolation with a whitespace-free first character and no special
`var"` syntax forwards the atom, records its absolute index, and resets the cursor. -/
def DollarCursor : Prop := ∀ (pa : ParseAtom) (s : JS) (off p : Nat) (c : JC)
    (st : List (Nat × JC)) (a : SEx) (j : Int) (t : JS) (o : Nat),
  isspace c = false → startsWithVar s p = false → pa s p = .ok (a, j) → subFrom s off j = .ok (t, o) →
  parseDollar pa ((p, c) :: st) s off = .ok (a, (t, o), (p : Int) + off, pairsFrom 1 t)

def DollarCursorReasonable : Prop := ∀ (pa : ParseAtom) (s : JS) (off p : Nat) (c : JC)
    (st : List (Nat × JC)) (a : SEx) (j : Int) (t : JS) (o : Nat),
  text s → small off → small p → small st.length →
  isspace c = false → startsWithVar s p = false → pa s p = .ok (a, j) → subFrom s off j = .ok (t, o) →
  parseDollar pa ((p, c) :: st) s off = .ok (a, (t, o), (p : Int) + off, pairsFrom 1 t)

theorem dollarCursor_proven : DollarCursor := dollarInterp_proven.2.2.2.1

theorem dollarCursor_weaken (h : DollarCursor) : DollarCursorReasonable :=
  fun pa s off p c st a j t o _ _ _ _ => h pa s off p c st a j t o

theorem dollarCursor_reasonable : DollarCursorReasonable := dollarCursor_weaken dollarCursor_proven

/-- Adding redirects preserves the original argument tuple. -/
def SegmentKeepsTuple : Prop := ∀ (seg : SEx) (i o : Option SEx) (oa : Bool) (e : Option SEx) (ea : Bool),
  cmdTuple (buildSeg seg i o oa e ea) = some seg

theorem segmentKeepsTuple_proven : SegmentKeepsTuple := buildSegShape_proven.2.1

/-- Adding an argument after an empty quoted redirection filename must not change
whether the parser treats the empty quoted word as a supplied filename. -/
def EmptyRedirectConsistent : Prop := ∀ (pa : ParseAtom) (c : JS) (q : JC),
  (q = A '\'' ∨ q = A '"') →
  (JuliaLean.MiscCov.Shell.shellParse pa (c ++ S " > " ++ [q, q]) true []).isOk =
    (JuliaLean.MiscCov.Shell.shellParse pa (c ++ S " > " ++ [q, q] ++ S " x") true []).isOk

def EmptyRedirectReasonable : Prop := ∀ (pa : ParseAtom) (c : JS) (q : JC), text c →
  (q = A '\'' ∨ q = A '"') →
  (JuliaLean.MiscCov.Shell.shellParse pa (c ++ S " > " ++ [q, q]) true []).isOk =
    (JuliaLean.MiscCov.Shell.shellParse pa (c ++ S " > " ++ [q, q] ++ S " x") true []).isOk

theorem emptyRedirect_weaken (h : EmptyRedirectConsistent) : EmptyRedirectReasonable := fun p c q _ => h p c q

theorem emptyRedirect_witness :
    (JuliaLean.MiscCov.Shell.shellParse paFail (S "echo > ''") true []).isOk = false ∧
    (JuliaLean.MiscCov.Shell.shellParse paFail (S "echo > '' x") true []).isOk = true := by
  decide +kernel

theorem emptyRedirect_reasonable_refuted : ¬ EmptyRedirectReasonable := by
  intro h
  have bad := h paFail (S "echo") (A '\'') (by decide) (Or.inl rfl)
  exact (by decide +kernel : ¬ ((JuliaLean.MiscCov.Shell.shellParse paFail (S "echo > ''") true []).isOk =
    (JuliaLean.MiscCov.Shell.shellParse paFail (S "echo > '' x") true []).isOk)) bad

theorem emptyRedirect_refuted : ¬ EmptyRedirectConsistent := fun h =>
  emptyRedirect_reasonable_refuted (emptyRedirect_weaken h)

end Parser

def entries : List Entry := [
  { id := "shell-extended-trim-prefix", juliaFile := "base/shell.jl", juliaFns := ["rstrip_shell"]
    statement := "Trimming a shell command only removes a suffix of its characters."
    source := "base/shell.jl:20-29", status := .proven, prop := ``TrimPrefix, thm := some ``trimPrefix_proven
    rprop := some ``TrimPrefixReasonable, rweaken := some ``trimPrefix_weaken
    rstatus := .proven, rthm := some ``trimPrefix_reasonable },
  { id := "shell-extended-split-escape", juliaFile := "base/shell.jl"
    juliaFns := ["shell_split", "shell_parse", "print_shell_escaped", "shell_escape"]
    statement := "The escaped command splits back into the original words, including zero words."
    source := "base/shell.jl:424-453", status := .proven, prop := ``ShellSplitEscape
    thm := some ``shellSplitEscape_proven, rprop := some ``SplitEscapeReasonable
    rweaken := some ``splitEscape_weaken, rstatus := .proven, rthm := some ``splitEscape_reasonable },
  { id := "shell-extended-print-word", juliaFile := "base/shell.jl", juliaFns := ["print_shell_word"]
    statement := "The printed word is recovered as exactly one argument, even if the word is empty."
    source := "base/shell.jl:394-422", status := .proven, prop := ``PrintWord, thm := some ``printWord_proven
    rprop := some ``PrintWordReasonable, rweaken := some ``printWord_weaken
    rstatus := .proven, rthm := some ``printWord_reasonable },
  { id := "shell-extended-posix", juliaFile := "base/shell.jl"
    juliaFns := ["print_shell_escaped_posixly", "shell_escape_posixly"]
    statement := "POSIX word recognition and quote removal recover the original words."
    source := "base/shell.jl:456-520", status := .proven, prop := ``PosixlyRoundTrip
    thm := some ``posixlyRoundTrip_proven, rprop := some ``PosixReasonable
    rweaken := some ``posix_weaken, rstatus := .proven, rthm := some ``posix_reasonable },
  { id := "shell-extended-csh-plain", juliaFile := "base/shell.jl", juliaFns := ["shell_escape_csh(::IO, args...)"]
    statement := "The C-shell stream printer joins nonempty plain words with spaces, in input order."
    source := "base/shell.jl:544-565", status := .proven, prop := ``CshPlainWords
    thm := some ``cshPlainWords_proven, rprop := some ``CshPlainWordsReasonable
    rweaken := some ``cshPlainWords_weaken, rstatus := .proven, rthm := some ``cshPlainWords_reasonable },
  { id := "shell-extended-csh-stream", juliaFile := "base/shell.jl", juliaFns := ["shell_escape_csh(args...)"]
    statement := "For nonempty argument lists, the C-shell string wrapper returns the stream printer's output."
    source := "base/shell.jl:566-568", status := .proven, prop := ``CshStream, thm := some ``cshStream_proven
    rprop := some ``CshStreamReasonable, rweaken := some ``cshStream_weaken
    rstatus := .proven, rthm := some ``cshStream_reasonable },
  { id := "shell-extended-wincmd", juliaFile := "base/shell.jl", juliaFns := ["shell_escape_wincmd"]
    statement := "The cmd.exe quote/caret phase preserves strings without percent, CR, LF or NUL."
    source := "base/shell.jl:574-596,648-673", status := .proven, prop := ``WincmdRoundTrip
    thm := some ``wincmdRoundTrip_proven, rprop := some ``WincmdReasonable
    rweaken := some ``wincmd_weaken, rstatus := .proven, rthm := some ``wincmd_reasonable },
  { id := "shell-extended-microsoft", juliaFile := "base/shell.jl", juliaFns := ["escape_microsoft_c_args"]
    statement := "Microsoft C runtime argument recognition recovers the escaped arguments after argv[0]."
    source := "base/shell.jl:696-718", status := .proven, prop := ``MsArgsRoundTrip
    thm := some ``msArgsRoundTrip_proven, rprop := some ``MicrosoftReasonable
    rweaken := some ``microsoft_weaken, rstatus := .proven, rthm := some ``microsoft_reasonable },
  { id := "shell-extended-word-boundary", juliaFile := "base/shell.jl", juliaFns := ["append_2to1!"]
    statement := "Closing a word adds exactly one word without changing any preceding word."
    source := "base/shell.jl:73-77", status := .proven, prop := ``Parser.WordBoundary
    thm := some ``Parser.wordBoundary_proven, rprop := some ``Parser.WordBoundaryReasonable
    rweaken := some ``Parser.wordBoundary_weaken, rstatus := .proven, rthm := some ``Parser.wordBoundary_reasonable },
  { id := "shell-extended-dollar-cursor", juliaFile := "base/shell.jl", juliaFns := ["parse_dollar_interp"]
    statement := "Successful ordinary dollar interpolation retains the atom, reports its absolute byte index, and resets the cursor."
    source := "base/shell.jl:86-103", status := .proven, prop := ``Parser.DollarCursor
    thm := some ``Parser.dollarCursor_proven, rprop := some ``Parser.DollarCursorReasonable
    rweaken := some ``Parser.dollarCursor_weaken, rstatus := .proven, rthm := some ``Parser.dollarCursor_reasonable },
  { id := "shell-extended-slice-cursor", juliaFile := "base/shell.jl", juliaFns := ["push_nonempty!", "consume_upto!"]
    statement := "Consuming a successful slice adds exactly its text unless empty, and returns the peeked index."
    source := "base/shell.jl:63-72", status := .proven, prop := ``Parser.SliceAndCursor
    thm := some ``Parser.sliceAndCursor_proven, rprop := some ``Parser.SliceAndCursorReasonable
    rweaken := some ``Parser.sliceAndCursor_weaken, rstatus := .proven, rthm := some ``Parser.sliceAndCursor_reasonable },
  { id := "shell-extended-redirect-word", juliaFile := "base/shell.jl", juliaFns := ["redirect_word_expr"]
    statement := "Redirect words with zero or multiple parts forward all parts in order to cmd_interpolate."
    source := "base/shell.jl:106-114", status := .proven, prop := ``Parser.RedirectWords
    thm := some ``Parser.redirectWords_proven, rprop := some ``Parser.RedirectWordsReasonable
    rweaken := some ``Parser.redirectWords_weaken, rstatus := .proven, rthm := some ``Parser.redirectWords_reasonable },
  { id := "shell-extended-segment-tuple", juliaFile := "base/shell.jl", juliaFns := ["build_seg_expr"]
    statement := "Wraps the command in redirections while preserving its original argument tuple."
    source := "base/shell.jl:328-343", status := .proven, prop := ``Parser.SegmentKeepsTuple
    thm := some ``Parser.segmentKeepsTuple_proven },
  { id := "shell-extended-empty-redirect", juliaFile := "base/shell.jl"
    juliaFns := ["shell_parse", "__repl_entry_shell_parse"]
    statement := "An empty quoted redirection filename is handled consistently at end of input and before a following ordinary argument."
    source := "base/shell.jl:121,301-305", status := .refuted, refutationEvidence := .runtime
    prop := ``Parser.EmptyRedirectConsistent, thm := some ``Parser.emptyRedirect_refuted
    rprop := some ``Parser.EmptyRedirectReasonable, rweaken := some ``Parser.emptyRedirect_weaken
    rstatus := .refuted, rthm := some ``Parser.emptyRedirect_reasonable_refuted
    issue := "none found (queries: issues/prs: shell_parse empty redirect filename; issues/prs: shell_parse empty quoted redirect trailing argument; issues/prs: redirect operator without filename)"
    notes := "Reproduced on Julia nightly: Base.shell_parse(\"echo > ''\") throws redirect operator without filename while Base.shell_parse(\"echo > '' x\") accepts the empty stdout redirect. Filed in bugs/shell-empty-redirect-trailing-arg.yaml and repro/shell-empty-redirect-trailing-arg.jl." }
]

end JuliaLean.ShellCmd.ExtendedContracts
