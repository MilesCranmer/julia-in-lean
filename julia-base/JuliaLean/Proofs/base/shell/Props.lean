import JuliaLean.base.shell
import JuliaLean.Proofs.base.shell.Oracles
import JuliaLean.base.cmd
import JuliaLean.Reasonable
import JuliaLean.Proofs.base.cmd.StreamProps

/-! # Properties of `base/shell.jl` and `base/cmd.jl` -/

namespace JuliaLean.ShellCmd

/-- `shell_split(shell_escape(xs...; special))` gives back the words
(`base/shell.jl:437-441`: "it takes a string or command object and escapes any
special characters in such a way that calling `Base.shell_split()` on it would
give back the array of words in the original command"). -/
def ShellSplitEscape : Prop :=
  ∀ (xs : List JS) (special : JS), shellSplit (shellEscape xs special) = .ok xs

/-- `shell_split` reports the documented errors for an unterminated quote:
`'` followed by text without `'`, and `"` followed by text without `"` and `\`. -/
def SplitUnterminatedQuote : Prop :=
  (∀ t : JS, A '\'' ∉ t → shellSplit (A '\'' :: t) = .error (.error "unterminated single quote")) ∧
  (∀ t : JS, A '"' ∉ t → A '\\' ∉ t →
    shellSplit (A '"' :: t) = .error (.error "unterminated double quote"))

/-- An escaped whitespace character at the end of the input is part of the last
word, as an escaped space is (`base/shell.jl:10`, `:235-238`). -/
def SplitEscapedTrailingWhitespace : Prop :=
  ∀ c : JC, isspace c = true → shellSplit [A 'a', A '\\', c] = .ok [[A 'a', c]]

/-- A character that is valid, not whitespace, not a quote and not a backslash. -/
def plainChar (c : JC) : Bool :=
  Strings.isvalidChar c && !isspace c && c != A '\'' && c != A '"' && c != A '\\'

/-- A backslash-newline followed by indentation joins the two lines
(`base/shell.jl:216-227`), whatever whitespace precedes the text. -/
def LineContinuationJoins : Prop :=
  ∀ (k : Nat) (w1 ind w2 : JS), w1.all plainChar → w2.all plainChar → w2 ≠ [] →
    ind.all (fun c => c == A ' ' || c == A '\t') →
    shellSplit (List.replicate k (A ' ') ++ w1 ++ [A '\\', A '\n'] ++ ind ++ w2) =
      .ok [w1 ++ w2]

/-- The output of `shell_escape_posixly` is split by POSIX sh into the original
words (`base/shell.jl:502-506`: "escapes any special characters in such a way
that it is safe to pass it as an argument to a posix shell"). -/
def PosixlyRoundTrip : Prop :=
  ∀ xs : List JS, posixSplit (shellEscapePosixly xs) = some xs

/-- The command name printed by `shell_escape_posixly` is never an unquoted
reserved word, which POSIX sh would parse as syntax (XCU 2.4). -/
def PosixlyNoReservedWord : Prop :=
  ∀ (x : JS) (xs : List JS), firstWordReserved (shellEscapePosixly (x :: xs)) = false

/-- `shell_escape_csh` output without linefeeds is split by POSIX sh into the
original words (`base/shell.jl:539-540`). -/
def CshPosixRoundTrip : Prop :=
  ∀ xs : List JS, xs ≠ [] → (∀ w ∈ xs, A '\n' ∉ w) →
    ∃ e, shellEscapeCsh xs = .ok e ∧ posixSplit e = some xs

/-- `escape_microsoft_c_args` output is parsed back into the arguments by the
Microsoft C runtime rules (`base/shell.jl:679-692`). -/
def MsArgsRoundTrip : Prop :=
  ∀ xs : List JS, xs ≠ [] → ∃ e, escapeMicrosoftCArgs xs = .ok e ∧ msParse e = xs

/-- The string escapers accept any argument list, including none and the empty
`Cmd` (`base/shell.jl:523-524,676-677`: `args::Union{Cmd,AbstractString...}`). -/
def EscapeEmptyArgs : Prop :=
  ∀ xs : List JS, (∃ e, shellEscapeCsh xs = .ok e) ∧ (∃ e, escapeMicrosoftCArgs xs = .ok e)

/-- `shell_escape_wincmd` output, after the `cmd.exe` caret/quote phase, is the
input (`base/shell.jl:574-596`), for input without `%` and control characters. -/
def WincmdRoundTrip : Prop :=
  ∀ s : JS, A '%' ∉ s → A '\r' ∉ s → A '\n' ∉ s → A '\x00' ∉ s →
    ∃ e, shellEscapeWincmd s = .ok e ∧ cmdLine e = some s

/-- `shell_escape_wincmd` throws `ArgumentError` for input with NUL, CR or LF
(`base/shell.jl:586-587`). -/
def WincmdControlThrows : Prop :=
  ∀ s : JS, (A '\r' ∈ s ∨ A '\n' ∈ s ∨ A '\x00' ∈ s) →
    ∃ msg, shellEscapeWincmd s = .error (.jl (.argumentError msg))

/-- `shell_escape_wincmd` throws `ArgumentError` for input containing `%`
(`base/shell.jl:589-592`: "if the input does not contain `%` (else this function
will fail with an ArgumentError)"). -/
def WincmdPercentThrows : Prop :=
  ∀ s : JS, A '%' ∈ s → A '\r' ∉ s → A '\n' ∉ s → A '\x00' ∉ s →
    ∃ msg, shellEscapeWincmd s = .error (.jl (.argumentError msg))

/-- The command literal printed by `show(::Cmd)` lexes to exactly the
shell-quoted words (`base/cmd.jl:201-210`), for arguments of valid UTF-8 without
carriage returns and backslashes. -/
def ShowLexesPlain : Prop :=
  ∀ exec : List JS, (∀ w ∈ exec, ∀ c ∈ w, Strings.isvalidChar c = true ∧ c ≠ A '\r' ∧ c ≠ A '\\') →
    lexCmdLiteral (showExec exec) = some (showBody exec, [])

/-- As `ShowLexesPlain`, allowing backslashes. -/
def ShowLexesBackslash : Prop :=
  ∀ exec : List JS, (∀ w ∈ exec, ∀ c ∈ w, Strings.isvalidChar c = true ∧ c ≠ A '\r') →
    lexCmdLiteral (showExec exec) = some (showBody exec, [])

/-- As `ShowLexesPlain`, allowing carriage returns. -/
def ShowLexesCR : Prop :=
  ∀ exec : List JS, (∀ w ∈ exec, ∀ c ∈ w, Strings.isvalidChar c = true ∧ c ≠ A '\\') →
    lexCmdLiteral (showExec exec) = some (showBody exec, [])

/-- As `ShowLexesPlain`, allowing invalid UTF-8. -/
def ShowLexesUtf8 : Prop :=
  ∀ exec : List JS, (∀ w ∈ exec, ∀ c ∈ w, c ≠ A '\r' ∧ c ≠ A '\\') →
    lexCmdLiteral (showExec exec) = some (showBody exec, [])

/-- `show(::Cmd)` does not throw for a command with a uid set by `setuid`
(`base/cmd.jl:469` stores any `UInt32`). -/
def ShowUidTotal : Prop :=
  ∀ (exec : List JS) (u : UInt32), (showCmdNoEnv { cmdOf exec with uid := some u }).toOption.isSome

/-- `show(::Cmd)` does not throw for a command whose environment was set by
`setenv(cmd, k => v)` with a nonempty name without `=`. -/
def ShowEnvTotal : Prop :=
  ∀ (exec : List JS) (k v : JS) (mode : ShowEnvMode) (sens : JS → Bool) (c : CmdM),
    k ≠ [] → A '=' ∉ k → setenvPairs (cmdOf exec) [(k, v)] = .ok c → showCmdEnvOk mode sens c = true

/-- `==` on `Cmd` compares every setting: equal commands have equal fields. -/
def CmdEqFieldwise : Prop := ∀ x y : CmdM, cmdEq x y = true → x = y

/-- `addenv(setenv(cmd, k0 => v0), k => v)` succeeds and sets `k` to `v`
(`base/cmd.jl:373-378`), for nonempty names without `=` and text without NUL. -/
def AddenvSets : Prop :=
  ∀ (envENV : List (JS × JS)) (exec : List JS) (k0 v0 k v : JS) (c : CmdM),
    k0 ≠ [] → k ≠ [] → A '=' ∉ k0 → A '=' ∉ k → A '\x00' ∉ k0 ++ v0 ++ k ++ v →
    setenvPairs (cmdOf exec) [(k0, v0)] = .ok c →
    ∃ c', addenv envENV true c [(k, some v)] = .ok c' ∧
      ∃ env, c'.env = some env ∧ (k ++ [A '='] ++ v) ∈ env

/-- Interpolating a collection splices its elements as separate arguments,
attaches surrounding text to each, and forms the Cartesian product of several
collections in one word, the first varying slowest
(`doc/src/manual/running-external-programs.md:142-188`). -/
def InterpSplice : Prop :=
  ∀ (pre post sep : JS) (xs ys : List JS), (∀ w ∈ pre :: post :: sep :: xs ++ ys, A '\x00' ∉ w) →
    argGen [.iter (xs.map .val)] = .ok xs ∧
    argGen [.str pre, .iter (xs.map .val), .str post] = .ok (xs.map (fun x => pre ++ x ++ post)) ∧
    argGen [.iter (xs.map .val), .str sep, .iter (ys.map .val)] =
      .ok (xs.flatMap (fun x => ys.map (fun y => x ++ sep ++ y)))

end JuliaLean.ShellCmd

namespace JuliaLean.ShellCmd

open JuliaLean.Reasonable

private abbrev tierNat (n : Nat) : Prop := ReasonableInt (n : Int)

private abbrev tierWord (s : JS) : Prop :=
  tierNat s.length ∧ ReasonableInt (ncu s)

private abbrev tierWords (xs : List JS) : Prop :=
  tierNat xs.length ∧ ∀ s ∈ xs, tierWord s

private abbrev tierEnv (xs : List (JS × JS)) : Prop :=
  tierNat xs.length ∧ ∀ kv ∈ xs, tierWord kv.1 ∧ tierWord kv.2

private abbrev tierCmd (c : CmdM) : Prop :=
  tierWords c.exec ∧
  ReasonableInt (c.flags.toNat : Int) ∧
  (match c.env with | none => True | some es => tierWords es) ∧
  tierWord c.dir ∧
  (match c.cpus with
   | none => True
   | some cs => tierNat cs.length ∧ ∀ v ∈ cs, ReasonableInt (v.toNat : Int)) ∧
  (match c.uid with | none => True | some v => ReasonableInt (v.toNat : Int)) ∧
  (match c.gid with | none => True | some v => ReasonableInt (v.toNat : Int))

private def tierCommand : JuliaLean.Streams.CommandM → Prop
  | .leaf c => tierCmd c
  | .stdoutPipe a b => tierCommand a ∧ tierCommand b
  | .stderrPipe a b => tierCommand a ∧ tierCommand b
  | .concurrent a b => tierCommand a ∧ tierCommand b
  | .redirect c => tierCommand c

private def tierTrueCmd : CmdM := cmdOf [S "/bin/true"]

private def tierEnvKey : JS := [0xc3a90000]

private def tierUnicodeEnvCmd : CmdM :=
  { cmdOf [S "/bin/true"] with env := some [tierEnvKey ++ [A '=']] }

private theorem tierTrueCmd_ok : tierCmd tierTrueCmd := by
  unfold tierCmd tierTrueCmd cmdOf
  decide

private theorem tierUnicodeEnvCmd_built :
    setenvPairs (cmdOf [S "/bin/true"]) [(tierEnvKey, [])] = .ok tierUnicodeEnvCmd := by
  decide

private theorem tierUnicodeEnvCmd_show :
    showCmdEnvOk .all (fun _ => false) tierUnicodeEnvCmd = false := by
  decide

private theorem tierUnicodeEnvCmd_add :
    addenv [] true tierUnicodeEnvCmd [(S "X", some [])] = .error .stringIndex := by
  decide

private theorem tierBackslash_lex :
    lexCmdLiteral (showExec [[A '\\', A '`']]) ≠
      some (showBody [[A '\\', A '`']], []) := by
  decide

private theorem tierCR_lex :
    lexCmdLiteral (showExec [[A '\r']]) ≠ some (showBody [[A '\r']], []) := by
  decide

private theorem tierInvalidUtf8_lex :
    lexCmdLiteral (showExec [[(0xff000000 : JC)]]) ≠
      some (showBody [[(0xff000000 : JC)]], []) := by
  decide

private theorem tierUid_boundary :
    (showCmdNoEnv { cmdOf [] with uid := some (2147483648 : UInt32) }).toOption.isSome = false := by
  decide

/-- Bounds apply to argument counts and string lengths; characters remain characters. -/
def ShowLexesBackslashReasonable : Prop :=
  ∀ exec : List JS, tierWords exec →
    (∀ w ∈ exec, ∀ c ∈ w, JuliaLean.Strings.isvalidChar c = true ∧ c ≠ A '\r') →
    lexCmdLiteral (showExec exec) = some (showBody exec, [])

theorem ShowLexesBackslashReasonable_weaken :
    ShowLexesBackslash → ShowLexesBackslashReasonable := by
  intro h exec _ hchars
  apply h exec hchars

theorem ShowLexesBackslashReasonable_refuted : ¬ ShowLexesBackslashReasonable := by
  intro h
  apply tierBackslash_lex
  apply h [[A '\\', A '`']] (by decide) (by decide)

def ShowLexesCRReasonable : Prop :=
  ∀ exec : List JS, tierWords exec →
    (∀ w ∈ exec, ∀ c ∈ w, JuliaLean.Strings.isvalidChar c = true ∧ c ≠ A '\\') →
    lexCmdLiteral (showExec exec) = some (showBody exec, [])

theorem ShowLexesCRReasonable_weaken : ShowLexesCR → ShowLexesCRReasonable := by
  intro h exec _ hchars
  apply h exec hchars

theorem ShowLexesCRReasonable_refuted : ¬ ShowLexesCRReasonable := by
  intro h
  apply tierCR_lex
  apply h [[A '\r']] (by decide) (by decide)

def ShowLexesUtf8Reasonable : Prop :=
  ∀ exec : List JS, tierWords exec →
    (∀ w ∈ exec, ∀ c ∈ w, c ≠ A '\r' ∧ c ≠ A '\\') →
    lexCmdLiteral (showExec exec) = some (showBody exec, [])

theorem ShowLexesUtf8Reasonable_weaken : ShowLexesUtf8 → ShowLexesUtf8Reasonable := by
  intro h exec _ hchars
  apply h exec hchars

theorem ShowLexesUtf8Reasonable_refuted : ¬ ShowLexesUtf8Reasonable := by
  intro h
  apply tierInvalidUtf8_lex
  apply h [[(0xff000000 : JC)]] (by decide) (by decide)

/-- The inclusive bound retains the endpoint UInt32(2^31). -/
def ShowUidTotalReasonable : Prop :=
  ∀ (exec : List JS) (u : UInt32), tierWords exec →
    ReasonableInt (u.toNat : Int) →
    (showCmdNoEnv { cmdOf exec with uid := some u }).toOption.isSome

theorem ShowUidTotalReasonable_weaken : ShowUidTotal → ShowUidTotalReasonable := by
  intro h exec u _ _
  apply h exec u

theorem ShowUidTotalReasonable_refuted : ¬ ShowUidTotalReasonable := by
  intro h
  have hu := h [] (2147483648 : UInt32) (by decide) (by decide)
  rw [tierUid_boundary] at hu
  cases hu

/-- c is the result of setenvPairs, so its fields are not restricted again. -/
def ShowEnvTotalReasonable : Prop :=
  ∀ (exec : List JS) (k v : JS) (mode : ShowEnvMode) (sens : JS → Bool) (c : CmdM),
    tierWords exec → tierWord k → tierWord v →
    k ≠ [] → A '=' ∉ k →
    setenvPairs (cmdOf exec) [(k, v)] = .ok c → showCmdEnvOk mode sens c = true

theorem ShowEnvTotalReasonable_weaken : ShowEnvTotal → ShowEnvTotalReasonable := by
  intro h exec k v mode sens c _ _ _ hne heq hbuild
  apply h exec k v mode sens c hne heq hbuild

theorem ShowEnvTotalReasonable_refuted : ¬ ShowEnvTotalReasonable := by
  intro h
  have hh := h [S "/bin/true"] tierEnvKey [] .all (fun _ => false)
    tierUnicodeEnvCmd (by decide) (by decide) (by decide) (by decide) (by decide)
    tierUnicodeEnvCmd_built
  rw [tierUnicodeEnvCmd_show] at hh
  cases hh

def CmdEqFieldwiseReasonable : Prop :=
  ∀ x y : CmdM, tierCmd x → tierCmd y → cmdEq x y = true → x = y

theorem CmdEqFieldwiseReasonable_weaken : CmdEqFieldwise → CmdEqFieldwiseReasonable := by
  intro h x y _ _ heq
  apply h x y heq

theorem CmdEqFieldwiseReasonable_refuted : ¬ CmdEqFieldwiseReasonable := by
  intro h
  have heq := h tierTrueCmd (setcpuaffinity tierTrueCmd [1])
    tierTrueCmd_ok (by
      unfold tierCmd setcpuaffinity tierTrueCmd cmdOf
      decide) (by decide)
  have hc := congrArg CmdM.cpus heq
  change (none : Option (List UInt16)) = some [1] at hc
  cases hc

/-- c and c' are outputs; only the environment and argument inputs are bounded. -/
def AddenvSetsReasonable : Prop :=
  ∀ (envENV : List (JS × JS)) (exec : List JS) (k0 v0 k v : JS) (c : CmdM),
    tierEnv envENV → tierWords exec →
    tierWord k0 → tierWord v0 → tierWord k → tierWord v →
    k0 ≠ [] → k ≠ [] → A '=' ∉ k0 → A '=' ∉ k →
    A '\x00' ∉ k0 ++ v0 ++ k ++ v →
    setenvPairs (cmdOf exec) [(k0, v0)] = .ok c →
    ∃ c', addenv envENV true c [(k, some v)] = .ok c' ∧
      ∃ env, c'.env = some env ∧ (k ++ [A '='] ++ v) ∈ env

theorem AddenvSetsReasonable_weaken : AddenvSets → AddenvSetsReasonable := by
  intro h envENV exec k0 v0 k v c _ _ _ _ _ _ h0 hk he0 he hn hb
  apply h envENV exec k0 v0 k v c h0 hk he0 he hn hb

theorem AddenvSetsReasonable_refuted : ¬ AddenvSetsReasonable := by
  intro h
  obtain ⟨c', hc, _⟩ := h [] [S "/bin/true"] tierEnvKey [] (S "X") []
    tierUnicodeEnvCmd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) tierUnicodeEnvCmd_built
  rw [tierUnicodeEnvCmd_add] at hc
  cases hc

end JuliaLean.ShellCmd

namespace JuliaLean.Streams

open JuliaLean.ShellCmd

/-- All numeric fields and input sequence lengths in each leaf are bounded. -/
def IgnoreStatusAllCommandsReasonable : Prop :=
  ∀ command, tierCommand command → ∃ marked, ignoreStatus command = .ok marked

theorem IgnoreStatusAllCommandsReasonable_weaken :
    IgnoreStatusAllCommands → IgnoreStatusAllCommandsReasonable := by
  intro h command _
  apply h command

theorem IgnoreStatusAllCommandsReasonable_refuted : ¬ IgnoreStatusAllCommandsReasonable := by
  intro h
  obtain ⟨marked, hm⟩ := h (.stderrPipe (.leaf tierTrueCmd) (.leaf tierTrueCmd))
    ⟨tierTrueCmd_ok, tierTrueCmd_ok⟩
  simp [ignoreStatus] at hm

def DetachAllCommandsReasonable : Prop :=
  ∀ command, tierCommand command → ∃ detached, detachCommand command = .ok detached

theorem DetachAllCommandsReasonable_weaken :
    DetachAllCommands → DetachAllCommandsReasonable := by
  intro h command _
  apply h command

theorem DetachAllCommandsReasonable_refuted : ¬ DetachAllCommandsReasonable := by
  intro h
  obtain ⟨detached, hm⟩ := h (.stdoutPipe (.leaf tierTrueCmd) (.leaf tierTrueCmd))
    ⟨tierTrueCmd_ok, tierTrueCmd_ok⟩
  simp [detachCommand] at hm

end JuliaLean.Streams
