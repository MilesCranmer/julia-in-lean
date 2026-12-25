import JuliaLean.Core
import JuliaLean.Reasonable

/-!
# Refuted contracts: Deep Base & Stdlib

Source-faithful Lean 4 models and formal refutations (full and reasonable-input tiers)
for ordinary everyday-input Julia Base / stdlib bugs against pinned Julia master
`f755f49a9e41380d7da126b3c1db9fe7f83dd027` (and release `1.13.2`).
-/

namespace JuliaLean.Proofs.Bugs.ReplAndMarkdown

open JuliaLean JuliaLean.Reasonable

/-! ## Bug 1: `REPL.apropos(io, s::AbstractString)` interpolates `s` after `\Q` without escaping `\E`,
causing PCRE compilation crashes (e.g. `apropos("\\E(")`), regex injection (`apropos("...\\E|println")`),
and silent mis-searches for literal strings containing `\E`. -/

namespace ReplAproposRegexEscape

/-- Result of compiling a PCRE2 pattern with `\Q...\E` literal quoting, `|` alternation,
and `(` / `)` grouping (the subset exercised by `apropos`'s `Regex("\\Q$string", "i")`). -/
inductive RegexCompileOutcome where
  | ok (alts : List (List Char))
  | compileError (msg : String)
  deriving DecidableEq, Repr

/-- Lowercase ASCII codepoint helper mirroring PCRE2 `"i"` (`PCRE.CASELESS`) for ASCII letters. -/
def asciiLowerNat (c : Char) : Nat :=
  let n := c.toNat
  if 65 ≤ n && n ≤ 90 then n + 32 else n

/-- Case-insensitive literal substring search on character lists. -/
def isPrefixCI : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => asciiLowerNat a == asciiLowerNat b && isPrefixCI as bs

def containsCI (haystack needle : List Char) : Bool :=
  if isPrefixCI needle haystack then true
  else match haystack with
    | [] => false
    | _ :: rest => containsCI rest needle

/-- PCRE2 `\Q...\E` quoting + `|` alternation + `(` / `)` balance scanner on a pattern.
Inside `\Q...\E` mode (`quoted = true`), every character is literal until `\E` exits quoting.
Outside quoting (`quoted = false`), `\Q` enters quoting, `|` splits alternation branches,
`(` increments group depth, and `)` decrements group depth (failing if unmatched).
At end of pattern, any unclosed `(` yields a PCRE compilation error. -/
def pcreScan (cs : List Char) : RegexCompileOutcome :=
  let rec go (quoted : Bool) (depth : Nat) (cur : List Char) (alts : List (List Char)) :
      List Char → RegexCompileOutcome
    | [] =>
        if depth > 0 then
          .compileError "PCRE compilation error: missing closing parenthesis"
        else
          .ok (alts ++ [cur])
    | '\\' :: 'E' :: rest =>
        if quoted then
          go false depth cur alts rest
        else
          go false depth cur alts rest
    | '\\' :: 'Q' :: rest =>
        if quoted then
          go true depth (cur ++ ['\\', 'Q']) alts rest
        else
          go true depth cur alts rest
    | c :: rest =>
        if quoted then
          go true depth (cur ++ [c]) alts rest
        else if c == '(' then
          go false (depth + 1) cur alts rest
        else if c == ')' then
          if depth == 0 then
            .compileError "PCRE compilation error: unmatched closing parenthesis"
          else
            go false (depth - 1) cur alts rest
        else if c == '|' then
          go false depth [] (alts ++ [cur]) rest
        else
          go false depth (cur ++ [c]) alts rest
  go false 0 [] [] cs

/-- Result of running `apropos` search of `needle` against a docstring `doc`. -/
inductive AproposOutcome where
  | matched (hit : Bool)
  | err (msg : String)
  deriving DecidableEq, Repr

/-!
Julia source: stdlib/REPL/src/docview.jl:999-1001 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
apropos(string) = apropos(stdout, string)
apropos(io::IO, string) = apropos(io, Regex("\\Q$string", "i"))
```
Compare with `base/regex.jl:880-881 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027`:
```julia
# if s contains raw"\E", split '\' and 'E' within two distinct \Q...\E groups:
wrap_string(s::AbstractString, ::UInt32) =  string("\\Q", replace(s, raw"\E" => raw"\\E\QE"), "\\E")
```
-/
def aproposPatternActual (needle : List Char) : List Char :=
  '\\' :: 'Q' :: needle

def aproposSearchActual (doc needle : List Char) : AproposOutcome :=
  match pcreScan (aproposPatternActual needle) with
  | .compileError msg => .err msg
  | .ok alts => .matched (alts.any (fun branch => containsCI doc branch))

/-- Documented contract of `apropos(io, string::AbstractString)`: search docstrings literally
(case-insensitively) for `string`, without interpreting regex metacharacters or failing to compile. -/
def aproposSearchSpec (doc needle : List Char) : AproposOutcome :=
  .matched (containsCI doc needle)

/-- General public-API property: `apropos(io, needle)` matches `doc` literally (case-insensitively)
and never fails PCRE compilation for any query string `needle`. -/
def AproposLiteralSearchSound : Prop :=
  ∀ doc needle : List Char,
    aproposSearchActual doc needle = aproposSearchSpec doc needle

/-- Reasonable-input tier: restrict string lengths to `ReasonableInt` (`≤ 2^31`). -/
def AproposLiteralSearchSoundReasonable : Prop :=
  ∀ doc needle : List Char,
    ReasonableInt (Int.ofNat doc.length) →
    ReasonableInt (Int.ofNat needle.length) →
    aproposSearchActual doc needle = aproposSearchSpec doc needle

theorem witness_crash_unmatched_paren :
    aproposSearchActual ['p', 'r', 'i', 'n', 't'] ['\\', 'E', '('] =
      .err "PCRE compilation error: missing closing parenthesis" ∧
    aproposSearchSpec ['p', 'r', 'i', 'n', 't'] ['\\', 'E', '('] = .matched false := by
  decide

theorem witness_regex_injection_alternation :
    aproposSearchActual ['p', 'r', 'i', 'n', 't'] ['z', '\\', 'E', '|', 'p', 'r', 'i', 'n', 't'] =
      .matched true ∧
    aproposSearchSpec ['p', 'r', 'i', 'n', 't'] ['z', '\\', 'E', '|', 'p', 'r', 'i', 'n', 't'] =
      .matched false := by
  decide

theorem witness_dropped_backslash_E :
    aproposSearchActual ['f', 'o', 'o', 'b', 'a', 'r'] ['f', 'o', 'o', '\\', 'E', 'b', 'a', 'r'] =
      .matched true ∧
    aproposSearchSpec ['f', 'o', 'o', 'b', 'a', 'r'] ['f', 'o', 'o', '\\', 'E', 'b', 'a', 'r'] =
      .matched false := by
  decide

theorem control_normal_string :
    aproposSearchActual ['P', 'r', 'i', 'n', 't'] ['p', 'r', 'i', 'n', 't'] =
      aproposSearchSpec ['P', 'r', 'i', 'n', 't'] ['p', 'r', 'i', 'n', 't'] := by
  decide

theorem AproposLiteralSearchSoundReasonable_refuted : ¬ AproposLiteralSearchSoundReasonable := by
  intro h
  have hdoc : ReasonableInt (Int.ofNat (['p', 'r', 'i', 'n', 't'] : List Char).length) := by decide
  have hneedle : ReasonableInt (Int.ofNat (['\\', 'E', '('] : List Char).length) := by decide
  have hEq := h ['p', 'r', 'i', 'n', 't'] ['\\', 'E', '('] hdoc hneedle
  have hW := witness_crash_unmatched_paren
  rw [hW.1, hW.2] at hEq
  cases hEq

theorem AproposLiteralSearchSound_refuted : ¬ AproposLiteralSearchSound := by
  intro h
  apply AproposLiteralSearchSoundReasonable_refuted
  intro doc needle _ _
  exact h doc needle

end ReplAproposRegexEscape


/-! ## Bug 2: `REPL.REPLCompletions.node_prefix` advances `p = p.parent` past `K"macro_name"` / `K"var"`
without updating `node`, so `children_nt(p)[1:node.index_nt]` uses the inner child index `1` and drops
the module prefix in `import Base.@s` and `import Base.Meta.@q` (returning 0 completions). -/

namespace ReplCompletionsImportMacroPrefix

/-- Non-trivia children inside an `importpath` node (`import M1.M2...Mk.target`). -/
inductive ImportElem where
  | modIdent (name : String)
  | dot
  | macroName (innerName : String)
  | varIdent (innerName : String)
  deriving DecidableEq, Repr

/-- Whether an `ImportElem` is a bare `.` token (`K"."`). -/
def isDotElem : ImportElem → Bool
  | .dot => true
  | _ => false

/-- Extract the module identifier name of a prefix element (if `K"Identifier"`). -/
def modIdentName? : ImportElem → Option String
  | .modIdent s => some s
  | _ => none

/-- Cursor target at the end of `import M1.M2...Mk.<target>`:
- `.plainIdent`: `import Base.si` (`node` is directly inside `importpath`, `node.index_nt = k + 1`)
- `.macroChild`: `import Base.@s` (`node` is `s` inside `K"macro_name"`, so `node.index_nt = 1`,
  while `node.parent` (`K"macro_name"`) has `index_nt = k + 1` inside `importpath`)
- `.varChild`: `import Base.var"s"` (`node` is `"s"` inside `K"var"`, so `node.index_nt = 1`,
  while `node.parent` (`K"var"`) has `index_nt = k + 1` inside `importpath`). -/
inductive TargetWrapper where
  | plainIdent (name : String)
  | macroChild (name : String)
  | varChild (name : String)
  deriving DecidableEq, Repr

def targetToElem : TargetWrapper → ImportElem
  | .plainIdent s => .modIdent s
  | .macroChild s => .macroName s
  | .varChild s => .varIdent s

/-- `node.index_nt` (1-based) as stored on the leaf `CursorNode` in `SyntaxUtil._to_CursorNode`.
For a plain identifier directly inside `K"importpath"`, `node.index_nt = prefixMods.length + 1`.
For an identifier inside `K"macro_name"` (`@s`) or `K"var"` (`var"s"`), `node.index_nt = 1`
(its 1-based non-trivia index inside `K"macro_name"` / `K"var"`, NOT inside `K"importpath"`). -/
def cursorIndexNt (prefixMods : List String) : TargetWrapper → Nat
  | .plainIdent _ => prefixMods.length + 1
  | .macroChild _ => 1
  | .varChild _ => 1

/-- Non-trivia children of `K"importpath"` for `import M1.M2...Mk.<target>` (dots between
identifiers are trivia in `K"importpath"` except leading relative dots). -/
def importpathChildrenNt (prefixMods : List String) (target : TargetWrapper) : List ImportElem :=
  prefixMods.map ImportElem.modIdent ++ [targetToElem target]

/-- Extract module-chain prefix strings from `chain` matching lines 1378-1396 of `REPLCompletions.jl`
for non-relative import paths (`findlast(K".", chain) === nothing`). -/
def resolveChainPrefix (chain : List ImportElem) : Option (List String) :=
  if chain.isEmpty then none
  else
    let names := chain.filterMap modIdentName?
    if names.length == chain.length then some names else none

/-!
Julia source: stdlib/REPL/src/REPLCompletions.jl:1351-1397 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function node_prefix(node::CursorNode, context_module::Module)
    node.parent !== nothing || return nothing
    p = node.parent
    # In x.var"y", the parent is the "var" when the cursor is on "y".
    kind(p) == K"var" && (p = p.parent)
    kind(p) == K"macro_name" && (p = p.parent)
    ...
    if kind(p) == K"importpath"
        if p.parent !== nothing && kind(p.parent) == K":" && p.index_nt > 1
            # import A.B: C.node
            chain = children_nt(children_nt(p.parent)[1])
            append!(chain, children_nt(p)[1:end-1])
        else
            # import A.node
            # import A.node: ...
            chain = children_nt(p)[1:node.index_nt]
            # Don't include the node under cursor in prefix unless it is `.`
            kind(chain[end]) != K"." && deleteat!(chain, lastindex(chain))
        end
        length(chain) > 0 || return nothing
        ...
```
Because lines 1355-1356 reassign `p = p.parent` without also updating `node = p`, line 1374
indexes `children_nt(p)[1:node.index_nt]` with the inner child's `node.index_nt` (`1`),
then line 1376 deletes the sole remaining element, leaving `chain` empty and returning `nothing`.
-/
def nodePrefixImportActual (prefixMods : List String) (target : TargetWrapper) :
    Option (List String) :=
  let kids := importpathChildrenNt prefixMods target
  let idx := cursorIndexNt prefixMods target
  let chain := kids.take idx
  let chain' :=
    match chain.getLast? with
    | some lastElem => if !isDotElem lastElem then chain.dropLast else chain
    | none => chain
  resolveChainPrefix chain'

/-- Documented/expected prefix for `import M1.M2...Mk.<target>` (`k ≥ 1`):
the preceding module chain `[M1, M2, ..., Mk]`. -/
def nodePrefixImportSpec (prefixMods : List String) : Option (List String) :=
  if prefixMods.isEmpty then none else some prefixMods

/-- General public-API property: for any non-empty module prefix chain `prefixMods` and any
target binding form (plain identifier, `@macro`, or `var"..."`), `node_prefix` resolves
`some prefixMods`. -/
def NodePrefixImportPathPreservesModuleChain : Prop :=
  ∀ (prefixMods : List String) (target : TargetWrapper),
    prefixMods ≠ [] →
    nodePrefixImportActual prefixMods target = nodePrefixImportSpec prefixMods

/-- Reasonable-input tier: restrict module chain length to `ReasonableInt`. -/
def NodePrefixImportPathPreservesModuleChainReasonable : Prop :=
  ∀ (prefixMods : List String) (target : TargetWrapper),
    prefixMods ≠ [] →
    ReasonableInt (Int.ofNat prefixMods.length) →
    nodePrefixImportActual prefixMods target = nodePrefixImportSpec prefixMods

theorem witness_import_base_macro :
    nodePrefixImportActual ["Base"] (.macroChild "s") = none ∧
    nodePrefixImportSpec ["Base"] = some ["Base"] := by
  decide

theorem witness_import_base_meta_macro :
    nodePrefixImportActual ["Base", "Meta"] (.macroChild "q") = none ∧
    nodePrefixImportSpec ["Base", "Meta"] = some ["Base", "Meta"] := by
  decide

theorem witness_import_base_var :
    nodePrefixImportActual ["Base"] (.varChild "s") = none ∧
    nodePrefixImportSpec ["Base"] = some ["Base"] := by
  decide

theorem control_import_base_plain_ident :
    nodePrefixImportActual ["Base"] (.plainIdent "s") = some ["Base"] ∧
    nodePrefixImportActual ["Base", "Meta"] (.plainIdent "q") = some ["Base", "Meta"] := by
  decide

theorem NodePrefixImportPathPreservesModuleChainReasonable_refuted :
    ¬ NodePrefixImportPathPreservesModuleChainReasonable := by
  intro h
  have hne : (["Base"] : List String) ≠ [] := by decide
  have hlen : ReasonableInt (Int.ofNat (["Base"] : List String).length) := by decide
  have hEq := h ["Base"] (.macroChild "s") hne hlen
  have hW := witness_import_base_macro
  rw [hW.1, hW.2] at hEq
  cases hEq

theorem NodePrefixImportPathPreservesModuleChain_refuted :
    ¬ NodePrefixImportPathPreservesModuleChain := by
  intro h
  apply NodePrefixImportPathPreservesModuleChainReasonable_refuted
  intro prefixMods target hne _
  exact h prefixMods target hne

end ReplCompletionsImportMacroPrefix


/-! ## Bug 3: `REPL.REPLCompletions.completions` unconditionally steps `prevind(string, char_first(cur))`
when `kind(cur.parent) === K"macro_name"`, even when `cur` IS the `@` token itself!
Consequently `completions("Base.@", 6)`, `completions("1 + @", 5)`, and `completions("f(@", 3)`
compute `r = (atPos-1):atPos` and search for `".@"`, `" @"`, or `"(@"` — returning 0 completions. -/

namespace ReplCompletionsAtMacroPrefix

/-- Cursor leaf inside a `K"macro_name"` node (for an ASCII input string with 1-based byte positions):
- `.atToken atPos`: cursor is directly on `@` (e.g. `Base.@`, `1 + @`, `f(@`, `@`), where
  `char_first(cur) = char_last(cur) = atPos`.
- `.identAfterAt atPos nameLen`: cursor is on the identifier of length `nameLen ≥ 1` immediately
  following `@` (e.g. `Base.@s`), where `char_first(cur) = atPos + 1`, `char_last(cur) = atPos + nameLen`. -/
inductive MacroCursor where
  | atToken (atPos : Nat)
  | identAfterAt (atPos nameLen : Nat)
  deriving DecidableEq, Repr

/-- 1-based `(startIdx, endIdx)` slice range. -/
abbrev ByteRange := Nat × Nat

/-- 1-based `intersect(a:b, 1:pos)` on positive/zero positions (matching Julia `UnitRange` intersect). -/
def intersectWithPrefix (lo hi pos : Nat) : ByteRange :=
  (max lo 1, min hi pos)

/-- Extract 1-based inclusive substring `[lo..hi]` from an ASCII character list. -/
def slice1 (cs : List Char) (r : ByteRange) : List Char :=
  let (lo, hi) := r
  if lo == 0 || lo > hi then []
  else (cs.drop (lo - 1)).take (hi - lo + 1)

/-!
Julia source: stdlib/REPL/src/REPLCompletions.jl:1261-1267 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
    elseif cur.parent !== nothing && kind(cur.parent) === K"macro_name"
        # Include the `@`
        r = intersect(prevind(string, char_first(cur)):char_last(cur), 1:pos)
        s = string[r]
    elseif looks_like_ident || kind(cur) in KSet"Bool Identifier @"
        r = intersect(char_range(cur), 1:pos)
        s = string[r]
```
When `cur` is the `@` token itself (`char_first(cur) = atPos`), `JuliaSyntax.parseall` still wraps
`@` in a `K"macro_name"` parent, so line 1261 runs instead of line 1265 and calls
`prevind(string, atPos) = atPos - 1` (for ASCII). When `atPos > 1`, `r` starts at `atPos - 1`
(the preceding `.`, space, or `(`) instead of `atPos`, so `s` starts with that preceding character
instead of `'@'`.
-/
def macroCompletionRangeActual (pos : Nat) : MacroCursor → ByteRange
  | .atToken atPos => intersectWithPrefix (atPos - 1) atPos pos
  | .identAfterAt atPos nameLen => intersectWithPrefix atPos (atPos + nameLen) pos

def macroCompletionNeedleActual (cs : List Char) (pos : Nat) (mc : MacroCursor) : List Char :=
  slice1 cs (macroCompletionRangeActual pos mc)

/-- Expected completion replacement range and search needle for a macro cursor at `pos`:
always starts at `atPos` (the `@` character itself), never before `@`. -/
def macroCompletionRangeSpec (pos : Nat) : MacroCursor → ByteRange
  | .atToken atPos => intersectWithPrefix atPos atPos pos
  | .identAfterAt atPos nameLen => intersectWithPrefix atPos (atPos + nameLen) pos

def macroCompletionNeedleSpec (cs : List Char) (pos : Nat) (mc : MacroCursor) : List Char :=
  slice1 cs (macroCompletionRangeSpec pos mc)

/-- General public-API property: completing at a bare `@` placed after any prefix string `pfx`
(such as `"Base."`, `"1 + "`, `"f("`, or `""`) replaces only `"@"` and searches with needle `"@"`. -/
def AtMacroCompletionStartsAtAtSign : Prop :=
  ∀ pfx : List Char,
    let cs := pfx ++ ['@']
    let atPos := pfx.length + 1
    macroCompletionRangeActual atPos (.atToken atPos) = (atPos, atPos) ∧
    macroCompletionNeedleActual cs atPos (.atToken atPos) = ['@']

/-- Reasonable-input tier: restrict prefix length to `ReasonableInt`. -/
def AtMacroCompletionStartsAtAtSignReasonable : Prop :=
  ∀ pfx : List Char,
    ReasonableInt (Int.ofNat pfx.length) →
    let cs := pfx ++ ['@']
    let atPos := pfx.length + 1
    macroCompletionRangeActual atPos (.atToken atPos) = (atPos, atPos) ∧
    macroCompletionNeedleActual cs atPos (.atToken atPos) = ['@']

theorem witness_base_dot_at :
    let cs := "Base.@".toList
    macroCompletionRangeActual 6 (.atToken 6) = (5, 6) ∧
    macroCompletionNeedleActual cs 6 (.atToken 6) = ".@".toList := by
  decide

theorem witness_expr_space_at :
    let cs := "1 + @".toList
    macroCompletionRangeActual 5 (.atToken 5) = (4, 5) ∧
    macroCompletionNeedleActual cs 5 (.atToken 5) = " @".toList := by
  decide

theorem control_leading_at_and_named_macro :
    macroCompletionRangeActual 1 (.atToken 1) = (1, 1) ∧
    macroCompletionNeedleActual "@".toList 1 (.atToken 1) = "@".toList ∧
    macroCompletionRangeActual 7 (.identAfterAt 6 1) = (6, 7) ∧
    macroCompletionNeedleActual "Base.@s".toList 7 (.identAfterAt 6 1) = "@s".toList := by
  decide

theorem AtMacroCompletionStartsAtAtSignReasonable_refuted :
    ¬ AtMacroCompletionStartsAtAtSignReasonable := by
  intro h
  have hlen : ReasonableInt (Int.ofNat ("Base.".toList.length)) := by decide
  have hRes := h "Base.".toList hlen
  have hRange := hRes.1
  simp [macroCompletionRangeActual, intersectWithPrefix] at hRange

theorem AtMacroCompletionStartsAtAtSign_refuted :
    ¬ AtMacroCompletionStartsAtAtSign := by
  intro h
  apply AtMacroCompletionStartsAtAtSignReasonable_refuted
  intro pfx _
  exact h pfx

end ReplCompletionsAtMacroPrefix


/-! ## Bug 4: `REPL.levsort` breaks when `levenshtein(search, candidates[i].name) > 3`
without decrementing `i`, so `candidates[1:i]` always includes an extraneous candidate with
Levenshtein distance > 3 (and never returns empty when all candidates are far away). -/

namespace ReplDocviewLevsortOffByOne

/-- Exact Levenshtein edit distance on character lists (Wagner-Fischer DP, matching
`REPL.levenshtein` at `stdlib/REPL/src/docview.jl:801-817`). -/
def levenshtein (s1 s2 : List Char) : Nat :=
  let initRow : List Nat := List.range (s2.length + 1)
  let stepRow (prevRow : List Nat) (a : Char) (i : Nat) : List Nat :=
    let rec go (bs : List Char) (prevDiag : Nat) (prevTail : List Nat) (leftVal : Nat) : List Nat :=
      match bs, prevTail with
      | b :: bs', upVal :: prevTail' =>
          let cost := if a == b then 0 else 1
          let cur := min (min (upVal + 1) (leftVal + 1)) (prevDiag + cost)
          cur :: go bs' upVal prevTail' cur
      | _, _ => []
    match prevRow with
    | [] => [i]
    | up0 :: rest => i :: go s2 up0 rest i
  let rec loop (as : List Char) (row : List Nat) (i : Nat) : List Nat :=
    match as with
    | [] => row
    | a :: as' => loop as' (stepRow row a i) (i + 1)
  let finalRow := loop s1 initRow 1
  finalRow.getLastD 0

/-!
Julia source: stdlib/REPL/src/docview.jl:819-829 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function levsort(search::String, candidates::Vector{AccessibleBinding})
    scores = map(candidates) do cand
        (Float64(levenshtein(search, cand.name)), -fuzzyscore(search, cand))
    end
    candidates = candidates[sortperm(scores)]
    i = 0
    for outer i = 1:length(candidates)
        levenshtein(search, candidates[i].name) > 3 && break
    end
    return candidates[1:i]
end
```
Compare with `print_joined_cols` at `stdlib/REPL/src/docview.jl:875-879`, which writes
`(i-=1; break)` before returning `ss[1:i]`.
Because `levsort` breaks without `i -= 1`, `candidates[1:i]` includes the first candidate
whose Levenshtein distance is `> 3`.
-/
def levsortCutoffActual (search : List Char) (sortedCandidates : List (List Char)) :
    List (List Char) :=
  let rec findBreakIdx (idx : Nat) : List (List Char) → Nat
    | [] => idx
    | c :: rest =>
        if levenshtein search c > 3 then idx + 1
        else findBreakIdx (idx + 1) rest
  let i := findBreakIdx 0 sortedCandidates
  sortedCandidates.take i

/-- Specification of the edit-distance-3 cutoff in `levsort`: every returned candidate
must have Levenshtein distance `≤ 3` from `search`. -/
def LevsortOnlyReturnsCloseMatches : Prop :=
  ∀ (search : List Char) (sortedCandidates : List (List Char)),
    ∀ c ∈ levsortCutoffActual search sortedCandidates,
      levenshtein search c ≤ 3

/-- Reasonable-input tier: restrict query and candidate lengths to `ReasonableInt`. -/
def LevsortOnlyReturnsCloseMatchesReasonable : Prop :=
  ∀ (search : List Char) (sortedCandidates : List (List Char)),
    ReasonableInt (Int.ofNat search.length) →
    ReasonableInt (Int.ofNat sortedCandidates.length) →
    (∀ c ∈ sortedCandidates, ReasonableInt (Int.ofNat c.length)) →
    ∀ c ∈ levsortCutoffActual search sortedCandidates,
      levenshtein search c ≤ 3

theorem witness_all_far_returns_distance_9 :
    levenshtein "zzzzzzzzz".toList "a".toList = 9 ∧
    levsortCutoffActual "zzzzzzzzz".toList ["a".toList, "b".toList] = ["a".toList] := by
  decide

theorem witness_close_then_far_includes_far :
    levenshtein "abc".toList "abc".toList = 0 ∧
    levenshtein "abc".toList "zzzzzzzzz".toList = 9 ∧
    levsortCutoffActual "abc".toList ["abc".toList, "zzzzzzzzz".toList] =
      ["abc".toList, "zzzzzzzzz".toList] := by
  decide

theorem control_all_close :
    levsortCutoffActual "abc".toList ["abc".toList, "abd".toList] =
      ["abc".toList, "abd".toList] := by
  decide

theorem LevsortOnlyReturnsCloseMatchesReasonable_refuted :
    ¬ LevsortOnlyReturnsCloseMatchesReasonable := by
  intro h
  have hs : ReasonableInt (Int.ofNat "zzzzzzzzz".toList.length) := by decide
  have hl : ReasonableInt (Int.ofNat (["a".toList, "b".toList] : List (List Char)).length) := by
    decide
  have hc : ∀ c ∈ (["a".toList, "b".toList] : List (List Char)),
      ReasonableInt (Int.ofNat c.length) := by
    intro c hmem
    simp at hmem
    rcases hmem with rfl | rfl <;> decide
  have hClose := h "zzzzzzzzz".toList ["a".toList, "b".toList] hs hl hc "a".toList
    (by
      rw [witness_all_far_returns_distance_9.2]
      simp)
  rw [witness_all_far_returns_distance_9.1] at hClose
  omega

theorem LevsortOnlyReturnsCloseMatches_refuted :
    ¬ LevsortOnlyReturnsCloseMatches := by
  intro h
  apply LevsortOnlyReturnsCloseMatchesReasonable_refuted
  intro search cands _ _ _
  exact h search cands

end ReplDocviewLevsortOffByOne


/-! ## Bug 5: `Base.AsyncGenerator` documents `AsyncGenerator(f, c...; ntasks=0, batch_size=nothing)`
and explicitly states `batch_size` works as in `asyncmap`, but the constructor signature omits
`batch_size` completely, throwing `MethodError` on any call passing `batch_size`. -/

namespace AsyncMapAsyncGeneratorBatchSizeKwarg

/-- Keyword arguments passed to `Base.AsyncGenerator(f, c...; kwargs...)`. -/
structure AsyncGenCall where
  ntasks : Option Nat
  batchSize : Option (Option Nat) -- `none` = kwarg omitted; `some none` = `batch_size=nothing`; `some (some k)` = `batch_size=k`
  deriving DecidableEq, Repr

inductive ConstructOutcome where
  | ok (ntasks : Nat) (batchSize : Option Nat)
  | methodError (unsupportedKwarg : String)
  | argumentError (msg : String)
  deriving DecidableEq, Repr

/-!
Julia source: base/asyncmap.jl:103-113, 226-228, 293-312 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function AsyncCollector(f, results, c...; ntasks=0, batch_size=nothing)
    AsyncCollector(f, results, enumerate(zip(c...)), ntasks, batch_size)
end
...
"""
    AsyncGenerator(f, c...; ntasks=0, batch_size=nothing) -> iterator

Apply `f` to each element of `c` using at most `ntasks` asynchronous tasks.

Keyword args `ntasks` and `batch_size` have the same behavior as in
[`asyncmap`](@ref). If `batch_size` is specified, `f` must
be a function which operates on an array of argument tuples.
"""
mutable struct AsyncGenerator
    collector::AsyncCollector
end

function AsyncGenerator(f, c...; ntasks=0)
    AsyncGenerator(AsyncCollector(f, Dict{Int,Any}(), c...; ntasks=ntasks))
end
```
Because `AsyncGenerator(f, c...; ntasks=0)` omits `batch_size=nothing`, Julia's keyword-argument
dispatcher throws `MethodError(... got unsupported keyword argument "batch_size")` whenever
`batch_size` is supplied — even `batch_size=nothing` or a valid positive `batch_size=2`.
-/
def asyncGeneratorActual (call : AsyncGenCall) : ConstructOutcome :=
  match call.batchSize with
  | some _ => .methodError "batch_size"
  | none => .ok (call.ntasks.getD 0) none

def asyncGeneratorSpec (call : AsyncGenCall) : ConstructOutcome :=
  let nt := call.ntasks.getD 0
  match call.batchSize with
  | none => .ok nt none
  | some none => .ok nt none
  | some (some bs) =>
      if bs < 1 then .argumentError "batch_size must be specified as a positive integer"
      else .ok nt (some bs)

/-- General public-API property: `Base.AsyncGenerator(f, c...; ntasks, batch_size)` accepts
any non-negative `ntasks` and any valid `batch_size` (`nothing` or positive integer `≥ 1`),
forwarding both to `AsyncCollector` without throwing `MethodError`. -/
def AsyncGeneratorAcceptsDocumentedBatchSize : Prop :=
  ∀ (nt : Nat) (bs : Option Nat),
    (∀ k, bs = some k → k ≥ 1) →
    asyncGeneratorActual { ntasks := some nt, batchSize := some bs } =
      asyncGeneratorSpec { ntasks := some nt, batchSize := some bs }

/-- Reasonable-input tier: restrict `nt` and `bs` to `ReasonableInt`. -/
def AsyncGeneratorAcceptsDocumentedBatchSizeReasonable : Prop :=
  ∀ (nt : Nat) (bs : Option Nat),
    ReasonableInt (Int.ofNat nt) →
    (∀ k, bs = some k → k ≥ 1 ∧ ReasonableInt (Int.ofNat k)) →
    asyncGeneratorActual { ntasks := some nt, batchSize := some bs } =
      asyncGeneratorSpec { ntasks := some nt, batchSize := some bs }

theorem witness_batch_size_2_methoderror :
    asyncGeneratorActual { ntasks := none, batchSize := some (some 2) } =
      .methodError "batch_size" ∧
    asyncGeneratorSpec { ntasks := none, batchSize := some (some 2) } =
      .ok 0 (some 2) := by
  decide

theorem witness_batch_size_nothing_methoderror :
    asyncGeneratorActual { ntasks := some 0, batchSize := some none } =
      .methodError "batch_size" ∧
    asyncGeneratorSpec { ntasks := some 0, batchSize := some none } =
      .ok 0 none := by
  decide

theorem control_without_batch_size :
    asyncGeneratorActual { ntasks := some 2, batchSize := none } =
      asyncGeneratorSpec { ntasks := some 2, batchSize := none } := by
  decide

theorem AsyncGeneratorAcceptsDocumentedBatchSizeReasonable_refuted :
    ¬ AsyncGeneratorAcceptsDocumentedBatchSizeReasonable := by
  intro h
  have hnt : ReasonableInt (Int.ofNat 0) := by decide
  have hbs : ∀ k, (some 2 : Option Nat) = some k → k ≥ 1 ∧ ReasonableInt (Int.ofNat k) := by
    intro k hk
    cases hk
    exact ⟨by omega, by decide⟩
  have hEq := h 0 (some 2) hnt hbs
  simp [asyncGeneratorActual, asyncGeneratorSpec] at hEq

theorem AsyncGeneratorAcceptsDocumentedBatchSize_refuted :
    ¬ AsyncGeneratorAcceptsDocumentedBatchSize := by
  intro h
  apply AsyncGeneratorAcceptsDocumentedBatchSizeReasonable_refuted
  intro nt bs _ hbs
  exact h nt bs (fun k hk => (hbs k hk).1)

end AsyncMapAsyncGeneratorBatchSizeKwarg


/-! ## Bug 6: `Base.@lazy_str` (`lazy"..."`) fails to handle escaped `\$` and trailing `$`:
`lazy"a\$x"` interpolates `x` and leaves a stray `\` (`"a\\42"` instead of `"a$x"`), while
`lazy"cost$"` and `lazy"$"` silently evaluate `Meta.parseatom` past end-of-string to `nothing`,
producing `"costnothing"` and `"nothing"` instead of a syntax error. -/

namespace LazyStrEscapedAndTrailingDollar

/-- Evaluated piece of a string interpolation (`LazyString` part). -/
inductive LazyPart where
  | lit (s : List Char)
  | interpIdent (name : List Char)
  | interpNothing
  deriving DecidableEq, Repr

inductive LazyMacroOutcome where
  | ok (parts : List LazyPart)
  | syntaxError (msg : String)
  deriving DecidableEq, Repr

def isAsciiIdentChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '_'

/-- Model of `Meta.parseatom(text, idx)` for identifier atoms and past-end-of-string input:
at end-of-string (`rest = []`), Julia's `Meta.parseatom` returns `(nothing, idx)` without error! -/
def parseAtomModel : List Char → LazyPart × List Char
  | [] => (.interpNothing, [])
  | c :: rest =>
      if isAsciiIdentChar c then
        let ident := c :: rest.takeWhile isAsciiIdentChar
        let rem := rest.dropWhile isAsciiIdentChar
        (.interpIdent ident, rem)
      else
        (.interpNothing, c :: rest)

/-!
Julia source: base/strings/lazy.jl:73-87 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
macro lazy_str(text, flags...)
    compact = flags == ("c",)
    isempty(flags) || compact || throw(ArgumentError("unknown lazy-string flag: $flags"))
    parts = Any[]
    lastidx = idx = 1
    while (idx = findnext('$', text, idx)) !== nothing
        lastidx < idx && push!(parts, text[lastidx:prevind(text, idx)])
        idx += 1
        expr, idx = Meta.parseatom(text, idx; filename=string(__source__.file))
        push!(parts, esc(expr))
        lastidx = idx
    end
    lastidx <= lastindex(text) && push!(parts, text[lastidx:end])
    :(LazyString($(parts...); compact=$compact))
end
```
-/
def lazyStrActual (text : List Char) : LazyMacroOutcome :=
  let rec go (fuel : Nat) (accLit : List Char) (parts : List LazyPart) :
      List Char → LazyMacroOutcome
    | [] =>
        let parts' := if accLit.isEmpty then parts else parts ++ [.lit accLit]
        .ok parts'
    | c :: rest =>
        match fuel with
        | 0 => .ok parts
        | fuel' + 1 =>
            if c == '$' then
              let parts1 := if accLit.isEmpty then parts else parts ++ [.lit accLit]
              let (atom, rem) := parseAtomModel rest
              go fuel' [] (parts1 ++ [atom]) rem
            else
              go fuel' (accLit ++ [c]) parts rest
  go (text.length + 1) [] [] text

/-- Regular Julia string-interpolation syntax specification for `\$` escaping and `$` atoms:
- `\$` escapes the dollar sign, emitting literal `'$'` without interpolating.
- An unescaped `$` at end of string (or not followed by a valid expression) is a syntax error. -/
def regularInterpSpec (text : List Char) : LazyMacroOutcome :=
  let rec go (fuel : Nat) (accLit : List Char) (parts : List LazyPart) :
      List Char → LazyMacroOutcome
    | [] =>
        let parts' := if accLit.isEmpty then parts else parts ++ [.lit accLit]
        .ok parts'
    | '\\' :: '$' :: rest =>
        match fuel with
        | 0 => .ok parts
        | fuel' + 1 => go fuel' (accLit ++ ['$']) parts rest
    | '$' :: rest =>
        match fuel with
        | 0 => .ok parts
        | fuel' + 1 =>
            match rest with
            | [] => .syntaxError "invalid interpolation syntax: trailing '$'"
            | c :: _ =>
                if isAsciiIdentChar c then
                  let parts1 := if accLit.isEmpty then parts else parts ++ [.lit accLit]
                  let (atom, rem) := parseAtomModel rest
                  go fuel' [] (parts1 ++ [atom]) rem
                else
                  .syntaxError "invalid interpolation syntax"
    | c :: rest =>
        match fuel with
        | 0 => .ok parts
        | fuel' + 1 => go fuel' (accLit ++ [c]) parts rest
  go (text.length + 1) [] [] text

/-- Render evaluated parts in an environment mapping `x => "42"` and `nothing => "nothing"`. -/
def evalParts (env : List Char → List Char) (parts : List LazyPart) : List Char :=
  parts.foldl (fun acc p =>
    acc ++ match p with
      | .lit s => s
      | .interpIdent name => env name
      | .interpNothing => "nothing".toList) []

/-- General public-API property: `@lazy_str` parses `\$` and `$` interpolation according to
regular Julia string interpolation syntax (matching its docstring). -/
def LazyStrMatchesRegularInterpolation : Prop :=
  ∀ text : List Char,
    lazyStrActual text = regularInterpSpec text

/-- Reasonable-input tier: restrict literal text length to `ReasonableInt`. -/
def LazyStrMatchesRegularInterpolationReasonable : Prop :=
  ∀ text : List Char,
    ReasonableInt (Int.ofNat text.length) →
    lazyStrActual text = regularInterpSpec text

theorem witness_escaped_dollar_interpolates :
    lazyStrActual "a\\$x".toList = .ok [.lit "a\\".toList, .interpIdent "x".toList] ∧
    regularInterpSpec "a\\$x".toList = .ok [.lit "a$x".toList] := by
  decide

theorem witness_trailing_dollar_emits_nothing :
    lazyStrActual "cost$".toList = .ok [.lit "cost".toList, .interpNothing] ∧
    regularInterpSpec "cost$".toList = .syntaxError "invalid interpolation syntax: trailing '$'" := by
  decide

theorem witness_lone_dollar_emits_nothing :
    lazyStrActual "$".toList = .ok [.interpNothing] ∧
    regularInterpSpec "$".toList = .syntaxError "invalid interpolation syntax: trailing '$'" := by
  decide

theorem control_ordinary_interpolation :
    lazyStrActual "n is $x".toList = regularInterpSpec "n is $x".toList := by
  decide

theorem LazyStrMatchesRegularInterpolationReasonable_refuted :
    ¬ LazyStrMatchesRegularInterpolationReasonable := by
  intro h
  have hlen : ReasonableInt (Int.ofNat "a\\$x".toList.length) := by decide
  have hEq := h "a\\$x".toList hlen
  have hW := witness_escaped_dollar_interpolates
  rw [hW.1, hW.2] at hEq
  cases hEq

theorem LazyStrMatchesRegularInterpolation_refuted :
    ¬ LazyStrMatchesRegularInterpolation := by
  intro h
  apply LazyStrMatchesRegularInterpolationReasonable_refuted
  intro text _
  exact h text

end LazyStrEscapedAndTrailingDollar


/-! ## Bug 7: `match(::Regex, ::AnnotatedString{SubString{String}})` (and `chopprefix`/`chopsuffix`)
crashes with `MethodError` in `_annotatedmatch` because `match(::Regex, ::SubString{String})`
returns `RegexMatch{String}` while `_annotatedmatch` requires `m::RegexMatch{S}, str::AnnotatedString{S}`
with the same `S` (and also indexes `str` with the outer parent offset `m.match.offset + 1`). -/

namespace RegexMatchAnnotatedSubString

/-- Underlying dense UTF-8 string carrier wrapped by `AnnotatedString{S}`. -/
inductive DenseStrType where
  | plainString
  | subStringOfString
  deriving DecidableEq, Repr

/-- Value of a dense string (either a `String` of length `len`, or a `SubString{String}`
spanning `offset .. offset + len` inside an outer `String` of length `outerLen`). -/
structure DenseStr where
  ty : DenseStrType
  outerLen : Nat
  offset : Nat
  len : Nat
  deriving DecidableEq, Repr

def validDenseStr (s : DenseStr) : Prop :=
  (s.ty = .plainString → s.offset = 0 ∧ s.outerLen = s.len) ∧
  s.offset + s.len ≤ s.outerLen

/-- Match result returned by `match(re::Regex, str::DenseUTF8String)` (`base/regex.jl:430-454`).
Lines 442-446 set `T = str isa SubString ? typeof(str) : SubString{typeof(str)}`, so for both
`String` and `SubString{String}` the returned match is `RegexMatch{String}`, and `mat.offset`
is `str.offset + relOffset` (offset into the root `String`, NOT relative to `str`). -/
structure DenseRegexMatch where
  matchParamTy : DenseStrType -- always `.plainString` (`RegexMatch{String}`)
  matOffsetInRoot : Nat
  matNcodeunits : Nat
  relOffset1Based : Nat
  deriving DecidableEq, Repr

inductive AnnotatedMatchOutcome where
  | ok (subOffsetInAnnotated : Nat) (subLen : Nat)
  | methodError (matchTy : DenseStrType) (annotTy : DenseStrType)
  | oobRawSubstring (firstIdx : Nat) (nCodeunits : Nat) (annotLen : Nat)
  deriving DecidableEq, Repr

/-!
Julia source: base/regex.jl:441-478 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
    mat = SubString(str, unsafe_load(p, 1)+1, prevind(str, unsafe_load(p, 2)+1))
    T = if str isa SubString
        typeof(str)
    else
        SubString{typeof(str)}
    end
    ...
function _annotatedmatch(m::RegexMatch{S}, str::AnnotatedString{S}) where {S<:AbstractString}
    RegexMatch{AnnotatedString{S}}(
        (@inbounds raw_substring(str, m.match.offset + 1, m.match.ncodeunits)),
        Union{Nothing,SubString{AnnotatedString{S}}}[
            if !isnothing(cap)
                (@inbounds raw_substring(str, cap.offset + 1, cap.ncodeunits))
            end for cap in m.captures],
        m.offset, m.offsets, m.regex)
end

function match(re::Regex, str::AnnotatedString)
    m = match(re, str.string)
    if !isnothing(m)
        _annotatedmatch(m, str)
    end
end
```
When `str` is `AnnotatedString{SubString{String}}`, `match(re, str.string)` produces a
`RegexMatch{String}` (since `SubString(sub::SubString{String}, ...)` flattens to
`SubString{String}`), which fails `_annotatedmatch(m::RegexMatch{S}, str::AnnotatedString{S})`
with `MethodError`. Even if the signature were widened without adjusting `m.match.offset`,
`m.match.offset + 1` is measured from the root `String` rather than `str`, exceeding
`ncodeunits(str)` under `@inbounds raw_substring`.
-/
def denseMatchResult (s : DenseStr) (relStart0 matchLen : Nat) : DenseRegexMatch :=
  { matchParamTy := .plainString
    matOffsetInRoot := s.offset + relStart0
    matNcodeunits := matchLen
    relOffset1Based := relStart0 + 1 }

def matchAnnotatedActual (s : DenseStr) (relStart0 matchLen : Nat) : AnnotatedMatchOutcome :=
  let m := denseMatchResult s relStart0 matchLen
  if m.matchParamTy != s.ty then
    .methodError m.matchParamTy s.ty
  else
    let firstIdx := m.matOffsetInRoot + 1
    if firstIdx + m.matNcodeunits - 1 > s.len then
      .oobRawSubstring firstIdx m.matNcodeunits s.len
    else
      .ok m.matOffsetInRoot m.matNcodeunits

/-- Expected result of `match(re, AnnotatedString(s))` when `re` matches slice
`relStart0 .. relStart0 + matchLen` inside `s`: always succeeds with a `SubString`
at offset `relStart0` and length `matchLen` inside the `AnnotatedString`. -/
def matchAnnotatedSpec (relStart0 matchLen : Nat) : AnnotatedMatchOutcome :=
  .ok relStart0 matchLen

/-- General public-API property: `match(re, AnnotatedString(s))` succeeds for every valid
`DenseUTF8String` carrier `s` (both `String` and `SubString{String}`) and every in-bounds match. -/
def MatchAnnotatedDenseStrSucceeds : Prop :=
  ∀ (s : DenseStr) (relStart0 matchLen : Nat),
    validDenseStr s →
    matchLen ≥ 1 →
    relStart0 + matchLen ≤ s.len →
    matchAnnotatedActual s relStart0 matchLen = matchAnnotatedSpec relStart0 matchLen

/-- Reasonable-input tier: restrict string dimensions to `ReasonableInt`. -/
def MatchAnnotatedDenseStrSucceedsReasonable : Prop :=
  ∀ (s : DenseStr) (relStart0 matchLen : Nat),
    validDenseStr s →
    matchLen ≥ 1 →
    relStart0 + matchLen ≤ s.len →
    ReasonableInt (Int.ofNat s.outerLen) →
    ReasonableInt (Int.ofNat s.offset) →
    ReasonableInt (Int.ofNat s.len) →
    matchAnnotatedActual s relStart0 matchLen = matchAnnotatedSpec relStart0 matchLen

def subAbcdef56 : DenseStr :=
  { ty := .subStringOfString, outerLen := 6, offset := 4, len := 2 }

theorem witness_annotated_substring_methoderror :
    matchAnnotatedActual subAbcdef56 0 1 = .methodError .plainString .subStringOfString ∧
    matchAnnotatedSpec 0 1 = .ok 0 1 := by
  decide

theorem control_annotated_plain_string :
    let plainEf : DenseStr := { ty := .plainString, outerLen := 2, offset := 0, len := 2 }
    matchAnnotatedActual plainEf 0 1 = matchAnnotatedSpec 0 1 := by
  decide

theorem MatchAnnotatedDenseStrSucceedsReasonable_refuted :
    ¬ MatchAnnotatedDenseStrSucceedsReasonable := by
  intro h
  have hv : validDenseStr subAbcdef56 := by
    refine ⟨?_, by decide⟩
    intro hEq
    cases hEq
  have hml : (1 : Nat) ≥ 1 := by omega
  have hbd : 0 + 1 ≤ subAbcdef56.len := by decide
  have hr1 : ReasonableInt (Int.ofNat subAbcdef56.outerLen) := by decide
  have hr2 : ReasonableInt (Int.ofNat subAbcdef56.offset) := by decide
  have hr3 : ReasonableInt (Int.ofNat subAbcdef56.len) := by decide
  have hEq := h subAbcdef56 0 1 hv hml hbd hr1 hr2 hr3
  have hW := witness_annotated_substring_methoderror
  rw [hW.1, hW.2] at hEq
  cases hEq

theorem MatchAnnotatedDenseStrSucceeds_refuted : ¬ MatchAnnotatedDenseStrSucceeds := by
  intro h
  apply MatchAnnotatedDenseStrSucceedsReasonable_refuted
  intro s relStart0 matchLen hv hml hbd _ _ _
  exact h s relStart0 matchLen hv hml hbd

end RegexMatchAnnotatedSubString


/-! ## Bug 8: `REPL.StylingPasses.merge_annotations` initializes `result = AnnotatedString(annotated_strings[1])`
(copying the first pass's annotations) and then iterates `for source in annotated_strings` starting at index 1,
duplicating every annotation from the first styling pass (such as `SyntaxHighlightPass`) twice! -/

namespace ReplStylingPassesMergeAnnotationsDuplicates

structure Annot where
  lo : Nat
  hi : Nat
  label : String
  val : String
  deriving DecidableEq, Repr

structure ModelAnnotatedString where
  text : String
  annots : List Annot
  deriving DecidableEq, Repr

/-!
Julia source: stdlib/REPL/src/StylingPasses.jl:26-38 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function merge_annotations(annotated_strings::Vector{<:AnnotatedString})
    isempty(annotated_strings) && return AnnotatedString("")

    result = AnnotatedString(annotated_strings[1])

    for source in annotated_strings
        for ann in annotations(source)
            annotate!(result, ann.region, ann.label, ann.value)
        end
    end

    return result
end
```
Because `AnnotatedString(annotated_strings[1])` already preserves `annotated_strings[1].annotations`,
and the loop iterates over ALL `source in annotated_strings` (starting at index 1 instead of 2),
every annotation in `annotated_strings[1]` appears twice in `result.annotations`.
-/
def mergeAnnotationsActual (xs : List ModelAnnotatedString) : ModelAnnotatedString :=
  match xs with
  | [] => { text := "", annots := [] }
  | first :: _ =>
      let added := xs.foldl (fun acc src => acc ++ src.annots) []
      { text := first.text, annots := first.annots ++ added }

/-- Expected behavior of `merge_annotations`: combine the annotations of each pass once in order,
preserving the underlying text and satisfying `merge_annotations([s]) == s`. -/
def mergeAnnotationsSpec (xs : List ModelAnnotatedString) : ModelAnnotatedString :=
  match xs with
  | [] => { text := "", annots := [] }
  | first :: _ =>
      let added := xs.foldl (fun acc src => acc ++ src.annots) []
      { text := first.text, annots := added }

/-- General public-API property: `merge_annotations` preserves each input pass's annotations once
in order (in particular `merge_annotations([s]) = s` and `length(annotations(merge(xs))) = sum lengths`). -/
def MergeAnnotationsNoDuplication : Prop :=
  ∀ xs : List ModelAnnotatedString,
    mergeAnnotationsActual xs = mergeAnnotationsSpec xs

/-- Reasonable-input tier: restrict list and annotation counts to `ReasonableInt`. -/
def MergeAnnotationsNoDuplicationReasonable : Prop :=
  ∀ xs : List ModelAnnotatedString,
    ReasonableInt (Int.ofNat xs.length) →
    (∀ s ∈ xs, ReasonableInt (Int.ofNat s.annots.length)) →
    mergeAnnotationsActual xs = mergeAnnotationsSpec xs

def samplePass1 : ModelAnnotatedString :=
  { text := "x = 1"
    annots := [ { lo := 3, hi := 3, label := "face", val := "julia_assignment" }
              , { lo := 5, hi := 5, label := "face", val := "julia_number" } ] }

theorem witness_single_pass_doubles_annotations :
    (mergeAnnotationsActual [samplePass1]).annots.length = 4 ∧
    (mergeAnnotationsSpec [samplePass1]).annots.length = 2 := by
  decide

theorem control_empty_first_pass :
    let emptyPass : ModelAnnotatedString := { text := "x = 1", annots := [] }
    mergeAnnotationsActual [emptyPass, samplePass1] = mergeAnnotationsSpec [emptyPass, samplePass1] := by
  decide

theorem MergeAnnotationsNoDuplicationReasonable_refuted :
    ¬ MergeAnnotationsNoDuplicationReasonable := by
  intro h
  have hl : ReasonableInt (Int.ofNat ([samplePass1] : List ModelAnnotatedString).length) := by
    decide
  have ha : ∀ s ∈ ([samplePass1] : List ModelAnnotatedString),
      ReasonableInt (Int.ofNat s.annots.length) := by
    intro s hs
    simp at hs
    subst hs
    decide
  have hEq := h [samplePass1] hl ha
  have hLen := congrArg (fun m => m.annots.length) hEq
  have hW := witness_single_pass_doubles_annotations
  rw [hW.1, hW.2] at hLen
  omega

theorem MergeAnnotationsNoDuplication_refuted : ¬ MergeAnnotationsNoDuplication := by
  intro h
  apply MergeAnnotationsNoDuplicationReasonable_refuted
  intro xs _ _
  exact h xs

end ReplStylingPassesMergeAnnotationsDuplicates


/-! ## Bug 9: `REPL.LimitIO` exceeds `maxbytes`:
1. `Base.write(io::LimitIO, v::UInt8)` checks `io.n > io.maxbytes` instead of `io.n >= io.maxbytes`,
   allowing `maxbytes + 1` bytes (including 1 byte when `maxbytes = 0`).
2. `Base.unsafe_write(limiter::LimitIO, p, nb)` writes `remaining` bytes when `remaining < nb`
   and throws `LimitIOException` WITHOUT incrementing `limiter.n`, allowing subsequent writes
   to bypass `maxbytes` completely and write unbounded output. -/

namespace ReplLimitIOMaxBytesBypass

structure LimitIOState where
  maxbytes : Int
  n : Int
  writtenTotal : Nat
  deriving DecidableEq, Repr

inductive WriteOp where
  | writeByte
  | unsafeWrite (nb : Nat)
  deriving DecidableEq, Repr

/-!
Julia source: stdlib/REPL/src/REPL.jl:590-616 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function Base.write(io::LimitIO, v::UInt8)
    io.n > io.maxbytes && throw(LimitIOException(io.maxbytes))
    n_bytes = write(io.io, v)
    io.n += n_bytes
    return n_bytes
end

function Base.unsafe_write(limiter::LimitIO, p::Ptr{UInt8}, nb::UInt)
    # already exceeded? throw
    limiter.n > limiter.maxbytes && throw(LimitIOException(limiter.maxbytes))
    remaining = limiter.maxbytes - limiter.n # >= 0

    # Not enough bytes left; we will print up to the limit, then throw
    if remaining < nb
        if remaining > 0
            Base.unsafe_write(limiter.io, p, remaining)
        end
        throw(LimitIOException(limiter.maxbytes))
    end

    # We won't hit the limit so we'll write the full `nb` bytes
    bytes_written = Base.unsafe_write(limiter.io, p, nb)::Union{Int,UInt}
    limiter.n += bytes_written
    return bytes_written
end
```
-/
def stepActual (st : LimitIOState) (op : WriteOp) : LimitIOState × Bool :=
  match op with
  | .writeByte =>
      if st.n > st.maxbytes then
        (st, true)
      else
        ({ st with n := st.n + 1, writtenTotal := st.writtenTotal + 1 }, false)
  | .unsafeWrite nb =>
      if st.n > st.maxbytes then
        (st, true)
      else
        let remaining : Int := st.maxbytes - st.n
        if remaining < Int.ofNat nb then
          let added : Nat := if remaining > 0 then remaining.toNat else 0
          -- BUG: `limiter.n` is NOT updated when writing `remaining` bytes before throwing!
          ({ st with writtenTotal := st.writtenTotal + added }, true)
        else
          ({ st with n := st.n + Int.ofNat nb, writtenTotal := st.writtenTotal + nb }, false)

def runOpsActual (maxbytes : Nat) (ops : List WriteOp) : LimitIOState :=
  ops.foldl (fun st op => (stepActual st op).1)
    { maxbytes := Int.ofNat maxbytes, n := 0, writtenTotal := 0 }

/-- General public-API property: a `LimitIO(io, maxbytes)` never writes more than `maxbytes`
bytes to its underlying stream across any sequence of `write` and `unsafe_write` calls. -/
def LimitIONeverExceedsMaxBytes : Prop :=
  ∀ (maxbytes : Nat) (ops : List WriteOp),
    (runOpsActual maxbytes ops).writtenTotal ≤ maxbytes

/-- Reasonable-input tier: restrict `maxbytes`, operation count, and write lengths to `ReasonableInt`. -/
def LimitIONeverExceedsMaxBytesReasonable : Prop :=
  ∀ (maxbytes : Nat) (ops : List WriteOp),
    ReasonableInt (Int.ofNat maxbytes) →
    ReasonableInt (Int.ofNat ops.length) →
    (∀ op ∈ ops, match op with | .writeByte => True | .unsafeWrite nb => ReasonableInt (Int.ofNat nb)) →
    (runOpsActual maxbytes ops).writtenTotal ≤ maxbytes

theorem witness_write_byte_exceeds_zero_limit :
    (runOpsActual 0 [.writeByte]).writtenTotal = 1 := by
  decide

theorem witness_write_bytes_exceeds_limit_by_one :
    (runOpsActual 3 [.writeByte, .writeByte, .writeByte, .writeByte]).writtenTotal = 4 := by
  decide

theorem witness_unsafe_write_unbounded_bypass :
    (runOpsActual 5 [.unsafeWrite 6, .unsafeWrite 6, .unsafeWrite 6]).writtenTotal = 15 := by
  decide

theorem control_within_limit :
    (runOpsActual 5 [.unsafeWrite 3, .unsafeWrite 2]).writtenTotal = 5 := by
  decide

theorem LimitIONeverExceedsMaxBytesReasonable_refuted :
    ¬ LimitIONeverExceedsMaxBytesReasonable := by
  intro h
  have hm : ReasonableInt (Int.ofNat 5) := by decide
  have hl : ReasonableInt (Int.ofNat ([WriteOp.unsafeWrite 6, .unsafeWrite 6, .unsafeWrite 6]).length) := by
    decide
  have ho : ∀ op ∈ ([WriteOp.unsafeWrite 6, .unsafeWrite 6, .unsafeWrite 6]),
      match op with | .writeByte => True | .unsafeWrite nb => ReasonableInt (Int.ofNat nb) := by
    intro op hop
    simp at hop
    rcases hop with rfl | rfl | rfl <;> decide
  have hLe := h 5 [.unsafeWrite 6, .unsafeWrite 6, .unsafeWrite 6] hm hl ho
  rw [witness_unsafe_write_unbounded_bypass] at hLe
  omega

theorem LimitIONeverExceedsMaxBytes_refuted : ¬ LimitIONeverExceedsMaxBytes := by
  intro h
  apply LimitIONeverExceedsMaxBytesReasonable_refuted
  intro maxbytes ops _ _ _
  exact h maxbytes ops

end ReplLimitIOMaxBytesBypass


/-! ## Bug 10: `Markdown.html` prints `Footnote.id` without HTML escaping in both
`<p class="footnote-title">...</p>` (`html(::IO, ::Footnote)`) and inline footnote links
`[...]` (`htmlinline(::IO, ::Footnote)`), even though it escapes `f.id` inside `id="..."` / `href="..."`! -/

namespace MarkdownHtmlFootnoteIdUnescaped

/-- Model of `Markdown.htmlesc` (`stdlib/Markdown/src/render/html.jl:46-48`). -/
def htmlescChars : List Char → List Char
  | [] => []
  | '<' :: rest => ['&', 'l', 't', ';'] ++ htmlescChars rest
  | '>' :: rest => ['&', 'g', 't', ';'] ++ htmlescChars rest
  | '"' :: rest => ['&', 'q', 'u', 'o', 't', ';'] ++ htmlescChars rest
  | '&' :: rest => ['&', 'a', 'm', 'p', ';'] ++ htmlescChars rest
  | c :: rest => c :: htmlescChars rest

/-!
Julia source: stdlib/Markdown/src/render/html.jl:112-119, 214-218 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function html(io::IO, f::Footnote)
    withtag(io, :div, :class => "footnote", :id => "footnote-$(f.id)") do
        withtag(io, :p, :class => "footnote-title") do
            print(io, f.id)
        end
        html(io, f.text)
    end
end
...
function htmlinline(io::IO, f::Footnote)
    withtag(io, :a, :href => "#footnote-$(f.id)", :class => "footnote") do
        print(io, "[", f.id, "]")
    end
end
```
Notice `withtag` escapes `:id => "footnote-$(f.id)"` and `:href => "#footnote-$(f.id)"` via
`htmlesc`, whereas the visible inner text uses raw `print(io, f.id)` and `print(io, "[", f.id, "]")`!
-/
def footnoteTitleContentActual (fid : List Char) : List Char :=
  fid

def footnoteInlineContentActual (fid : List Char) : List Char :=
  '[' :: fid ++ [']']

def footnoteTitleContentSpec (fid : List Char) : List Char :=
  htmlescChars fid

def footnoteInlineContentSpec (fid : List Char) : List Char :=
  '[' :: htmlescChars fid ++ [']']

/-- General public-API property: `Markdown.html` escapes HTML metacharacters in `Footnote.id`
consistently in both the title and inline footnote text (matching `withtag` attribute escaping). -/
def MarkdownHtmlFootnoteEscapesId : Prop :=
  ∀ fid : List Char,
    footnoteTitleContentActual fid = footnoteTitleContentSpec fid ∧
    footnoteInlineContentActual fid = footnoteInlineContentSpec fid

/-- Reasonable-input tier: restrict footnote id length to `ReasonableInt`. -/
def MarkdownHtmlFootnoteEscapesIdReasonable : Prop :=
  ∀ fid : List Char,
    ReasonableInt (Int.ofNat fid.length) →
    footnoteTitleContentActual fid = footnoteTitleContentSpec fid ∧
    footnoteInlineContentActual fid = footnoteInlineContentSpec fid

theorem witness_footnote_raw_html_tag :
    let fid := ['<', 'b', '>', '1', '<', '/', 'b', '>']
    footnoteTitleContentActual fid = ['<', 'b', '>', '1', '<', '/', 'b', '>'] ∧
    footnoteTitleContentSpec fid ≠ ['<', 'b', '>', '1', '<', '/', 'b', '>'] ∧
    footnoteInlineContentActual fid ≠ footnoteInlineContentSpec fid := by
  decide

theorem control_alphanumeric_footnote :
    let fid := ['1']
    footnoteTitleContentActual fid = footnoteTitleContentSpec fid ∧
    footnoteInlineContentActual fid = footnoteInlineContentSpec fid := by
  decide

theorem MarkdownHtmlFootnoteEscapesIdReasonable_refuted :
    ¬ MarkdownHtmlFootnoteEscapesIdReasonable := by
  intro h
  let fid : List Char := ['<', 'b', '>', '1', '<', '/', 'b', '>']
  have hl : ReasonableInt (Int.ofNat fid.length) := by decide
  have hRes := h fid hl
  have hTitle := hRes.1
  have hW := witness_footnote_raw_html_tag
  exact hW.2.1 (hTitle.symm.trans hW.1)

theorem MarkdownHtmlFootnoteEscapesId_refuted : ¬ MarkdownHtmlFootnoteEscapesId := by
  intro h
  apply MarkdownHtmlFootnoteEscapesIdReasonable_refuted
  intro fid _
  exact h fid

end MarkdownHtmlFootnoteIdUnescaped

end JuliaLean.Proofs.Bugs.ReplAndMarkdown
