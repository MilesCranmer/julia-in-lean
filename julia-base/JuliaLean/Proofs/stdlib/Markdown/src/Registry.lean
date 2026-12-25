import JuliaLean.Reasonable
import JuliaLean.Core
import JuliaLean.Registry.Types
import JuliaLean.stdlib.Markdown.src.parse.util
import JuliaLean.stdlib.Markdown.src.parse.parse
import JuliaLean.stdlib.Markdown.src.Common.inline
import JuliaLean.stdlib.Markdown.src.IPython.IPython
import JuliaLean.stdlib.Markdown.src.Common.block
import JuliaLean.stdlib.Markdown.src.GitHub.GitHub
import JuliaLean.stdlib.Markdown.src.render.latex
import JuliaLean.stdlib.Markdown.src.render.rst
import JuliaLean.Proofs.stdlib.Markdown.src.Common.block.Claims
import JuliaLean.Proofs.stdlib.Markdown.src.GitHub.GitHub.Claims
import JuliaLean.Proofs.stdlib.Markdown.src.render.plain.Claims
import JuliaLean.Proofs.stdlib.Markdown.src.render.html.Claims
import JuliaLean.Proofs.stdlib.Markdown.src.IPython.IPython.Claims
import JuliaLean.Proofs.stdlib.Markdown.src.render.latex.Claims
import JuliaLean.Proofs.stdlib.Markdown.src.render.rst.Claims
import JuliaLean.Proofs.stdlib.Markdown.src.Common.block.Refutations
import JuliaLean.Proofs.stdlib.Markdown.src.GitHub.GitHub.Refutations
import JuliaLean.Proofs.stdlib.Markdown.src.render.plain.Refutations
import JuliaLean.Proofs.stdlib.Markdown.src.render.html.Refutations
import JuliaLean.Proofs.stdlib.Markdown.src.IPython.IPython.Refutations
import JuliaLean.Proofs.stdlib.Markdown.src.render.latex.Refutations
import JuliaLean.Proofs.stdlib.Markdown.src.render.rst.Refutations
import JuliaLean.Proofs.stdlib.Markdown.src.render.html.Proven

namespace JuliaLean.Markdown

open JuliaLean.Registry

open JuliaLean JuliaLean.Reasonable

private def reasonableMarkdownBytes (bs : Bytes) : Bool := decide (ReasonableInt bs.length)

private def reasonableMarkdownByteLists (xs : List Bytes) : Bool :=
  decide (ReasonableInt xs.length) && xs.all reasonableMarkdownBytes

mutual
private def reasonableMarkdownInline : Inline → Bool
  | .text s | .latex s | .footnoteRef s | .htmlInline s | .value s => reasonableMarkdownBytes s
  | .code a b | .image a b => reasonableMarkdownBytes a && reasonableMarkdownBytes b
  | .bold xs | .italic xs | .strike xs =>
      decide (ReasonableInt xs.length) && reasonableMarkdownInlines xs
  | .link xs url =>
      decide (ReasonableInt xs.length) && reasonableMarkdownInlines xs && reasonableMarkdownBytes url
  | .lineBreak => true
private def reasonableMarkdownInlines : List Inline → Bool
  | [] => true
  | x :: xs => reasonableMarkdownInline x && reasonableMarkdownInlines xs
end

mutual
private def reasonableMarkdownBlock : Block → Bool
  | .para xs => decide (ReasonableInt xs.length) && reasonableMarkdownInlines xs
  | .header l xs =>
      decide (ReasonableInt l ∧ ReasonableInt xs.length) && reasonableMarkdownInlines xs
  | .code a b => reasonableMarkdownBytes a && reasonableMarkdownBytes b
  | .latex s | .value s => reasonableMarkdownBytes s
  | .quote bs => decide (ReasonableInt bs.length) && reasonableMarkdownBlocks bs
  | .list items k _ =>
      decide (ReasonableInt k ∧ ReasonableInt items.length) && reasonableMarkdownItems items
  | .hr => true
  | .admonition a b bs => reasonableMarkdownBytes a && reasonableMarkdownBytes b &&
      decide (ReasonableInt bs.length) && reasonableMarkdownBlocks bs
  | .footnote a bs =>
      reasonableMarkdownBytes a && decide (ReasonableInt bs.length) && reasonableMarkdownBlocks bs
  | .htmlBlock first rest => reasonableMarkdownBytes first && reasonableMarkdownByteLists rest
private def reasonableMarkdownBlocks : List Block → Bool
  | [] => true
  | b :: bs => reasonableMarkdownBlock b && reasonableMarkdownBlocks bs
private def reasonableMarkdownItems : List (List Block) → Bool
  | [] => true
  | bs :: rest => decide (ReasonableInt bs.length) && reasonableMarkdownBlocks bs &&
      reasonableMarkdownItems rest
end

def HashheaderTotalReasonable : Prop :=
  ∀ (α : Type) (inl : Bytes → α) (s : Bytes),
    reasonableMarkdownBytes s = true →
    throwsJl (runOn (hashheader (fun b => .ok (inl b))) s) = false

theorem HashheaderTotalReasonable_weaken : HashheaderTotal → HashheaderTotalReasonable := by
  intro h α inl s _
  exact h α inl s

theorem HashheaderTotalReasonable_refuted : ¬ HashheaderTotalReasonable := by
  intro h
  have := h Unit (fun _ => ()) (bytes% "#\r") (by decide)
  revert this
  decide +kernel

def ListNoOverflowReasonable : Prop :=
  ∀ (doc : Bytes → Unit) (s : Bytes),
    reasonableMarkdownBytes s = true →
    errIs .overflowError (runOn (listP (fun b => .ok (doc b))) s) = false

theorem ListNoOverflowReasonable_weaken : ListNoOverflow → ListNoOverflowReasonable := by
  intro h doc s _
  exact h doc s

theorem ListNoOverflowReasonable_refuted : ¬ ListNoOverflowReasonable := by
  intro h
  have := h (fun _ => ()) (bytes% "12345678901234567890. item") (by decide)
  revert this
  decide +kernel

def ListNoArgumentErrorReasonable : Prop :=
  ∀ (doc : Bytes → Unit) (s : Bytes),
    reasonableMarkdownBytes s = true →
    errIs .argumentError (runOn (listP (fun b => .ok (doc b))) s) = false

theorem ListNoArgumentErrorReasonable_weaken : ListNoArgumentError → ListNoArgumentErrorReasonable := by
  intro h doc s _
  exact h doc s

theorem ListNoArgumentErrorReasonable_refuted : ¬ ListNoArgumentErrorReasonable := by
  intro h
  have := h (fun _ => ()) (bytes% "۱. item") (by decide)
  revert this
  decide +kernel

def GithubParagraphTotalReasonable : Prop :=
  ∀ (brk : M Bool) (inl : Bytes → Unit),
    (∀ st, ∃ r, brk.run st = .ok r) →
    ∀ s,
    reasonableMarkdownBytes s = true → throwsJl (runOn (githubParagraph brk (fun b => .ok (inl b))) s) = false

theorem GithubParagraphTotalReasonable_weaken : GithubParagraphTotal → GithubParagraphTotalReasonable := by
  intro h brk inl hbrk s _
  exact h brk inl hbrk s

theorem GithubParagraphTotalReasonable_refuted : ¬ GithubParagraphTotalReasonable := by
  intro h
  have := h (pure false) (fun _ => ()) (fun st => ⟨(false, st), rfl⟩) (bytes% "a\r") (by decide)
  revert this
  decide +kernel

def ListTrailingBlankTightReasonable : Prop :=
  ∀ (xs : List Bytes) (t : Bytes),
    reasonableMarkdownByteLists xs = true → reasonableMarkdownBytes t = true → xs ≠ [] → (∀ x ∈ xs, isLetters x = true) → isLetters t = true →
    listLoose (xs.flatMap (fun x => bytes% "- " ++ x ++ [10]) ++ [10] ++ t) = false

theorem ListTrailingBlankTightReasonable_weaken : ListTrailingBlankTight → ListTrailingBlankTightReasonable := by
  intro h xs t _ _
  exact h xs t

theorem ListTrailingBlankTightReasonable_refuted : ¬ ListTrailingBlankTightReasonable := by
  intro h
  have := h [bytes% "a", bytes% "b"] (bytes% "Text") (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this
  decide +kernel

def PlainLooseListReasonable : Prop :=
  ∀ (xs : List Bytes),
    reasonableMarkdownByteLists xs = true → 2 ≤ xs.length → (∀ x ∈ xs, isLetters x = true) →
    listLoose (plain [.list (xs.map fun x => [.para [.text x]]) (-1) true]) = true

theorem PlainLooseListReasonable_weaken : PlainLooseList → PlainLooseListReasonable := by
  intro h xs _
  exact h xs

theorem PlainLooseListReasonable_refuted : ¬ PlainLooseListReasonable := by
  intro h
  have := h [bytes% "a", bytes% "b"] (by decide) (by decide) (by decide)
  revert this
  decide +kernel

def HtmlTextEscapedReasonable : Prop :=
  ∀ (styled : Bytes → Bytes) (md : List Block),
    ReasonableInt md.length → reasonableMarkdownBlocks md = true → blocksOk false md = true →
    tagSafe (html styled md) = true

theorem HtmlTextEscapedReasonable_weaken : HtmlTextEscaped → HtmlTextEscapedReasonable := by
  intro h styled md _ _
  exact h styled md

theorem HtmlTextEscapedReasonable_refuted : ¬ HtmlTextEscapedReasonable := by
  intro h
  have := h id [.admonition (bytes% "warning") (bytes% "x < y") []]
    (by decide) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

def HtmlOrderedStartReasonable : Prop :=
  ∀ (styled : Bytes → Bytes) (items : List (List Block)) (k : Int) (loose : Bool),
    ReasonableInt items.length → reasonableMarkdownItems items = true → ReasonableInt k → 0 ≤ k →
    let out := html styled [.list items k loose]
    (bytes% "<ol start=\"" ++ intString k ++ bytes% "\">").isPrefixOf out ||
      (k == 1 && (bytes% "<ol>").isPrefixOf out)

theorem HtmlOrderedStartReasonable_weaken : HtmlOrderedStart → HtmlOrderedStartReasonable := by
  intro h styled items k loose _ _ _
  exact h styled items k loose

theorem HtmlOrderedStartReasonable_refuted : ¬ HtmlOrderedStartReasonable := by
  intro h
  have := h id [[.para [.text (bytes% "zero")]], [.para [.text (bytes% "one")]]] 0 false
    (by decide) (by decide) (by decide) (by decide)
  revert this
  decide +kernel

def PlainTextRoundtripReasonable : Prop :=
  ∀ (isword : Nat → Bool) (t : Bytes),
    reasonableMarkdownBytes t = true →
    (match runOn (asteriskItalic isword) (plain [.para [.text t]]) with
     | .ok (none, _) => true
     | _ => false) = true

theorem PlainTextRoundtripReasonable_weaken : PlainTextRoundtrip → PlainTextRoundtripReasonable := by
  intro h isword t _
  exact h isword t

theorem PlainTextRoundtripReasonable_refuted : ¬ PlainTextRoundtripReasonable := by
  intro h
  have := h (fun _ => false) (bytes% "*not emphasis*") (by decide)
  revert this
  decide +kernel

def PlainDisplayMathReasonable : Prop :=
  ∀ (isword : Nat → Bool) (f : Bytes),
    reasonableMarkdownBytes f = true → ¬ 10 ∈ f →
    let p := plain [.latex f]
    ((match runOn (blocktex isword) p with | .ok (some g, _) => g == f | _ => false) ||
     (match runOn fencedcode p with | .ok (some (.latex g), _) => g == f | _ => false)) = true

theorem PlainDisplayMathReasonable_weaken : PlainDisplayMath → PlainDisplayMathReasonable := by
  intro h isword f _
  exact h isword f

theorem PlainDisplayMathReasonable_refuted : ¬ PlainDisplayMathReasonable := by
  intro h
  have := h (fun _ => false) (bytes% "x^2") (by decide) (by decide)
  revert this
  decide +kernel

def BlocktexInlineDollarReasonable : Prop :=
  ∀ (isword : Nat → Bool) (s : Bytes),
    reasonableMarkdownBytes s = true →
    (match runOn (blocktex isword) s with
     | .ok (some _, st) => ((st.data.drop st.pos).takeWhile (· != 10)).all isWhitespace
     | _ => true) = true

theorem BlocktexInlineDollarReasonable_weaken : BlocktexInlineDollar → BlocktexInlineDollarReasonable := by
  intro h isword s _
  exact h isword s

theorem BlocktexInlineDollarReasonable_refuted : ¬ BlocktexInlineDollarReasonable := by
  intro h
  have := h (fun _ => false) (bytes% "$x$ is positive") (by decide)
  revert this
  decide +kernel

def PlainCodeSpanReasonable : Prop :=
  ∀ (c : Bytes),
    reasonableMarkdownBytes c = true → strip c = c → ¬ 10 ∈ c →
    (match runOn inlineCode (plainInline (.code [] c)) with
     | .ok (some (.code l c'), _) => l.isEmpty && c' == c
     | _ => false) = true

theorem PlainCodeSpanReasonable_weaken : PlainCodeSpan → PlainCodeSpanReasonable := by
  intro h c _
  exact h c

theorem PlainCodeSpanReasonable_refuted : ¬ PlainCodeSpanReasonable := by
  intro h
  have := h [] (by decide) (by decide) (by decide)
  revert this
  decide +kernel

def LatexTotalReasonable : Prop :=
  ∀ (styled : Bytes → Bytes) (md : List Block),
    ReasonableInt md.length → reasonableMarkdownBlocks md = true → isMethodError (latex styled md) = false

theorem LatexTotalReasonable_weaken : LatexTotal → LatexTotalReasonable := by
  intro h styled md _ _
  exact h styled md

theorem LatexTotalReasonable_refuted : ¬ LatexTotalReasonable := by
  intro h
  have := h id [.para [.text (bytes% "The answer is "), .value (bytes% "42"), .text (bytes% ".")]]
    (by decide) (by decide)
  revert this
  decide +kernel

def RstTotalReasonable : Prop :=
  ∀ (styled : Bytes → Bytes) (md : List Block),
    ReasonableInt md.length → reasonableMarkdownBlocks md = true → isMethodError (rst styled md) = false

theorem RstTotalReasonable_weaken : RstTotal → RstTotalReasonable := by
  intro h styled md _ _
  exact h styled md

theorem RstTotalReasonable_refuted : ¬ RstTotalReasonable := by
  intro h
  have := h id [.para [.image (bytes% "image.png") (bytes% "alt text")]] (by decide) (by decide)
  revert this
  decide +kernel

def LatexHeaderCommandsReasonable : Prop :=
  ∀ (styled : Bytes → Bytes) (l : Nat) (xs : List Inline),
    ReasonableInt l → ReasonableInt xs.length → reasonableMarkdownInlines xs = true → 1 ≤ l → l ≤ 6 →
    (match latex styled [.header l xs] with
     | .ok out => latexSections.any fun c => ([92] ++ c ++ [123]).isPrefixOf out
     | .error _ => true) = true

theorem LatexHeaderCommandsReasonable_weaken : LatexHeaderCommands → LatexHeaderCommandsReasonable := by
  intro h styled l xs _ _ _
  exact h styled l xs

theorem LatexHeaderCommandsReasonable_refuted : ¬ LatexHeaderCommandsReasonable := by
  intro h
  have := h id 6 [.text (bytes% "Title")] (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this
  decide +kernel

def LatexTextEscapedReasonable : Prop :=
  ∀ (styled : Bytes → Bytes) (cat title : Bytes),
    reasonableMarkdownBytes cat = true → reasonableMarkdownBytes title = true →
    (match latex styled [.admonition cat title []] with
     | .ok out => occursIn (latexesc title) out
     | .error _ => true) = true

theorem LatexTextEscapedReasonable_weaken : LatexTextEscaped → LatexTextEscapedReasonable := by
  intro h styled cat title _ _
  exact h styled cat title

theorem LatexTextEscapedReasonable_refuted : ¬ LatexTextEscapedReasonable := by
  intro h
  have := h id (bytes% "note") (bytes% "50% of x_1") (by decide) (by decide)
  revert this
  decide +kernel


/-- Registry entries of this area. -/
def entries : List Entry := [
  -- refuted: the parser throws
  { id := "markdown-hashheader-cr-eof", juliaFile := "stdlib/Markdown/src/Common/block.jl"
    juliaFns := ["Markdown.hashheader"]
    statement := "hashheader throws no exception on any input (given an inline parser that does not throw)."
    source := "invariant (Markdown.parse accepts every string); stdlib/Markdown/src/Markdown.jl:63-70", status := .refuted
    prop := ``HashheaderTotal, thm := some ``hashheaderTotal_refuted
    rprop := some ``HashheaderTotalReasonable
    rweaken := some ``HashheaderTotalReasonable_weaken
    rstatus := .refuted
    rthm := some ``HashheaderTotalReasonable_refuted
    issue := "none found (queries: Markdown EOFError, Markdown carriage return, Markdown CRLF, hashheader)"
    notes := "Markdown.parse(\"#\\r\") throws EOFError on master: Common/block.jl:63-64 peeks after '\\r' without an eof check. Regression from #60708; 1.13.2 returns a paragraph." },
  { id := "markdown-github-paragraph-cr-eof", juliaFile := "stdlib/Markdown/src/GitHub/GitHub.jl"
    juliaFns := ["Markdown.github_paragraph"]
    statement := "github_paragraph throws no exception on any input (given breaking and inline parsers that do not throw)."
    source := "invariant (Markdown.parse accepts every string); stdlib/Markdown/src/Markdown.jl:63-70", status := .refuted
    prop := ``GithubParagraphTotal, thm := some ``githubParagraphTotal_refuted
    rprop := some ``GithubParagraphTotalReasonable
    rweaken := some ``GithubParagraphTotalReasonable_weaken
    rstatus := .refuted
    rthm := some ``GithubParagraphTotalReasonable_refuted
    issue := "none found (queries: Markdown EOFError, github_paragraph, Markdown carriage return, Markdown CRLF)"
    notes := "Markdown.parse(\"a\\r\", flavor = :github) throws EOFError on master (GitHub/GitHub.jl:12-13). 1.13.2 returns a paragraph." },
  { id := "markdown-list-number-overflow", juliaFile := "stdlib/Markdown/src/Common/block.jl"
    juliaFns := ["Markdown.list"]
    statement := "list throws no OverflowError on any input."
    source := "invariant (Markdown.parse accepts every string); CommonMark 0.31 5.2 (at most 9 digits)", status := .refuted
    prop := ``ListNoOverflow, thm := some ``listNoOverflow_refuted
    rprop := some ``ListNoOverflowReasonable
    rweaken := some ``ListNoOverflowReasonable_weaken
    rstatus := .refuted
    rthm := some ``ListNoOverflowReasonable_refuted
    issue := "none found (queries: Markdown list overflow, Markdown OverflowError, Markdown ordered list number, NUM_OR_BULLETS)"
    notes := "Markdown.parse(\"12345678901234567890. item\") throws OverflowError: Base.parse(Int, ...) on an unbounded \\d+ run (Common/block.jl:316, 331). Both versions." },
  { id := "markdown-list-unicode-digit", juliaFile := "stdlib/Markdown/src/Common/block.jl"
    juliaFns := ["Markdown.list"]
    statement := "list throws no ArgumentError on any input."
    source := "invariant (Markdown.parse accepts every string); CommonMark 0.31 5.2 (ASCII digits)", status := .refuted
    prop := ``ListNoArgumentError, thm := some ``listNoArgumentError_refuted
    rprop := some ``ListNoArgumentErrorReasonable
    rweaken := some ``ListNoArgumentErrorReasonable_weaken
    rstatus := .refuted
    rthm := some ``ListNoArgumentErrorReasonable_refuted
    issue := "none found (queries: Markdown list, Markdown ordered list, Markdown ArgumentError, invalid base 10 digit, Markdown unicode, Markdown Persian, Markdown digit)"
    notes := "Markdown.parse(\"۱. item\") and (\"１. item\") throw ArgumentError: PCRE \\d under UCP matches every Nd digit (ndRanges, read off PCRE on master), Base.parse(Int) accepts only ASCII. Both versions." },
  -- refuted: list structure
  { id := "markdown-list-trailing-blank-loose", juliaFile := "stdlib/Markdown/src/Common/block.jl"
    juliaFns := ["Markdown.list"]
    statement := "A list of one-word items followed by a blank line and a paragraph is parsed as a tight list."
    source := "CommonMark 0.31 5.3 (tight and loose lists), implemented by #60676", status := .refuted
    prop := ``ListTrailingBlankTight, thm := some ``listTrailingBlankTight_refuted
    rprop := some ``ListTrailingBlankTightReasonable
    rweaken := some ``ListTrailingBlankTightReasonable_weaken
    rstatus := .refuted
    rthm := some ``ListTrailingBlankTightReasonable_refuted
    issue := "related #60676 (merged), #22076 (closed); none found for this case (queries: loose list, tight list, Markdown loose, Markdown tight)"
    notes := "\"- a\\n- b\\n\\nText\" gives loose = true on master: the blank line that ends the list sets list.loose (Common/block.jl:350-352). 1.13.2 sets loose = false here." },
  { id := "markdown-plain-loose-list", juliaFile := "stdlib/Markdown/src/render/plain.jl"
    juliaFns := ["Markdown.plain(::IO, ::Markdown.List)"]
    statement := "plain prints a loose list so that list reads it back as loose."
    source := "show(io, MIME\"text/markdown\", md) = plain(io, md), render/plain.jl:170", status := .refuted
    prop := ``PlainLooseList, thm := some ``plainLooseList_refuted
    rprop := some ``PlainLooseListReasonable
    rweaken := some ``PlainLooseListReasonable_weaken
    rstatus := .refuted
    rthm := some ``PlainLooseListReasonable_refuted
    issue := "related #60676 (merged), #35917 (open); none found for this case (queries: loose list, Markdown plain, Markdown roundtripability, Markdown loose)"
    notes := "plain prints \"  * a\\n  * b\\n\" for the loose list of \"- a\\n\\n- b\". On 1.13.2 html ignores loose, so the round trip only fails on master." },
  -- refuted: HTML
  { id := "markdown-html-admonition-title", juliaFile := "stdlib/Markdown/src/render/html.jl"
    juliaFns := ["Markdown.html(::IO, ::Markdown.Admonition)"]
    statement := "In a document without raw HTML, every '<' in html output starts one of the printer's own tags."
    source := "manual (admonition titles are plain strings), stdlib/Markdown/docs/src/index.md:418; htmlinline(::String) escapes, render/html.jl:184-189", status := .refuted
    prop := ``HtmlTextEscaped, thm := some ``htmlTextEscaped_refuted
    rprop := some ``HtmlTextEscapedReasonable
    rweaken := some ``HtmlTextEscapedReasonable_weaken
    rstatus := .refuted
    rthm := some ``HtmlTextEscapedReasonable_refuted
    issue := "related #62122 (open PR, switches the title to htmlinline), #62106 (closed); none found for the escaping (queries: Markdown admonition, admonition title escape, admonition-title, Markdown html escape, Markdown escape)"
    notes := "render/html.jl:124 print(io, md.title): a title \"<script>alert(1)</script>\" is emitted as a live element. Both versions. HtmlTagSafeTitles proves this is the only leak." },
  { id := "markdown-html-ordered-start-zero", juliaFile := "stdlib/Markdown/src/render/html.jl"
    juliaFns := ["Markdown.html(::IO, ::Markdown.List)"]
    statement := "html of an ordered list with start k ≥ 0 begins with <ol start=\"k\">, or <ol> when k = 1."
    source := "List.ordered (`>= 0` is ordered and indicates the start index), Common/block.jl:305", status := .refuted
    prop := ``HtmlOrderedStart, thm := some ``htmlOrderedStart_refuted
    rprop := some ``HtmlOrderedStartReasonable
    rweaken := some ``HtmlOrderedStartReasonable_weaken
    rstatus := .refuted
    rthm := some ``HtmlOrderedStartReasonable_refuted
    issue := "none found (queries: Markdown ordered list, Markdown ordered list start 0, ol start, Markdown list start)"
    notes := "render/html.jl:131 tests ordered > 1, so a list starting at 0 renders as <ol> (numbered from 1). Both versions; manual describes start numbers as positive, so P3." },
  -- refuted: plain output does not reparse
  { id := "markdown-plain-text-unescaped", juliaFile := "stdlib/Markdown/src/render/plain.jl"
    juliaFns := ["Markdown.plaininline(::IO, ::AbstractString)"]
    statement := "asterisk_italic declines on plain of a paragraph whose only element is a text node (so the text node reparses as text)."
    source := "show(io, MIME\"text/markdown\", md) = plain(io, md), render/plain.jl:170; issue #35917", status := .refuted
    prop := ``PlainTextRoundtrip, thm := some ``plainTextRoundtrip_refuted
    rprop := some ``PlainTextRoundtripReasonable
    rweaken := some ``PlainTextRoundtripReasonable_weaken
    rstatus := .refuted
    rthm := some ``PlainTextRoundtripReasonable_refuted
    issue := "#35917 (open, same report)"
    notes := "The text *not emphasis* (from \\*not emphasis\\*) is printed verbatim and reparses as Italic. Both versions." },
  { id := "markdown-plain-display-math", juliaFile := "stdlib/Markdown/src/render/plain.jl"
    juliaFns := ["Markdown.plain(::IO, ::Markdown.LaTeX)"]
    statement := "blocktex or fencedcode reads plain of a display equation (formula without newline) back as the same formula."
    source := "show(io, MIME\"text/markdown\", md) = plain(io, md), render/plain.jl:170", status := .refuted
    prop := ``PlainDisplayMath, thm := some ``plainDisplayMath_refuted
    rprop := some ``PlainDisplayMathReasonable
    rweaken := some ``PlainDisplayMathReasonable_weaken
    rstatus := .refuted
    rthm := some ``PlainDisplayMathReasonable_refuted
    issue := "related #37334 (open, $$ must be on one line), #35917 (open)"
    notes := "plain prints $$\\nx^2\\n$$; blocktex rejects a $ run followed by whitespace (parse/util.jl:232), fencedcode needs ``` or ~~~. Both versions." },
  { id := "markdown-blocktex-inline-dollar", juliaFile := "stdlib/Markdown/src/IPython/IPython.jl"
    juliaFns := ["Markdown.blocktex"]
    statement := "When blocktex accepts, only whitespace follows the formula on its line."
    source := "manual: inline LaTeX with single $, stdlib/Markdown/docs/src/index.md:85", status := .refuted
    prop := ``BlocktexInlineDollar, thm := some ``blocktexInlineDollar_refuted
    rprop := some ``BlocktexInlineDollarReasonable
    rweaken := some ``BlocktexInlineDollarReasonable_weaken
    rstatus := .refuted
    rthm := some ``BlocktexInlineDollarReasonable_refuted
    issue := "related #37334 (open); none found (queries: Markdown dollar, inline math dollar, blocktex, Markdown math, Markdown $$)"
    notes := "\"$x$ is positive\" parses to [LaTeX(x), Paragraph(is positive)]. plain prints inline ``x`` math as $x$, so it is also hit by round trips. Both versions." },
  { id := "markdown-plain-empty-code-span", juliaFile := "stdlib/Markdown/src/render/plain.jl"
    juliaFns := ["Markdown.plaininline(::IO, ::Markdown.Code)"]
    statement := "inline_code reads plain of an inline code node back as the same code, for every stripped code text without newlines."
    source := "show(io, MIME\"text/markdown\", md) = plain(io, md), render/plain.jl:170", status := .refuted
    prop := ``PlainCodeSpan, thm := some ``plainCodeSpan_refuted
    rprop := some ``PlainCodeSpanReasonable
    rweaken := some ``PlainCodeSpanReasonable_weaken
    rstatus := .refuted
    rthm := some ``PlainCodeSpanReasonable_refuted
    issue := "related #35917 (open); none found for this case (queries: Markdown code span empty, Markdown plain, Markdown roundtripability)"
    notes := "Code(\"\", \"\") from \"a ` ` b\" is printed as ``, an unclosed two-tick opener. Both versions." },
  -- refuted: LaTeX and rst printers
  { id := "markdown-latex-printer-throws", juliaFile := "stdlib/Markdown/src/render/latex.jl"
    juliaFns := ["Markdown.latex(::IO, ::Vector)", "Markdown.latexinline(::IO, ::Vector)"]
    statement := "latex has a method for every node the parser produces (never throws MethodError)."
    source := "manual: interpolated values are rendered with show, stdlib/Markdown/docs/src/index.md:434-436; latex docstring, render/latex.jl:185-199", status := .refuted
    prop := ``LatexTotal, thm := some ``latexTotal_refuted
    rprop := some ``LatexTotalReasonable
    rweaken := some ``LatexTotalReasonable_weaken
    rstatus := .refuted
    rthm := some ``LatexTotalReasonable_refuted
    issue := "related #13760 (closed PR, missing latex fallback); none found (queries: Markdown latex, Markdown.latex, latexinline MethodError, Markdown interpolation latex)"
    notes := "latex(md\"The answer is $x.\") with x = 42 throws MethodError (both versions); on master raw HTML nodes also throw." },
  { id := "markdown-rst-printer-throws", juliaFile := "stdlib/Markdown/src/render/rst.jl"
    juliaFns := ["Markdown.rst(::IO, ::Any)", "Markdown.rstinline(::IO, ::Any)"]
    statement := "rst has a method for every node the parser produces (never throws MethodError)."
    source := "invariant (html and plain handle every node); show(io, MIME\"text/rst\", md), render/rst.jl:151", status := .refuted
    prop := ``RstTotal, thm := some ``rstTotal_refuted
    rprop := some ``RstTotalReasonable
    rweaken := some ``RstTotalReasonable_weaken
    rstatus := .refuted
    rthm := some ``RstTotalReasonable_refuted
    issue := "none found (queries: Markdown rst, Markdown.rst, rst Image, text/rst, rstinline)"
    notes := "rst of an Image throws (both versions); Strikethrough and raw HTML throw on master. The model follows the source for the \"\\\\ \" separator after code; nightly drops it because of compiler-isa-flag-loop." },
  { id := "markdown-latex-h6-invalid", juliaFile := "stdlib/Markdown/src/render/latex.jl"
    juliaFns := ["Markdown.latex(::IO, ::Markdown.Header)"]
    statement := "latex renders every header level 1-6 with a standard sectioning command."
    source := "manual lists six header levels, stdlib/Markdown/docs/src/index.md:160-169", status := .refuted
    prop := ``LatexHeaderCommands, thm := some ``latexHeaderCommands_refuted
    rprop := some ``LatexHeaderCommandsReasonable
    rweaken := some ``LatexHeaderCommandsReasonable_weaken
    rstatus := .refuted
    rthm := some ``LatexHeaderCommandsReasonable_refuted
    issue := "none found (queries: subparagraph, Markdown latex header, Markdown latex, Markdown.latex)"
    notes := "Level 6 becomes \\subsubparagraph (render/latex.jl:28), which LaTeX does not define. Both versions." },
  { id := "markdown-latex-admonition-title", juliaFile := "stdlib/Markdown/src/render/latex.jl"
    juliaFns := ["Markdown.latex(::IO, ::Markdown.Admonition)"]
    statement := "latex output of an admonition contains latexesc of its title."
    source := "manual: admonition titles are plain strings, stdlib/Markdown/docs/src/index.md:418", status := .refuted
    prop := ``LatexTextEscaped, thm := some ``latexTextEscaped_refuted
    rprop := some ``LatexTextEscapedReasonable
    rweaken := some ``LatexTextEscapedReasonable_weaken
    rstatus := .refuted
    rthm := some ``LatexTextEscapedReasonable_refuted
    issue := "related #62122 (open); none found (queries: Markdown latex escape admonition, Markdown admonition, Markdown latex, admonition title escape)"
    notes := "!!! note \"50% of x_1\" prints 50% of x_1 raw (render/latex.jl:78). Both versions." },
  -- proven
  { id := "markdown-htmlesc-sound", juliaFile := "stdlib/Markdown/src/render/html.jl"
    juliaFns := ["Markdown.htmlesc"]
    statement := "htmlesc output contains no <, > or \", and decoding &lt; &gt; &quot; &amp; recovers the input."
    source := "render/html.jl:46-48 (htmlesc), used for all text and attribute values", status := .proven
    prop := ``HtmlescSound, thm := some ``htmlescSound_proven },
  { id := "markdown-html-tag-safe-titles", juliaFile := "stdlib/Markdown/src/render/html.jl"
    juliaFns := ["Markdown.html", "Markdown.htmlinline", "Markdown.withtag"]
    statement := "In a document without raw HTML whose admonition titles contain no <, every < of html output starts one of the printer's own tags."
    source := "manual (admonition titles and text are plain strings), stdlib/Markdown/docs/src/index.md:418; render/html.jl:30-48, 184-189", status := .proven
    prop := ``HtmlTagSafeTitles, thm := some ``htmlTagSafeTitles_proven
    notes := "With markdown-html-admonition-title this shows the admonition title is the only unescaped document text. Footnote ids are printed raw but the parser only produces \\w+ ids (precondition)." }
]

end JuliaLean.Markdown
