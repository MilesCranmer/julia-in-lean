import JuliaLean.Core
import JuliaLean.Registry.Types
import JuliaLean.Reasonable
import JuliaLean.Proofs.base.strings.annotated.coverage
import JuliaLean.Proofs.base.strings.annotated_io.coverage
import JuliaLean.Proofs.base.strings.annotated_io.replacement
import JuliaLean.Proofs.base.regex.coverage
import JuliaLean.Proofs.base.strings.unicode.coverage

namespace JuliaLean.StringsCovB

open JuliaLean JuliaLean.Registry JuliaLean.Reasonable

private abbrev reasonableJStr (s : Strings.JStr) : Prop :=
  ReasonableInt (s.bytes.length : Int)

private abbrev reasonableRA (a : Ann.RA) : Prop :=
  ReasonableJInt a.lo ∧ ReasonableJInt a.hi ∧ ReasonableInt (a.label : Int) ∧
    ReasonableInt ((a.value.getD 0 : Nat) : Int)

private abbrev reasonableAnn (a : Ann.Ann) : Prop :=
  ReasonableInt (a.label : Int) ∧ ReasonableInt ((a.value.getD 0 : Nat) : Int)

private abbrev reasonableAS (s : Ann.AS) : Prop :=
  reasonableJStr s.str ∧ ReasonableInt (s.anns.length : Int) ∧ ∀ a ∈ s.anns, reasonableRA a

private abbrev reasonableAC (c : Ann.AC) : Prop :=
  ReasonableInt (c.anns.length : Int) ∧ ∀ a ∈ c.anns, reasonableAnn a

private abbrev reasonableIOBuf (io : IOBuffers.IOBuf) : Prop :=
  ReasonableInt (io.data.length : Int) ∧ ReasonableJInt io.size ∧ ReasonableJInt io.maxsize ∧
    ReasonableJInt io.ptr ∧ ReasonableJInt io.oc ∧ ReasonableJInt io.mark

private abbrev reasonableAIO (a : AIO.AIO) : Prop :=
  reasonableIOBuf a.io ∧ ReasonableInt (a.anns.length : Int) ∧ ∀ r ∈ a.anns, reasonableRA r

private abbrev reasonableRepl (r : AIOR.Repl) : Prop :=
  (match r with
   | .plain bs => decide (ReasonableInt (bs.length : Int))
   | .astr a => decide (reasonableAS a)
   | .achar c => decide (reasonableAC c)) = true

private abbrev reasonableJSub (s : Strings.JSub) : Prop :=
  reasonableJStr s.str ∧ ReasonableJInt s.offset ∧ ReasonableJInt s.ncu

private abbrev reasonableRM (m : Rx.RM) : Prop :=
  reasonableJSub m.m.mat ∧ ReasonableInt (m.m.captures.length : Int) ∧
    (∀ c ∈ m.m.captures, (match c with | none => true | some s => decide (reasonableJSub s)) = true) ∧
    ReasonableJInt m.m.offset ∧ ReasonableInt (m.m.offsets.length : Int) ∧
    (∀ o ∈ m.m.offsets, ReasonableJInt o)

private abbrev reasonableWorld (w : Rx.World) : Prop :=
  ReasonableInt (w.live.length : Int) ∧ (∀ x ∈ w.live, ReasonableInt (x : Int)) ∧
    ReasonableInt (w.next : Int) ∧ ReasonableInt (w.ovecs.length : Int)

private abbrev reasonableRegexObj (re : Rx.RegexObj) : Prop :=
  reasonableJStr re.pattern ∧ ReasonableInt (re.copts.toNat : Int) ∧
    ReasonableInt (re.mopts.toNat : Int)

namespace Ann
open JuliaLean JuliaLean.Strings JuliaLean.Reasonable

def AnnotatedstringCharRegionReasonable : Prop :=
  ∀ (s : JStr) (c : AC) (r : AS),
    reasonableJStr s → reasonableAC c →
    annotatedstring [.str ⟨s, []⟩, .achar c] = .ok r →
    r.anns = c.anns.map (RA.ofAnn (urange (ncodeunits s + ix 1) (ncodeunits s + ix (ncodeunitsC c))))

theorem AnnotatedstringCharRegionReasonable_weaken (h : AnnotatedstringCharRegion) :
    AnnotatedstringCharRegionReasonable :=
  fun s c r _ _ => h s c r

theorem AnnotatedstringCharRegionReasonable_refuted : ¬ AnnotatedstringCharRegionReasonable := by
  intro h
  have := h strX ⟨charE, [⟨0, some 1⟩]⟩ _ (by decide) (by decide) rfl
  revert this; decide

def RepeatCharAsStringReasonable : Prop :=
  ∀ (c : AC) (r : JInt64) (a : AS),
    reasonableAC c → ReasonableJInt r →
    0 ≤ r.val → annotatedstringAC c = .ok a →
    repeatAC c r = repeatAS a r

theorem RepeatCharAsStringReasonable_weaken (h : RepeatCharAsString) :
    RepeatCharAsStringReasonable :=
  fun c r a _ _ => h c r a

theorem RepeatCharAsStringReasonable_refuted : ¬ RepeatCharAsStringReasonable := by
  intro h
  let a : AS := ⟨⟨[0x61], by decide⟩, [⟨ix 1, ix 1, 0, some 1⟩]⟩
  have ha : annotatedstringAC ⟨charA, [⟨0, some 1⟩]⟩ = .ok a := rfl
  have e1 : repeatAC ⟨charA, [⟨0, some 1⟩]⟩ (ix 0) = .ok ⟨JStr.empty, [⟨ix 1, ix 0, 0, some 1⟩]⟩ := rfl
  have e2 : repeatAS a (ix 0) = .ok oneAS := rfl
  have := (e1.symm.trans (h _ (ix 0) a (by decide) (by decide) (by decide) ha)).trans e2
  have := congrArg (fun x => match x with | .ok (v : AS) => v.anns.length | .error _ => 0) this
  simp [oneAS] at this

def AnnotateNothingRemovesReasonable : Prop :=
  ∀ (s : AS) (r : Region) (lab : Nat),
    reasonableAS s → ReasonableJInt r.1 → ReasonableJInt r.2 → ReasonableInt (lab : Int) →
    ∀ a ∈ (annotateAS s r lab none).anns, a.label = lab →
      isemptyR (urange (imax r.1 a.lo) (imin r.2 a.hi)) = true

theorem AnnotateNothingRemovesReasonable_weaken (h : AnnotateNothingRemoves) :
    AnnotateNothingRemovesReasonable :=
  fun s r lab _ _ _ _ => h s r lab

theorem AnnotateNothingRemovesReasonable_refuted : ¬ AnnotateNothingRemovesReasonable := by
  intro h
  have := h ⟨strAbc, [⟨ix 1, ix 2, 7, some 1⟩]⟩ (ix 1, ix 3) 7
    (by decide) (by decide) (by decide) (by decide) ⟨ix 1, ix 2, 7, some 1⟩ (by decide) rfl
  revert this; decide

def ChartransformAlignedReasonable : Prop :=
  ∀ (g : UInt32 → UInt32) (s : JStr) (i : JInt64) (c : UInt32) (t : AS),
    reasonableJStr s → ReasonableJInt i →
    isvalidAt s i = true → getindex s i = .ok c →
    annotatedChartransform (fun (st : Unit) d => .ok (g d, st))
      ⟨s, [⟨i, i + ix (ncodeunitsChar c) - ix 1, 0, none⟩]⟩ () = .ok t →
    ∀ a ∈ t.anns, (t.str.bytes.drop (a.lo.val.toNat - 1)).take (a.hi.val - a.lo.val + 1).toNat =
      charBytes (g c)

theorem ChartransformAlignedReasonable_weaken (h : ChartransformAligned) :
    ChartransformAlignedReasonable :=
  fun g s i c t _ _ => h g s i c t

theorem ChartransformAlignedReasonable_refuted : ¬ ChartransformAlignedReasonable := by
  intro h
  have := h (fun d => if d = 0x62000000 then charE else d) strAb (ix 2) 0x62000000 _
    (by decide) (by decide) (by decide) rfl rfl ⟨ix 3, ix 3, 0, none⟩ (by decide)
  revert this; decide

end Ann

namespace AIO
open JuliaLean JuliaLean.Strings JuliaLean.StringsCovB.Ann JuliaLean.Reasonable
open JuliaLean.IOBuffers (IOBuf)

private def bufOfR (bs : List UInt8) (ptr : Int) : IOBuf :=
  ⟨bs, true, false, true, true, true, false, ix bs.length, ix 100, ix ptr, ix 0, ix (-1)⟩

private def bufAbcdeR (ptr : Int) : AIO :=
  ⟨bufOfR [0x61, 0x62, 0x63, 0x64, 0x65] ptr, [⟨ix 1, ix 5, 0, some 1⟩]⟩

private def bufXYZWR : AIO :=
  ⟨bufOfR [0x58, 0x59, 0x5a, 0x57] 2, [⟨ix 1, ix 1, 0, some 1⟩, ⟨ix 2, ix 4, 1, some 2⟩]⟩

def WriteEmptyKeepsReasonable : Prop :=
  ∀ a : AIO, reasonableAIO a → annsSame a ((writeW (.str ⟨JStr.empty, []⟩)).run a) = true

theorem WriteEmptyKeepsReasonable_weaken (h : WriteEmptyKeeps) : WriteEmptyKeepsReasonable :=
  fun a _ => h a

theorem WriteEmptyKeepsReasonable_refuted : ¬ WriteEmptyKeepsReasonable := by
  intro h
  have := h (bufAbcdeR 3) (by decide)
  revert this
  decide +kernel

def WriteAioKeepsBeforeReasonable : Prop :=
  ∀ dest src : AIO, reasonableAIO dest → reasonableAIO src →
    keepsBeforeW dest (writeAIO dest src) = true

theorem WriteAioKeepsBeforeReasonable_weaken (h : WriteAioKeepsBefore) :
    WriteAioKeepsBeforeReasonable :=
  fun dest src _ _ => h dest src

theorem WriteAioKeepsBeforeReasonable_refuted : ¬ WriteAioKeepsBeforeReasonable := by
  intro h
  have := h bufXYZWR (bufAbcdeR 1) (by decide) (by decide)
  revert this
  decide +kernel

def WriteAioCarriesReasonable : Prop :=
  ∀ dest src : AIO, reasonableAIO dest → reasonableAIO src →
    carries src (writeAIO dest src) = true

theorem WriteAioCarriesReasonable_weaken (h : WriteAioCarries) : WriteAioCarriesReasonable :=
  fun dest src _ _ => h dest src

theorem WriteAioCarriesReasonable_refuted : ¬ WriteAioCarriesReasonable := by
  intro h
  have := h ⟨bufOfR [0x58, 0x59] 3, [⟨ix 1, ix 2, 1, some 2⟩]⟩ (bufAbcdeR 3) (by decide) (by decide)
  revert this
  decide +kernel

end AIO

namespace AIOR
open JuliaLean JuliaLean.Strings JuliaLean.StringsCovB.Ann JuliaLean.StringsCovB.AIO
open JuliaLean.Reasonable

private def bufXYZWR : AIO :=
  ⟨⟨[0x58, 0x59, 0x5a, 0x57], true, false, true, true, true, false,
    ix 4, ix 100, ix 2, ix 0, ix (-1)⟩,
   [⟨ix 1, ix 1, 0, some 1⟩, ⟨ix 2, ix 4, 1, some 2⟩]⟩

def ReplaceKeepsBeforeReasonable : Prop :=
  ∀ (a : AIO) (str : AS) (ps : List (JStr × Repl)),
    reasonableAIO a → reasonableAS str →
    ReasonableInt (ps.length : Int) → (∀ p ∈ ps, reasonableJStr p.1 ∧ reasonableRepl p.2) →
    keepsBefore a ((replaceAIO str (ps.map fun p => strPair p.1 str.str p.2) intMax).run a) = true

theorem ReplaceKeepsBeforeReasonable_weaken (h : ReplaceKeepsBefore) :
    ReplaceKeepsBeforeReasonable :=
  fun a str ps _ _ _ _ => h a str ps

theorem ReplaceKeepsBeforeReasonable_refuted : ¬ ReplaceKeepsBeforeReasonable := by
  intro h
  have := h bufXYZWR ⟨jAb, [⟨ix 1, ix 2, 2, some 3⟩]⟩ [(jA, .plain [0x63])]
    (by decide) (by decide) (by decide) (by decide)
  revert this
  decide +kernel

def ReplaceEndAnnotatedReasonable : Prop :=
  ∀ (re : RegexUnicode.Core.Regex) (str X : AS),
    reasonableAS str → reasonableAS X → str.anns = [] → X.anns ≠ [] →
    annotatedIfChanged str (replaceAS str [rePair re str.str (.astr X)] intMax) = true

theorem ReplaceEndAnnotatedReasonable_weaken (h : ReplaceEndAnnotated) :
    ReplaceEndAnnotatedReasonable :=
  fun re str X _ _ => h re str X

theorem ReplaceEndAnnotatedReasonable_refuted : ¬ ReplaceEndAnnotatedReasonable := by
  intro h
  have := h reEnd ⟨jAb, []⟩ annX (by decide) (by decide) rfl (by simp [annX])
  revert this
  decide +kernel

def ReplaceAnnotsInsideReasonable : Prop :=
  ∀ (re : RegexUnicode.Core.Regex) (str X : AS),
    reasonableAS str → reasonableAS X → str.anns = [] →
    annsFollowText X (replaceAS str [rePair re str.str (.astr X)] intMax) = true

theorem ReplaceAnnotsInsideReasonable_weaken (h : ReplaceAnnotsInside) :
    ReplaceAnnotsInsideReasonable :=
  fun re str X _ _ => h re str X

theorem ReplaceAnnotsInsideReasonable_refuted : ¬ ReplaceAnnotsInsideReasonable := by
  intro h
  have := h reBStar ⟨jAbc, []⟩ annX (by decide) (by decide) rfl
  revert this
  decide +kernel

end AIOR

namespace Rx
open JuliaLean JuliaLean.Strings JuliaLean.Reasonable

def MatchOptionsUsableReasonable : Prop :=
  ∀ (lib : Lib) (pattern s : JStr) (copts mopts : Int),
    reasonableJStr pattern → reasonableJStr s →
    ReasonableInt copts → ReasonableInt mopts →
    ctorThenExec lib pattern s copts mopts = true

theorem MatchOptionsUsableReasonable_weaken (h : MatchOptionsUsable) :
    MatchOptionsUsableReasonable :=
  fun lib pattern s copts mopts _ _ _ _ => h lib pattern s copts mopts

theorem MatchOptionsUsableReasonable_refuted : ¬ MatchOptionsUsableReasonable := by
  intro h
  have := h lib0 jA jA DEFAULT_COMPILER_OPTS.toNat 0x40010000
    (by decide) (by decide) (by decide) (by decide)
  revert this
  decide +kernel

def MatchDataFreedReasonable : Prop :=
  (∀ lib re s idx (w : World),
    reasonableRegexObj re → reasonableJStr s → ReasonableJInt idx → reasonableWorld w →
    liveSame w ((matchRe lib re s idx).run w) = true) ∧
  (∀ lib re s off (w : World),
    reasonableRegexObj re → reasonableJStr s → ReasonableJInt off → reasonableWorld w →
    liveSame w ((occursinRe lib re s off).run w) = true)

theorem MatchDataFreedReasonable_weaken (h : MatchDataFreed) : MatchDataFreedReasonable :=
  ⟨fun lib re s idx w _ _ _ _ => h.1 lib re s idx w,
   fun lib re s off w _ _ _ _ => h.2 lib re s off w⟩

theorem MatchDataFreedReasonable_refuted : ¬ MatchDataFreedReasonable := by
  intro h
  have := h.1 lib0 ⟨jA, DEFAULT_COMPILER_OPTS, DEFAULT_MATCH_OPTS, some code0⟩ jA (ix 0) w0
    (by decide) (by decide) (by decide) (by decide)
  revert this
  decide +kernel

def HaskeyNameTotalReasonable : Prop :=
  ∀ (m : RM) (name : List UInt8),
    reasonableRM m → ReasonableInt (name.length : Int) →
    ∃ b, haskeyName m name = .ok b

theorem HaskeyNameTotalReasonable_weaken (h : HaskeyNameTotal) : HaskeyNameTotalReasonable :=
  fun m name _ _ => h m name

theorem HaskeyNameTotalReasonable_refuted : ¬ HaskeyNameTotalReasonable := by
  intro h
  obtain ⟨b, hb⟩ := h (rmOf []) [0x61, 0, 0x62] (by decide) (by decide)
  revert hb
  simp [haskeyName, substringNumberFromName, cstring, bind, Except.bind]

end Rx

private def proven (id file : String) (fns : List String) (statement source : String)
    (prop thm : Lean.Name) : Entry :=
  { id := id, juliaFile := file, juliaFns := fns, statement := statement, source := source,
    status := .proven, prop := prop, thm := some thm }

private def refuted (id file : String) (fns : List String) (statement source issue notes : String)
    (prop thm : Lean.Name)
    (rprop rweaken rthm : Option Lean.Name := none) (rstatus : Status := .todo) : Entry :=
  { id := id, juliaFile := file, juliaFns := fns, statement := statement, source := source,
    status := .refuted, prop := prop, thm := some thm, issue := issue, notes := notes,
    rprop := rprop, rweaken := rweaken, rstatus := rstatus, rthm := rthm }

/-- Registry entries of this area. -/
def entries : List Entry := [
  proven "stringscovb-ann-constructors" "base/strings/annotated.jl"
    ["AnnotatedString", "AnnotatedChar", "convert", "String"]
    "Annotated string and character constructors preserve the represented text and annotation data."
    "base/strings/annotated.jl:64-144" ``Ann.CtorContract ``Ann.ctorContract,
  proven "stringscovb-ann-interface" "base/strings/annotated.jl"
    ["ncodeunits", "codeunit", "codeunits", "firstindex", "lastindex", "isvalid", "iterate", "getindex", "unannotate"]
    "The AbstractString interface forwards to the stored string and indexing selects the covering annotations."
    "base/strings/annotated.jl:146-199" ``Ann.InterfaceContract ``Ann.interfaceContract,
  proven "stringscovb-ann-show" "base/strings/annotated.jl" ["show", "AnnotatedChar"]
    "Display delegates to the underlying text while retaining the documented annotated wrappers."
    "base/strings/annotated.jl:204-224" ``Ann.ShowContract ``Ann.showContract,
  proven "stringscovb-ann-equality" "base/strings/annotated.jl" ["==", "cmp", "promote_rule"]
    "Annotated equality compares text and annotations, and mixed equality follows the underlying text."
    "base/strings/annotated.jl:227-269" ``Ann.EqContract ``Ann.eqContract,
  refuted "stringscovb-annotatedstring-char-region" "base/strings/annotated.jl" ["annotatedstring"]
    "Converting an AnnotatedChar to an AnnotatedString must cover all code units of the character."
    "base/strings/annotated.jl:272-306; annotation-region invariant"
    "none found (queries: annotatedstring AnnotatedChar multibyte region)"
    "A multibyte character receives region 1:1." ``Ann.AnnotatedstringCharRegion ``Ann.annotatedstringCharRegion_refuted
    (some ``Ann.AnnotatedstringCharRegionReasonable) (some ``Ann.AnnotatedstringCharRegionReasonable_weaken)
    (some ``Ann.AnnotatedstringCharRegionReasonable_refuted) .refuted,
  proven "stringscovb-ann-annotatedstring-forms" "base/strings/annotated.jl" ["annotatedstring", "AnnotatedString"]
    "Identity, plain-string, and SubString forms preserve text and shift annotations as their bodies specify."
    "base/strings/annotated.jl:272-312" ``Ann.AnnotatedstringForms ``Ann.annotatedstringForms,
  proven "stringscovb-ann-repeat-string" "base/strings/annotated.jl" ["repeat(::AnnotatedString, ::Integer)"]
    "Repeating an AnnotatedString repeats its bytes and shifts each annotation into every copy."
    "base/strings/annotated.jl:314-335" ``Ann.RepeatString ``Ann.repeatString,
  refuted "stringscovb-repeat-char-zero" "base/strings/annotated.jl" ["repeat(::AnnotatedChar, ::Integer)"]
    "Repeating an AnnotatedChar agrees with repeating its equivalent one-character AnnotatedString."
    "base/strings/annotated.jl:314-344; consistency invariant"
    "none found (queries: repeat AnnotatedChar zero)" "repeat(c, 0) keeps an empty annotation region."
    ``Ann.RepeatCharAsString ``Ann.repeatCharAsString_refuted
    (some ``Ann.RepeatCharAsStringReasonable) (some ``Ann.RepeatCharAsStringReasonable_weaken)
    (some ``Ann.RepeatCharAsStringReasonable_refuted) .refuted,
  proven "stringscovb-ann-reverse-sub" "base/strings/annotated.jl" ["reverse(::SubString{<:AnnotatedString})"]
    "The SubString reverse method delegates through the converted AnnotatedString."
    "base/strings/annotated.jl:356-358" ``Ann.ReverseSub ``Ann.reverseSub_proven,
  proven "stringscovb-ann-annotate" "base/strings/annotated.jl" ["_annotate!", "annotate!"]
    "Annotation insertion mutates the stated target and preserves the underlying text."
    "base/strings/annotated.jl:364-400" ``Ann.AnnotateContract ``Ann.annotateContract,
  refuted "stringscovb-annotate-nothing-partial" "base/strings/annotated.jl" ["_annotate!", "annotate!"]
    "Annotating with nothing removes every matching annotation over the requested region."
    "base/strings/annotated.jl:364-383; annotate! removal contract"
    "none found (queries: annotate nothing partial overlap)" "Partially overlapping annotations remain."
    ``Ann.AnnotateNothingRemoves ``Ann.annotateNothingRemoves_refuted
    (some ``Ann.AnnotateNothingRemovesReasonable) (some ``Ann.AnnotateNothingRemovesReasonable_weaken)
    (some ``Ann.AnnotateNothingRemovesReasonable_refuted) .refuted,
  proven "stringscovb-ann-annotations" "base/strings/annotated.jl" ["annotations"]
    "Annotation queries return exactly the annotations intersecting their requested region."
    "base/strings/annotated.jl:418-458" ``Ann.AnnotationsContract ``Ann.annotationsContract,
  refuted "stringscovb-chartransform-ascii-grow" "base/strings/annotated.jl" ["annotated_chartransform"]
    "Character transforms keep an annotation aligned with the transformed character's code units."
    "base/strings/annotated.jl:477-502; documented annotation-conservation invariant"
    "none found (queries: annotated_chartransform annotation offset)" "A one-byte character growing to two bytes shifts the start incorrectly."
    ``Ann.ChartransformAligned ``Ann.chartransformAligned_refuted
    (some ``Ann.ChartransformAlignedReasonable) (some ``Ann.ChartransformAlignedReasonable_weaken)
    (some ``Ann.ChartransformAlignedReasonable_refuted) .refuted,
  proven "stringscovb-ann-region-iterator" "base/strings/annotated.jl" ["Base.length", "Base.iterate", "Base.eltype", "eachregion"]
    "RegionIterator length, iteration bounds, and element type agree with its parallel region vectors."
    "base/strings/annotated.jl:504-609" ``Ann.RegionIterContract ``Ann.regionIterContract,
  proven "stringscovb-ann-events-sorted" "base/strings/annotated.jl" ["annotation_events"]
    "Annotation events are returned in nondecreasing byte position."
    "base/strings/annotated.jl:595-609" ``Ann.EventsSorted ``Ann.eventsSorted,
  proven "stringscovb-ann-events-forward" "base/strings/annotated.jl" ["annotation_events", "eachregion"]
    "The public annotation_events and eachregion forms forward their exact source arguments."
    "base/strings/annotated.jl:595-609" ``Ann.EventsForward ``Ann.eventsForward,

  proven "stringscovb-aio-forward" "base/strings/annotated_io.jl"
    ["AnnotatedIOBuffer", "copy", "pipe_reader", "pipe_writer", "position", "seek", "seekend", "skip", "annotations", "annotate!"]
    "Construction and forwarding methods preserve annotations and delegate IO state changes to the wrapped buffer."
    "base/strings/annotated_io.jl:5-33" ``AIO.ForwardContract ``AIO.forwardContract,
  proven "stringscovb-aio-clear-region" "base/strings/annotated_io.jl" ["_clear_annotations_in_region!"]
    "Clearing a region drops, truncates, or splits every overlapping annotation exactly once."
    "base/strings/annotated_io.jl:111-149" ``AIO.ClearRegionContract ``AIO.clearRegionContract,
  refuted "stringscovb-aio-empty-write-splits" "base/strings/annotated_io.jl" ["write(::AnnotatedIOBuffer, ::AnnotatedString)"]
    "Writing zero bytes leaves destination annotations unchanged."
    "base/strings/annotated_io.jl:35-41; write invariant"
    "none found (queries: AnnotatedIOBuffer empty write annotations)" "An empty middle write splits an annotation."
    ``AIO.WriteEmptyKeeps ``AIO.writeEmptyKeeps_refuted
    (some ``AIO.WriteEmptyKeepsReasonable) (some ``AIO.WriteEmptyKeepsReasonable_weaken)
    (some ``AIO.WriteEmptyKeepsReasonable_refuted) .refuted,
  refuted "stringscovb-aio-write-aio-clears-before" "base/strings/annotated_io.jl" ["write(::AnnotatedIOBuffer, ::AnnotatedIOBuffer)"]
    "Writing at a non-final position preserves annotations before the overwritten bytes."
    "base/strings/annotated_io.jl:50-60; write invariant"
    "none found (queries: AnnotatedIOBuffer write clears annotation)" "The byte before the write loses its annotation."
    ``AIO.WriteAioKeepsBefore ``AIO.writeAioKeepsBefore_refuted
    (some ``AIO.WriteAioKeepsBeforeReasonable) (some ``AIO.WriteAioKeepsBeforeReasonable_weaken)
    (some ``AIO.WriteAioKeepsBeforeReasonable_refuted) .refuted,
  refuted "stringscovb-aio-write-aio-drops-spanning" "base/strings/annotated_io.jl" ["write(::AnnotatedIOBuffer, ::AnnotatedIOBuffer)"]
    "Writing an AnnotatedIOBuffer carries every source annotation intersecting the readable bytes."
    "base/strings/annotated_io.jl:50-60"
    "none found (queries: AnnotatedIOBuffer write spanning annotation)" "Annotations starting before the source position are dropped."
    ``AIO.WriteAioCarries ``AIO.writeAioCarries_refuted
    (some ``AIO.WriteAioCarriesReasonable) (some ``AIO.WriteAioCarriesReasonable_weaken)
    (some ``AIO.WriteAioCarriesReasonable_refuted) .refuted,
  proven "stringscovb-aio-buffer" "base/strings/annotated_io.jl" ["write", "read", "truncate"]
    "Buffer writes update the wrapped bytes and annotation list according to the write span."
    "base/strings/annotated_io.jl:35-109" ``AIO.BufferContract ``AIO.bufferContract,
  proven "stringscovb-aio-read-truncate" "base/strings/annotated_io.jl" ["read", "truncate"]
    "Reads shift selected annotations to the returned value and truncate removes annotations beyond the new end."
    "base/strings/annotated_io.jl:81-109" ``AIO.ReadTruncateContract ``AIO.readTruncateContract,
  proven "stringscovb-aio-insert" "base/strings/annotated_io.jl" ["_insert_annotations!"]
    "Annotation insertion shifts new regions by the byte offset and updates the buffer annotation state."
    "base/strings/annotated_io.jl:168-232" ``AIO.InsertContract ``AIO.insertContract,
  proven "stringscovb-aio-display" "base/strings/annotated_io.jl"
    ["ansi_write", "ansi_write_", "Base.write", "Base.print", "Base.printstyled", "styled_print", "styled_print_", "Base.escape_string", "show", "show_annot", "show_annot_", "Base.show"]
    "Plain IO display methods emit the unannotated bytes, while AnnotatedIOBuffer display delegates to annotated writes."
    "base/strings/annotated_io.jl:340-425" ``AIO.DisplayContract ``AIO.displayContract,
  proven "stringscovb-replace-trivial" "base/strings/annotated_io.jl" ["replace"]
    "Annotated replacement preserves the source on an empty replacement list or zero count and forwards the plain-text pass."
    "base/strings/annotated_io.jl:240-338" ``AIOR.ReplaceTrivialContract ``AIOR.replaceTrivialContract,
  refuted "stringscovb-replace-clears-before" "base/strings/annotated_io.jl" ["replace"]
    "Replacement into a buffer preserves annotations strictly before the output span."
    "base/strings/annotated_io.jl:240-338; replacement invariant"
    "none found (queries: replace AnnotatedIOBuffer annotation before)" "The annotation on the preceding byte is cleared."
    ``AIOR.ReplaceKeepsBefore ``AIOR.replaceKeepsBefore_refuted
    (some ``AIOR.ReplaceKeepsBeforeReasonable) (some ``AIOR.ReplaceKeepsBeforeReasonable_weaken)
    (some ``AIOR.ReplaceKeepsBeforeReasonable_refuted) .refuted,
  refuted "stringscovb-replace-end-empty-match" "base/strings/annotated_io.jl" ["replace"]
    "An annotated replacement inserted by an empty end match retains its annotations."
    "base/strings/annotated_io.jl:240-338; annotation-conservation invariant"
    "none found (queries: replace AnnotatedString empty end match annotation)" "The replacement text is written without its annotation."
    ``AIOR.ReplaceEndAnnotated ``AIOR.replaceEndAnnotated_refuted
    (some ``AIOR.ReplaceEndAnnotatedReasonable) (some ``AIOR.ReplaceEndAnnotatedReasonable_weaken)
    (some ``AIOR.ReplaceEndAnnotatedReasonable_refuted) .refuted,
  refuted "stringscovb-replace-skipped-empty-annotation" "base/strings/annotated_io.jl" ["replace"]
    "Annotations from a skipped empty replacement do not attach to unrelated source text."
    "base/strings/annotated_io.jl:240-338; annotation-conservation invariant"
    "none found (queries: replace AnnotatedString skipped empty annotation)" "A skipped replacement annotates following original text."
    ``AIOR.ReplaceAnnotsInside ``AIOR.replaceAnnotsInside_refuted
    (some ``AIOR.ReplaceAnnotsInsideReasonable) (some ``AIOR.ReplaceAnnotsInsideReasonable_weaken)
    (some ``AIOR.ReplaceAnnotsInsideReasonable_refuted) .refuted,

  proven "stringscovb-regex-show-flags" "base/regex.jl" ["Regex", "r_str", "show"]
    "Documented regex flags round-trip through the literal printer."
    "base/regex.jl:48-67,123-159" ``Rx.ShowFlagsRoundTrip ``Rx.showFlagsRoundTrip,
  proven "stringscovb-regex-unknown-flag" "base/regex.jl" ["Regex"]
    "An unknown regex flag throws instead of being ignored."
    "base/regex.jl:48-67" ``Rx.UnknownFlagThrows ``Rx.unknownFlagThrows,
  proven "stringscovb-regex-opts-str" "base/regex.jl" ["regex_opts_str", "wrap_string"]
    "Every documented imsx option subset maps to its ordered flag letters."
    "base/regex.jl:856-909" ``Rx.OptsStrContract ``Rx.optsStrContract,
  proven "stringscovb-regex-eq-hash" "base/regex.jl" ["==", "hash"]
    "Equal Regex values hash equally because both operations use the same three fields."
    "base/regex.jl:814-825" ``Rx.RegexEqHash ``Rx.regexEqHash,
  proven "stringscovb-regex-multiply" "base/regex.jl" ["*"]
    "Regex concatenation retains common match options and the unary form is identity."
    "base/regex.jl:856-877" ``Rx.MulContract ``Rx.mulContract,
  refuted "stringscovb-regex-execute-mask" "base/regex.jl" ["Regex"]
    "Every match option accepted by the Regex constructor is usable by PCRE matching."
    "base/regex.jl:29-45; base/pcre.jl:119-130"
    "none found (queries: EXECUTE_MASK NO_START_OPTIMIZE bad option value)" "NO_START_OPTIMIZE is accepted and every match rejects it."
    ``Rx.MatchOptionsUsable ``Rx.matchOptionsUsable_refuted
    (some ``Rx.MatchOptionsUsableReasonable) (some ``Rx.MatchOptionsUsableReasonable_weaken)
    (some ``Rx.MatchOptionsUsableReasonable_refuted) .refuted,
  proven "stringscovb-regex-exec-free" "base/regex.jl" ["occursin", "startswith", "endswith"]
    "Successful regex predicate calls free their temporary PCRE match data."
    "base/regex.jl:306-378; base/pcre.jl:219-224" ``Rx.ExecRFrees ``Rx.execRFrees,
  refuted "stringscovb-match-data-leak" "base/regex.jl" ["match", "findnext", "occursin"]
    "Regex operations free PCRE match data on both return and exception paths."
    "base/regex.jl:430-512; base/pcre.jl:219-230; resource-lifetime invariant"
    "none found (queries: regex match_data leak free_match_data)" "Throwing calls leak one PCRE match-data block per call."
    ``Rx.MatchDataFreed ``Rx.matchDataFreed_refuted
    (some ``Rx.MatchDataFreedReasonable) (some ``Rx.MatchDataFreedReasonable_weaken)
    (some ``Rx.MatchDataFreedReasonable_refuted) .refuted,
  refuted "stringscovb-haskey-nul" "base/regex.jl" ["haskey(::RegexMatch, name)"]
    "haskey returns a Boolean for every capture-group name."
    "base/regex.jl:293-297; haskey contract"
    "none found (queries: RegexMatch haskey NUL)" "A NUL byte raises ArgumentError."
    ``Rx.HaskeyNameTotal ``Rx.haskeyNameTotal_refuted
    (some ``Rx.HaskeyNameTotalReasonable) (some ``Rx.HaskeyNameTotalReasonable_weaken)
    (some ``Rx.HaskeyNameTotalReasonable_refuted) .refuted,
  proven "stringscovb-regex-match" "base/regex.jl"
    ["RegexMatch", "keys", "getindex", "haskey", "iterate", "length", "eltype", "NamedTuple", "Dict"]
    "RegexMatch indexing, membership, iteration, keys, and conversions agree with its capture vector."
    "base/regex.jl:234-304" ``Rx.RegexMatchContract ``Rx.regexMatchContract,
  proven "stringscovb-regex-constructor" "base/regex.jl" ["Regex", "compile", "r_str", "show"]
    "Regex construction validates integer options, compiles once, and preserves pattern and option fields."
    "base/regex.jl:29-89,123-159" ``Rx.RegexCtorContract ``Rx.regexCtorContract,
  proven "stringscovb-regex-chop" "base/regex.jl" ["chopprefix", "chopsuffix"]
    "Regex prefix and suffix chopping follow the match and SubString branches in the source."
    "base/regex.jl:380-391" ``Rx.ChopContract ``Rx.chopContract,
  proven "stringscovb-regex-misc" "base/regex.jl"
    ["_annotatedmatch", "match", "ncodeunits", "codeunit", "isvalid", "iterate", "show", "s_str", "_write_capture", "replace_err", "RegexMatchIterator", "compile", "eltype", "IteratorSize", "wrap_string"]
    "Annotated matches, substitution strings, capture writes, and iterator wrappers preserve their source fields and bytes."
    "base/regex.jl:456-478,606-747,879-882" ``Rx.MiscContract ``Rx.miscContract,
  proven "stringscovb-regex-pat-replacer" "base/regex.jl"
    ["RegexAndMatchData", "_findnext_re", "findnext", "_pat_replacer", "_free_pat_replacer"]
    "Pattern replacement allocation and findnext wrappers follow their checked source bodies."
    "base/regex.jl:640-650,485-512" ``Rx.PatReplacerContract ``Rx.patReplacerContract,
  proven "stringscovb-pcre-capture-names" "base/pcre.jl" ["capture_names"]
    "capture_names decodes fixed-size PCRE name-table entries into their capture slots."
    "base/pcre.jl:265-282" ``Rx.CaptureNamesDecode ``Rx.captureNamesDecode,
  proven "stringscovb-pcre-local-context" "base/pcre.jl" ["create_match_context", "_tid", "_mth", "get_local_match_context"]
    "The thread-local match context grows its table, stores a non-null context, and reuses it."
    "base/pcre.jl:20-63" ``Rx.LocalMatchContext ``Rx.localMatchContext,
  proven "stringscovb-pcre-helpers" "base/pcre.jl"
    ["info", "ovec_length", "ovec_ptr", "err_message", "compile", "jit_compile", "substring_number_from_name", "substring_length_bynumber", "substring_copy_bynumber", "create_match_data", "free_re", "free_jit_stack", "free_match_context", "free_match_data"]
    "PCRE wrappers translate return codes, lengths, copied bytes, and object lifetimes as their source bodies specify."
    "base/pcre.jl:135-203,232-263" ``Rx.PcreHelpersContract ``Rx.pcreHelpersContract,
  proven "stringscovb-pcre-exec" "base/pcre.jl" ["_exec", "exec", "exec_r", "exec_r_data"]
    "Successful exec_r calls free their allocated match data and preserve the Boolean match result."
    "base/pcre.jl:210-230" ``Rx.ExecRFrees ``Rx.execRFrees

]

end JuliaLean.StringsCovB
