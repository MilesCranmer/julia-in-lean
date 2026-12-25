import JuliaLean.base.file
import JuliaLean.Registry.Types
import JuliaLean.Proofs.base.int
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.file

open JuliaLean.Registry

namespace Layer1

open JuliaLean JuliaLean.base.file

/-- Reading a public stored DiskStat field returns that field, independently of whether the derived
byte totals fit in Int64.
Julia source: base/file.jl:1664-1690 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
Julia documentation: base/runtime_internals.jl:1665-1675;
doc/src/manual/interfaces.md:769-782,818-827;
base/docs/basedocs.jl:3872-3904 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027

The sole premise restores the source's `NTuple{4,UInt64}` field invariant;
all seven scalar fields advertised by `propertynames` range over every UInt64 value. The expected values
are the pre-existing stored fields, not a supplied callback or an assumed
law about `diskStatProperty`. The property is deliberately independent of
the eager byte-total conversions in that function. A constructible
counterexample has bsize = 1 and blocks = typemax(UInt64).
-/
def DiskStatStoredFieldsCorrect : Prop :=
  ∀ (s : DiskStat), s.fspare.length = 4 →
    diskStatProperty (World := Unit) s .ftype () =
      some (.ok (.unsigned s.ftype, ())) ∧
    diskStatProperty (World := Unit) s .bsize () =
      some (.ok (.unsigned s.bsize, ())) ∧
    diskStatProperty (World := Unit) s .blocks () =
      some (.ok (.unsigned s.blocks, ())) ∧
    diskStatProperty (World := Unit) s .bfree () =
      some (.ok (.unsigned s.bfree, ())) ∧
    diskStatProperty (World := Unit) s .bavail () =
      some (.ok (.unsigned s.bavail, ())) ∧
    diskStatProperty (World := Unit) s .files () =
      some (.ok (.unsigned s.files, ())) ∧
    diskStatProperty (World := Unit) s .ffree () =
      some (.ok (.unsigned s.ffree, ()))

/-- A byte observation terminates and is exact when the indicated arithmetic is representable;
outside that case it may exhibit ordinary integer overflow or an InexactError. This is a
specification of an already-observed result, not an operation supplied to the model. -/
def ByteObservationCorrect (exactRequired : Prop) (exactValue : Int)
    (result : Option (Except (JuliaLean.base.io.Error × Unit) (DiskStatValue × Unit))) : Prop :=
  match result with
  | some (.ok (.signed value, ())) => exactRequired → value.val = exactValue
  | some (.error (.jl (.inexactError _), ())) => ¬exactRequired
  | _ => False

/-- DiskStat's total and available readings are exact when their counts are representable,
used is exact when both counts are representable, and successful readings conserve bytes.
Julia source: base/file.jl:1669-1700 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
Julia documentation: base/file.jl:1664-1668,1695-1700;
base/runtime_internals.jl:1665-1675;
doc/src/manual/integers-and-floating-point-numbers.md:231-249
@ f755f49a9e41380d7da126b3c1db9fe7f83dd027

This is an accounting/coherence invariant, not an unconditional no-overflow
claim. Every constructible input is included. Each observation is checked
separately and must terminate. An unrepresentable total does not license
failure of a representable available count. For used, exactness requires
both input byte counts to fit, avoiding a promise of cancellation through
overflow. No coupling of failure
payloads, no successful-run hypothesis, and no arithmetic-range hypothesis
is imposed. The specification does not copy the model's modular products
or its eager, ordered conversion tests.
-/
def DiskStatByteAccountingCorrect : Prop :=
  ∀ (s : DiskStat), s.fspare.length = 4 →
    let exactTotal := s.bsize.val * s.blocks.val
    let exactAvailable := s.bsize.val * s.bavail.val
    let totalFits := 0 ≤ exactTotal ∧ exactTotal < (2 : Int) ^ 63
    let availableFits := 0 ≤ exactAvailable ∧ exactAvailable < (2 : Int) ^ 63
    let totalResult := diskStatProperty (World := Unit) s .total ()
    let availableResult := diskStatProperty (World := Unit) s .available ()
    let usedResult := diskStatProperty (World := Unit) s .used ()
    ByteObservationCorrect totalFits exactTotal totalResult ∧
    ByteObservationCorrect availableFits exactAvailable availableResult ∧
    ByteObservationCorrect (totalFits ∧ availableFits) (exactTotal - exactAvailable) usedResult ∧
    match totalResult, availableResult, usedResult with
    | some (.ok (.signed total, ())), some (.ok (.signed available, ())),
        some (.ok (.signed used, ())) =>
        total.val = used.val + available.val
    | _, _, _ => True

open JuliaLean.Reasonable

private def ReasonableDiskProducts (s : DiskStat) : Prop :=
  ReasonableJInt s.bsize ∧ ReasonableJInt s.blocks ∧ ReasonableJInt s.bavail

private theorem diskProduct (a b : U64) (ha : ReasonableJInt a) (hb : ReasonableJInt b) :
    ∃ v : I64,
      JInt.convert "convert" .i64 (JuliaLean.base.int.mul a b).val = .ok v ∧
      v.val = a.val * b.val ∧ 0 ≤ v.val ∧ v.val ≤ 4611686018427387904 := by
  have ha0 : 0 ≤ a.val := a.property.1
  have hb0 : 0 ≤ b.val := b.property.1
  have hp0 := Int.mul_nonneg ha0 hb0
  have hp := JuliaLean.Proofs.base.int.mul_natAbs_le ha hb
  have hpabs : (a.val * b.val).natAbs ≤ 4611686018427387904 := hp
  have hpmax : a.val * b.val ≤ 4611686018427387904 := by
    have he := Int.natAbs_of_nonneg hp0
    omega
  have hunsigned : IntTy.min .u64 ≤ a.val * b.val ∧ a.val * b.val ≤ IntTy.max .u64 := by
    change 0 ≤ _ ∧ _ ≤ 18446744073709551615
    omega
  have hsigned : IntTy.min .i64 ≤ a.val * b.val ∧ a.val * b.val ≤ IntTy.max .i64 := by
    change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807
    omega
  refine ⟨⟨_, hsigned⟩, ?_, rfl, hp0, hpmax⟩
  rw [JuliaLean.base.int.mul, JuliaLean.Proofs.base.int.mul_int_val,
    wrapInt_of_inRange .u64 _ hunsigned]
  simp [JInt.convert, hsigned]

def DiskStatStoredFieldsCorrectReasonable : Prop :=
  ∀ (s : DiskStat), ReasonableDiskProducts s → s.fspare.length = 4 →
    diskStatProperty (World := Unit) s .ftype () =
      some (.ok (.unsigned s.ftype, ())) ∧
    diskStatProperty (World := Unit) s .bsize () =
      some (.ok (.unsigned s.bsize, ())) ∧
    diskStatProperty (World := Unit) s .blocks () =
      some (.ok (.unsigned s.blocks, ())) ∧
    diskStatProperty (World := Unit) s .bfree () =
      some (.ok (.unsigned s.bfree, ())) ∧
    diskStatProperty (World := Unit) s .bavail () =
      some (.ok (.unsigned s.bavail, ())) ∧
    diskStatProperty (World := Unit) s .files () =
      some (.ok (.unsigned s.files, ())) ∧
    diskStatProperty (World := Unit) s .ffree () =
      some (.ok (.unsigned s.ffree, ()))

theorem DiskStatStoredFieldsCorrectReasonable_weaken (h : DiskStatStoredFieldsCorrect) :
    DiskStatStoredFieldsCorrectReasonable := fun s _ => h s

theorem DiskStatStoredFieldsCorrectReasonable_proven : DiskStatStoredFieldsCorrectReasonable := by
  intro s ⟨hs, hb, ha⟩ _
  obtain ⟨t, ht, _⟩ := diskProduct s.bsize s.blocks hs hb
  obtain ⟨a, hta, _⟩ := diskProduct s.bsize s.bavail hs ha
  simp [diskStatProperty, ht, hta, JuliaLean.base.io.liftJl, bind, pure]

def DiskStatByteAccountingCorrectReasonable : Prop :=
  ∀ (s : DiskStat), ReasonableDiskProducts s → s.fspare.length = 4 →
    let exactTotal := s.bsize.val * s.blocks.val
    let exactAvailable := s.bsize.val * s.bavail.val
    let totalFits := 0 ≤ exactTotal ∧ exactTotal < (2 : Int) ^ 63
    let availableFits := 0 ≤ exactAvailable ∧ exactAvailable < (2 : Int) ^ 63
    let totalResult := diskStatProperty (World := Unit) s .total ()
    let availableResult := diskStatProperty (World := Unit) s .available ()
    let usedResult := diskStatProperty (World := Unit) s .used ()
    ByteObservationCorrect totalFits exactTotal totalResult ∧
    ByteObservationCorrect availableFits exactAvailable availableResult ∧
    ByteObservationCorrect (totalFits ∧ availableFits) (exactTotal - exactAvailable) usedResult ∧
    match totalResult, availableResult, usedResult with
    | some (.ok (.signed total, ())), some (.ok (.signed available, ())),
        some (.ok (.signed used, ())) =>
        total.val = used.val + available.val
    | _, _, _ => True

theorem DiskStatByteAccountingCorrectReasonable_weaken (h : DiskStatByteAccountingCorrect) :
    DiskStatByteAccountingCorrectReasonable := fun s _ => h s

theorem DiskStatByteAccountingCorrectReasonable_proven : DiskStatByteAccountingCorrectReasonable := by
  intro s ⟨hs, hb, ha⟩ _
  obtain ⟨t, ht, htv, ht0, htm⟩ := diskProduct s.bsize s.blocks hs hb
  obtain ⟨a, hta, hav, ha0, ham⟩ := diskProduct s.bsize s.bavail hs ha
  have hf : IntTy.min .i64 ≤ t.val - a.val ∧ t.val - a.val ≤ IntTy.max .i64 := by
    change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807
    omega
  have hu : (JuliaLean.base.int.sub t a).val = t.val - a.val := by
    rw [JuliaLean.base.int.sub, JuliaLean.Proofs.base.int.sub_int_val, wrapInt_of_inRange .i64 _ hf]
  simp [diskStatProperty, ht, hta, JuliaLean.base.io.liftJl, bind, pure,
    ByteObservationCorrect, hu, htv, hav]

end Layer1

end JuliaLean.Proofs.base.file

namespace JuliaLean.Derived.Topic4.Group23
open JuliaLean JuliaLean.base.file JuliaLean.Proofs.base.file.Layer1

def diskStatCounterexample : DiskStat where
  ftype := JInt.wrap .u64 0
  bsize := JInt.wrap .u64 1
  blocks := JInt.wrap .u64 18446744073709551615
  bfree := JInt.wrap .u64 0
  bavail := JInt.wrap .u64 0
  files := JInt.wrap .u64 0
  ffree := JInt.wrap .u64 0
  fspare := List.replicate 4 (JInt.wrap .u64 0)

theorem FilesDiskstatStoredFields_refuted :
    ¬ JuliaLean.Proofs.base.file.Layer1.DiskStatStoredFieldsCorrect := by
  intro h
  have bad := (h diskStatCounterexample (by decide)).2.1
  cases bad

theorem FilesDiskstatByteAccounting_refuted :
    ¬ JuliaLean.Proofs.base.file.Layer1.DiskStatByteAccountingCorrect := by
  intro h
  have bad := (h diskStatCounterexample (by decide)).2.1
  exact bad (by decide)

end JuliaLean.Derived.Topic4.Group23

namespace JuliaLean.Proofs.base.file
open JuliaLean.Registry

namespace LegacyMethods

open JuliaLean JuliaLean.base.file

section InternalHelpers

variable {World Handle CString StatMemory IOBuf User Group Req StrBuf SizeRef Dirent Stream
  WString Chan Cmd Pipe IterObj DirPtr DiskBuf DiskStatRaw PathVal : Type}
  (ops : FileOps World Handle CString StatMemory IOBuf User Group Req StrBuf SizeRef Dirent
    Stream WString Chan Cmd Pipe IterObj DirPtr DiskBuf DiskStatRaw PathVal)

-- Source reference: base/file.jl:359-360 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
theorem isWithin_route (inner outer : String) :
    isWithin ops inner outer = (if inner == outer then pure true else do
      let boundary ← ops.joinpath [outer, ""]
      pure (inner.startsWith boundary)) := rfl

-- Source reference: base/file.jl:260 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
theorem delayedDeleteRef_route :
    delayedDeleteRef ops = (do
      let parent ← tempdirFn ops
      ops.joinpath [parent, "julia_delayed_deletes_ref"]) := rfl

end InternalHelpers

abbrev MoveAction (World Error Result : Type) :=
  World → Option (Except (Error × World) (Result × World))

def MvMethods : Prop :=
  ∀ (World Error Source Destination : Type)
    (replace noreplace : Source → Destination → MoveAction World Error Destination)
    (src : Source) (dst : Destination) (force : Bool) (world : World),
    mvWith replace noreplace src dst force world =
      if force then replace src dst world else noreplace src dst world

theorem mvMethods : MvMethods := by
  intro World Error Source Destination replace noreplace src dst force world
  cases force <;> rfl

theorem mvNoreplace_route
    {World Handle CString StatMemory IOBuf User Group Req StrBuf SizeRef Dirent Stream
      WString Chan Cmd Pipe IterObj DirPtr DiskBuf DiskStatRaw PathVal : Type}
    (ops : FileOps World Handle CString StatMemory IOBuf User Group Req StrBuf SizeRef Dirent
      Stream WString Chan Cmd Pipe IterObj DirPtr DiskBuf DiskStatRaw PathVal) (src dst : String) :
    mvNoreplace ops src dst = (do
      checkforMvCpCptree ops src dst "moving" false false
      tryCatchM (do let _ ← rename ops src dst; pure ()) (fun error => do
        if !isIOError ops error then throw error
        if isIOErrorCode ops error ops.uvEnoent then throw error
        let _ ← cp ops src dst false false
        rm ops src false true true)
      pure dst) := rfl

/-- Permissions are accepted exactly in the POSIX permission-bit range. -/
def CheckmodeMethod : Prop :=
  ∀ (World N : Type) (intOps : IntegerOps World N) (mode : N) (world : World),
    checkmode mode intOps world =
      if 0 ≤ intOps.value mode ∧ intOps.value mode ≤ 511 then
        some (.ok (mode, world))
      else some (.error (.jl (.argumentError "Mode must be between 0 and 511 = 0o777"), world))

theorem checkmodeMethod : CheckmodeMethod := by
  intro World N intOps mode world
  by_cases h : 0 ≤ intOps.value mode ∧ intOps.value mode ≤ 511
  · simp only [checkmode, h]
    rfl
  · simp only [checkmode, h]
    rfl

end LegacyMethods

def entries : List Entry := [
  { id := "files-method-mv", juliaFile := "base/file.jl"
    juliaFns := ["mv"]
    statement := "mv dispatches exactly to replacement or no-replacement behavior from the force keyword."
    source := "base/file.jl:505-511", status := .proven
    prop := ``LegacyMethods.MvMethods, thm := some ``LegacyMethods.mvMethods },
  { id := "files-method-checkmode", juliaFile := "base/file.jl"
    juliaFns := ["checkmode"]
    statement := "checkmode returns every integer in 0:0o777 and raises ArgumentError for every integer outside that interval."
    source := "base/file.jl:151-157", status := .proven
    prop := ``LegacyMethods.CheckmodeMethod, thm := some ``LegacyMethods.checkmodeMethod },
  { id := "files-diskstat-stored-fields", juliaFile := "base/file.jl",
    juliaFns := ["getproperty(::DiskStat, ::Symbol)", "propertynames(::DiskStat)", "diskstat"],
    statement := "Reading any advertised stored DiskStat property (ftype, bsize, blocks, bfree, bavail, files, ffree) returns the stored field, independently of whether the derived byte totals fit in Int64.",
    source := "base/file.jl:1664-1695 (DiskStat, getproperty, propertynames)", status := .refuted,
    prop := ``JuliaLean.Proofs.base.file.Layer1.DiskStatStoredFieldsCorrect, thm := some ``JuliaLean.Derived.Topic4.Group23.FilesDiskstatStoredFields_refuted,
    rprop := some ``Layer1.DiskStatStoredFieldsCorrectReasonable,
    rweaken := some ``Layer1.DiskStatStoredFieldsCorrectReasonable_weaken,
    rstatus := .proven, rthm := some ``Layer1.DiskStatStoredFieldsCorrectReasonable_proven,
    issue := "none found; related PR #42959 (queries: issues: DiskStat InexactError; issues: diskstat overflow; prs: DiskStat; issues: DiskStat)",
    notes := "Expected refutation: getproperty converts bsize*blocks to Int64 first, so bsize=1, blocks=typemax(UInt64) makes s.bsize throw InexactError." },
  { id := "files-diskstat-byte-accounting", juliaFile := "base/file.jl",
    juliaFns := ["getproperty(::DiskStat, ::Symbol)", "diskstat"],
    statement := "DiskStat total and available are exact when their byte counts are representable, used is exact when both are, and successful readings satisfy total = used + available; an unrepresentable total does not make a representable available count fail.",
    source := "base/file.jl:1664-1700 (DiskStat, getproperty, diskstat)", status := .refuted,
    prop := ``JuliaLean.Proofs.base.file.Layer1.DiskStatByteAccountingCorrect, thm := some ``JuliaLean.Derived.Topic4.Group23.FilesDiskstatByteAccounting_refuted,
    rprop := some ``Layer1.DiskStatByteAccountingCorrectReasonable,
    rweaken := some ``Layer1.DiskStatByteAccountingCorrectReasonable_weaken,
    rstatus := .proven, rthm := some ``Layer1.DiskStatByteAccountingCorrectReasonable_proven,
    issue := "none found; related PR #42959 (queries: issues: DiskStat InexactError; issues: diskstat overflow; prs: DiskStat; issues: DiskStat)",
    notes := "Expected refutation: bsize=1, blocks=typemax(UInt64), bavail=0 makes available throw InexactError because the total is converted first." }
]

end JuliaLean.Proofs.base.file
