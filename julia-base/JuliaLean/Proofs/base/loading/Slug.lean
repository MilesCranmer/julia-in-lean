import JuliaLean.base.loading
import JuliaLean.Proofs.base.int
import JuliaLean.Reasonable
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.loading.Models1Group9.Slug

open JuliaLean
open JuliaLean.base.loading.Models1Group9.Slug

/-- Positional digit spelling independent of the String table and integer loop. -/
def digitCode (digit : Nat) : Nat :=
  if digit < 26 then 65 + digit
  else if digit < 52 then 97 + (digit - 26)
  else 48 + (digit - 52)

/-- Raw allocator outcomes sufficient for the single exact-capacity operation.
This is a predicate on supplied primitive outcomes, not a correctness law for
any constructor. Zero-byte String and Memory use shared singleton objects,
while the mutable IOBuffer header is still allocated. -/
def Allocated (allocation : Allocation) (p : JInt .i64) : Prop :=
  allocation.bufferHeader = .allocated ∧
    (0 < p.val → allocation.stringBytes p.val.toNat = .allocated ∧
      allocation.memoryHeader = .allocated)

/-- Complete allocation-aware output invariant for every UInt32 input, Int64
precision, raw allocator outcome and fresh-memory contents. Any required
allocation failure propagates as OutOfMemoryError. If the required allocations
succeed, output has exactly max(p,0) least-significant-first base62 digits.
Nonpositive precision still depends on allocation of the IOBuffer object.
Expected digits use mathematical powers and ASCII ranges, not the encoder.
Source: base/loading.jl:185-198; base/iobuffer.jl:96-107,246-270;
base/strings/string.jl:184-185,195. -/
def OutputInvariant : Prop :=
  ∀ (V Ty : Type) (allocation : Allocation) (initial : Nat → UInt8)
    (contextValues : JuliaLean.base.show.AnyOps V Ty)
    (displaySize : JInt .i64 × JInt .i64) (x : JInt .u32) (p : JInt .i64),
    (Allocated allocation p →
      ∃ output, slug allocation initial contextValues displaySize x p = .ok output ∧
        output.bytes.length = p.val.toNat ∧
        ∀ index : Nat, index < output.bytes.length →
          ∃ byte, output.bytes[index]? = some byte ∧
            byte.toNat = digitCode ((x.val.toNat / 62 ^ index) % 62)) ∧
    (¬ Allocated allocation p →
      slug allocation initial contextValues displaySize x p =
        .error (.callback (.string .outOfMemory)))

end JuliaLean.Proofs.base.loading.Models1Group9.Slug


namespace JuliaLean.Proofs.base.loading.Models1Group9.CRCSlugs

open JuliaLean
open JuliaLean.base.loading
open JuliaLean.base.loading.Models1Group9.CRCSlugs

/-- Mathematical ASCII ranges of the package slug alphabet, independent of
its String table and the encoder's division/remainder implementation. -/
def IsDigit (byte : UInt8) : Prop :=
  (65 ≤ byte.toNat ∧ byte.toNat ≤ 90) ∨
  (97 ≤ byte.toNat ∧ byte.toNat ≤ 122) ∨
  (48 ≤ byte.toNat ∧ byte.toNat ≤ 57)

/-- Successful raw allocations for package_slug. This only inspects primitive
outcomes; it is not a correctness assumption about a Julia-level constructor. -/
def PackageAllocated (references : ReferenceAllocation)
    (allocation : JuliaLean.base.loading.Models1Group9.Slug.Allocation) (p : JInt64) : Prop :=
  references.uint128 = .allocated ∧
    JuliaLean.Proofs.base.loading.Models1Group9.Slug.Allocated allocation p

/-- Version_slug additionally allocates its private SHA1 tuple reference. -/
def VersionAllocated (references : ReferenceAllocation)
    (allocation : JuliaLean.base.loading.Models1Group9.Slug.Allocation) (p : JInt64) : Prop :=
  references.tuple = .allocated ∧ PackageAllocated references allocation p

/-- Independent output formatting and raw-allocation failure contract.
No encoder or checksum operation occurs in this predicate. Nonpositive widths
still require the source's RefValue and IOBuffer object allocations. -/
def Format (requiredAllocations : Prop) (p : JInt64)
    (result : Except (JuliaLean.base.strings.io.Error
      JuliaLean.base.loading.Models1Group9.Slug.OpError)
      JuliaLean.base.strings.io.JuliaString) : Prop :=
  (requiredAllocations →
    ∃ output, result = .ok output ∧
      output.bytes.length = p.val.toNat ∧ ∀ byte ∈ output.bytes, IsDigit byte) ∧
  (¬ requiredAllocations → result = .error (.callback (.string .outOfMemory)))

/-- Whole-domain package/version slug formatting. Every raw CRC result,
reference and buffer allocation outcome, fresh-memory byte and machine precision
is included. No runtime correctness law or success precondition is assumed.
SHA1's exact field length is its generated NTuple representation invariant.
Source: base/loading.jl:187-209; base/refvalue.jl:8. -/
def Formatting : Prop :=
  ∀ {V Ty : Type} (runtime : Runtime) (references : ReferenceAllocation)
      (allocation : JuliaLean.base.loading.Models1Group9.Slug.Allocation)
      (initial : Nat → UInt8)
      (contextValues : JuliaLean.base.show.AnyOps V Ty)
      (displaySize : JInt64 × JInt64) (uuid : JuliaLean.base.uuid.UUID)
      (sha1 : SHA 20) (p : JInt64),
    sha1.bytes.length = 20 →
    Format (PackageAllocated references allocation p) p
      (packageSlug runtime references allocation initial contextValues displaySize uuid p) ∧
    Format (VersionAllocated references allocation p) p
      (versionSlug runtime references allocation initial contextValues displaySize uuid sha1 p)

open JuliaLean.Registry


end JuliaLean.Proofs.base.loading.Models1Group9.CRCSlugs

namespace JuliaLean.Proofs.base.loading.Models1Group9.Slug
open JuliaLean
open JuliaLean.base.loading.Models1Group9.Slug

def OutputInvariantReasonable : Prop :=
  ∀ (V Ty : Type) (allocation : Allocation) (initial : Nat → UInt8)
    (contextValues : JuliaLean.base.show.AnyOps V Ty)
    (displaySize : JInt .i64 × JInt .i64) (x : JInt .u32) (p : JInt .i64),
    JuliaLean.Reasonable.ReasonableJInt displaySize.1 → JuliaLean.Reasonable.ReasonableJInt displaySize.2 →
    JuliaLean.Reasonable.ReasonableJInt x → JuliaLean.Reasonable.ReasonableJInt p →
    (Allocated allocation p →
      ∃ output, slug allocation initial contextValues displaySize x p = .ok output ∧
        output.bytes.length = p.val.toNat ∧
        ∀ index : Nat, index < output.bytes.length →
          ∃ byte, output.bytes[index]? = some byte ∧
            byte.toNat = digitCode ((x.val.toNat / 62 ^ index) % 62)) ∧
    (¬ Allocated allocation p →
      slug allocation initial contextValues displaySize x p =
        .error (.callback (.string .outOfMemory)))

theorem OutputInvariantReasonable_weaken :
    OutputInvariant → OutputInvariantReasonable := by
  intro h V Ty allocation initial contextValues displaySize x p _ _ _ _
  apply h V Ty allocation initial contextValues displaySize x p

end JuliaLean.Proofs.base.loading.Models1Group9.Slug

namespace JuliaLean.Proofs.base.loading.Models1Group9.CRCSlugs
open JuliaLean
open JuliaLean.base.loading
open JuliaLean.base.loading.Models1Group9.CRCSlugs

def FormattingReasonable : Prop :=
  ∀ {V Ty : Type} (runtime : Runtime) (references : ReferenceAllocation)
      (allocation : JuliaLean.base.loading.Models1Group9.Slug.Allocation)
      (initial : Nat → UInt8)
      (contextValues : JuliaLean.base.show.AnyOps V Ty)
      (displaySize : JInt64 × JInt64) (uuid : JuliaLean.base.uuid.UUID)
      (sha1 : SHA 20) (p : JInt64),
    JuliaLean.Reasonable.ReasonableJInt displaySize.1 → JuliaLean.Reasonable.ReasonableJInt displaySize.2 →
    JuliaLean.Reasonable.ReasonableJInt uuid.value →
    (JuliaLean.Reasonable.ReasonableInt sha1.bytes.length ∧ ∀ byte ∈ sha1.bytes, JuliaLean.Reasonable.ReasonableInt byte.toNat) →
    JuliaLean.Reasonable.ReasonableJInt p →
    sha1.bytes.length = 20 →
    Format (PackageAllocated references allocation p) p
      (packageSlug runtime references allocation initial contextValues displaySize uuid p) ∧
    Format (VersionAllocated references allocation p) p
      (versionSlug runtime references allocation initial contextValues displaySize uuid sha1 p)

theorem FormattingReasonable_weaken : Formatting → FormattingReasonable := by
  intro h V Ty runtime references allocation initial contextValues displaySize uuid sha1 p
    _ _ _ _ _ hwidth
  apply h runtime references allocation initial contextValues displaySize uuid sha1 p hwidth

end JuliaLean.Proofs.base.loading.Models1Group9.CRCSlugs

namespace JuliaLean.Proofs.base.loading.Models1Group9.SlugBuffer

/-! Buffer lemmas copied from the compiled `JuliaLean.Derived.StringsIOBuffer` proofs in
`Proofs/base/strings/io.lean`, with the byte write specialized to a buffer that already has room. -/

open JuliaLean JuliaLean.base.iobuffer JuliaLean.base.show JuliaLean.base.strings.io

set_option maxRecDepth 4096 in
theorem cbIVal (x : Int) (hlo : -2 ^ 63 ≤ x) (hhi : x ≤ 2 ^ 63 - 1) :
    (i x).val = x :=
  wrapInt_of_inRange .i64 x ⟨hlo, hhi⟩

set_option maxRecDepth 4096 in
theorem cbUVal (x : Int) (hlo : 0 ≤ x) (hhi : x ≤ 2 ^ 64 - 1) :
    (u x).val = x :=
  wrapInt_of_inRange .u64 x ⟨hlo, hhi⟩

set_option maxRecDepth 4096 in
theorem cbIAdd (a b : Int) : i a + i b = i (a + b) := by
  apply Subtype.ext
  change wrapInt .i64 (wrapInt .i64 a + wrapInt .i64 b) = wrapInt .i64 (a + b)
  simp only [wrapInt, IntTy.signed, IntTy.bits, ↓reduceIte]
  omega

set_option maxRecDepth 4096 in
theorem cbISub (a b : Int) : i a - i b = i (a - b) := by
  apply Subtype.ext
  change wrapInt .i64 (wrapInt .i64 a - wrapInt .i64 b) = wrapInt .i64 (a - b)
  simp only [wrapInt, IntTy.signed, IntTy.bits, ↓reduceIte]
  omega

set_option maxRecDepth 4096 in
theorem cbURemI (a : Int) (hlo : 0 ≤ a) (hhi : a < 2 ^ 63) :
    JInt.rem .i64 (u a) = i a := by
  unfold JInt.rem
  rw [cbUVal a hlo (by omega)]
  rfl

def cbBuf (bytes : List UInt8) (used : Nat) : BufferState :=
  { data := bytes, isMemory := true, reinit := false, readable := true,
    writable := true, seekable := true, append := false, size := i used,
    maxsize := imaxval, ptr := i (used + 1), offset := i 0, mark := i (-1) }

set_option maxRecDepth 4096 in
theorem cbGetOffset (bytes : List UInt8) (used : Nat) :
    getOffset (cbBuf bytes used) = i 0 := rfl

set_option maxRecDepth 4096 in
theorem cbUsedSpan (bytes : List UInt8) (used : Nat) :
    getUsedSpan (cbBuf bytes used) = .ok (i 1, i used) := rfl

set_option maxRecDepth 4096 in
theorem cbIMinLeft (a b : I) (h : a.val ≤ b.val) : imin a b = a := by
  unfold imin
  rw [ite_eq_right (by omega)]

set_option maxRecDepth 4096 in
theorem cbIMaxRight (a b : I) (h : a.val ≤ b.val) : imax a b = b := by
  unfold imax
  rw [ite_eq_right (by omega)]

set_option maxRecDepth 4096 in
theorem cbRangeLength (n : Nat) (hn : n < 2 ^ 63) : rangeLength (i 1) (i n) = i n := by
  have hnval := cbIVal n (by omega) (by omega)
  unfold rangeLength
  rw [hnval]
  change (if (n : Int) < 1 then i 0 else i n - i 1 + i 1) = i n
  split
  · have : n = 0 := by omega
    subst n
    rfl
  · rw [cbISub, cbIAdd, Int.sub_add_cancel]

set_option maxRecDepth 4096 in
theorem cbSlice (data : List UInt8) (n : Nat) : slice data 1 n = data.take n := by
  simp only [slice, Int.sub_self, Int.toNat_zero, List.drop_zero, Int.sub_add_cancel,
    Int.toNat_natCast]

theorem cbRunBind {ε σ α β : Type} (action : EStateM ε σ α)
    (next : α → EStateM ε σ β) (state : σ) :
    EStateM.run (EStateM.bind action next) state =
      match action.run state with
      | .ok value state => (next value).run state
      | .error error state => .error error state := by rfl

theorem cbRunPure {ε σ α : Type} (value : α) (state : σ) :
    EStateM.run (EStateM.pure value : EStateM ε σ α) state = .ok value state := rfl

theorem cbRunGet {ε σ : Type} (state : σ) :
    (get : EStateM ε σ σ).run state = .ok state state := rfl

theorem cbRunSet {ε σ : Type} (state old : σ) :
    EStateM.run (EStateM.set state : EStateM ε σ PUnit) old = .ok ⟨⟩ state := rfl

/-- Rewriting with this equation avoids a kernel definitional check between a monadic action
applied to a concrete buffer and its `EStateM.run` form, which would evaluate the action. -/
theorem cbRunApply {ε σ α : Type} (action : EStateM ε σ α) (state : σ) :
    EStateM.run action state = action state := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem cbAvailable (data : List UInt8) (used : Nat) (hu : used ≤ data.length)
    (hc : data.length < 2 ^ 63) :
    imin (i data.length - ((cbBuf data used).ptr - i 1))
      ((cbBuf data used).maxsize - ((cbBuf data used).ptr - i 1 - getOffset (cbBuf data used))) =
      i ((data.length : Int) - used) := by
  change imin (i data.length - (i ((used : Int) + 1) - i 1))
    (imaxval - (i ((used : Int) + 1) - i 1 - i 0)) = _
  simp only [cbISub, Int.add_sub_cancel, Int.sub_zero, imaxval]
  apply cbIMinLeft
  rw [cbIVal _ (by omega) (by omega), cbIVal _ (by omega) (by omega)]
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem cbRoomEnough (data : List UInt8) (used count : Nat)
    (henough : used + count ≤ data.length) (hc : data.length < 2 ^ 63) :
    (ensureroom (u count)).run (cbBuf data used) = .ok () (cbBuf data used) := by
  have hav := cbAvailable data used (by omega) hc
  have hrem := cbURemI count (by omega) (by omega)
  simp only [ensureroom, bind, pure, set, cbRunBind, cbRunGet]
  simp only [show (cbBuf data used).writable = true from rfl,
    show (cbBuf data used).reinit = false from rfl,
    show (cbBuf data used).append = false from rfl,
    Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]
  simp only [show (cbBuf data used).data = data from rfl]
  rw [hav, hrem]
  rw [cbIVal _ (by omega) (by omega), cbIVal _ (by omega) (by omega)]
  rw [ite_eq_right (by omega)]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem cbTakeString (data : List UInt8) (used : Nat) (hu : used < 2 ^ 63) :
    ∃ final, takestring.run (cbBuf data used) = .ok (data.take used) final := by
  simp only [takestring, bind, pure, set, cbRunBind, cbRunGet,
    show (cbBuf data used).isMemory = true from rfl,
    show (cbBuf data used).reinit = false from rfl,
    show (cbBuf data used).writable = true from rfl,
    Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
  rw [cbUsedSpan]
  simp only [lift, bind, pure, set, cbRunPure, cbRunBind, cbRunSet]
  rw [cbRangeLength used hu, cbIVal _ (by omega) (by omega)]
  by_cases hz : used = 0
  · subst used
    simp only [Int.natCast_zero, ite_true, List.take_zero]
    exact ⟨_, rfl⟩
  · rw [ite_eq_right (by omega : ¬(used : Int) = 0)]
    simp only [show (cbBuf data used).data = data from rfl,
      show (i 1).val = (1 : Int) from rfl, cbSlice]
    exact ⟨_, rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- `write(io, a::UInt8)` after `ensureroom` left an appendable buffer `next` with room. -/
theorem cbWriteByteRun (value : UInt8) (initial next : BufferState) (out : List UInt8)
    (hroom : (ensureroom (u 1)).run initial = .ok () next)
    (happend : next.append = false)
    (hbound : ¬ (next.ptr - getOffset next).val > next.maxsize.val)
    (hset : setChecked next.data next.ptr value = .ok out) :
    (writeByte value).run initial = .ok (i 1)
      { next with data := out, size := imax next.size next.ptr, ptr := next.ptr + i 1 } := by
  unfold writeByte
  simp only [bind]
  rw [cbRunBind, hroom]
  simp only []
  rw [cbRunBind, cbRunGet]
  simp only []
  rw [happend]
  simp only [Bool.false_eq_true, ite_false]
  split
  · rename_i hbad
    exact absurd hbad hbound
  · try simp only [pure, set, bind]
    rw [cbRunBind, hset]
    simp only [lift, pure]
    rw [cbRunPure]
    simp only []
    rw [cbRunBind, cbRunSet]
    rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem cbUpdatedByte (grown out : List UInt8) (used : Nat) (ht : used + 1 < 2 ^ 63) :
    { (cbBuf grown used) with
      data := out
      size := imax (cbBuf grown used).size (cbBuf grown used).ptr
      ptr := (cbBuf grown used).ptr + i 1 } = cbBuf out (used + 1) := by
  have hsize : imax (i used) (i ((used : Int) + 1)) = i ((used : Int) + 1) := by
    apply cbIMaxRight
    rw [cbIVal _ (by omega) (by omega), cbIVal _ (by omega) (by omega)]
    omega
  simp only [cbBuf, hsize, cbIAdd,
    show ((used + 1 : Nat) : Int) = (used : Int) + 1 from by omega]

set_option maxRecDepth 4096 in
theorem cbSetTake (grown : List UInt8) (used : Nat) (value : UInt8) (h : used < grown.length) :
    (grown.set used value).take (used + 1) = grown.take used ++ [value] := by
  induction grown generalizing used with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons x rest ih =>
    cases used with
    | zero => rfl
    | succ n =>
      have hn : n < rest.length := by
        simp only [List.length_cons] at h
        omega
      simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
      rw [ih n hn]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- One byte written into a buffer whose storage already has room; no growth occurs. -/
theorem cbByteInPlace (value : UInt8) (data : List UInt8) (used : Nat)
    (hroom : used + 1 ≤ data.length) (hc : data.length < 2 ^ 63) :
    writeByte value (cbBuf data used) = .ok (i 1) (cbBuf (data.set used value) (used + 1)) := by
  have hroomRun := cbRoomEnough data used 1 hroom hc
  have hptr : ((cbBuf data used).ptr - getOffset (cbBuf data used)).val =
      (used : Int) + 1 := by
    rw [cbGetOffset]
    change (i ((used : Int) + 1) - i 0).val = _
    rw [cbISub, Int.sub_zero, cbIVal _ (by omega) (by omega)]
  have hbound : ¬ ((cbBuf data used).ptr - getOffset (cbBuf data used)).val >
      (cbBuf data used).maxsize.val := by
    rw [hptr]
    change ¬ ((used : Int) + 1) > (2 ^ 63 - 1 : Int)
    omega
  have hset : setChecked (cbBuf data used).data (cbBuf data used).ptr value =
      .ok (data.set used value) := by
    change setChecked data (i ((used : Int) + 1)) value = _
    unfold setChecked
    rw [cbIVal _ (by omega) (by omega)]
    rw [ite_eq_left (by omega)]
    have he : ((used : Int) + 1 - 1).toNat = used := by omega
    rw [he]
  have hrun := cbWriteByteRun value (cbBuf data used) (cbBuf data used)
    (data.set used value) hroomRun rfl hbound hset
  rw [cbUpdatedByte data (data.set used value) used (by omega), cbRunApply] at hrun
  exact hrun

end JuliaLean.Proofs.base.loading.Models1Group9.SlugBuffer

namespace JuliaLean.Proofs.base.loading.Models1Group9.Slug
open JuliaLean JuliaLean.base
open JuliaLean.base.loading.Models1Group9.Slug
open JuliaLean.Proofs.base.int
open JuliaLean.Proofs.base.loading.Models1Group9.SlugBuffer
  (cbIVal cbBuf cbRunApply cbTakeString cbSetTake cbByteInPlace)

private def batchSlugWord (n : Nat) : JInt .u32 := JInt.wrap .u32 n

private theorem batchSlugWordVal (n : Nat) (h : n < 2 ^ 32) :
    (batchSlugWord n).val = n := by
  exact wrapInt_of_inRange .u32 (n : Int) (by
    change 0 ≤ (n : Int) ∧ (n : Int) ≤ 4294967295
    omega)

private theorem batchSlugDivrem (n : Nat) (h : n < 2 ^ 32) :
    div.divremBitIntegerToZero (batchSlugWord n) (int.lit .u32 62) =
      .ok (batchSlugWord (n / 62), batchSlugWord (n % 62)) := by
  have hn := batchSlugWordVal n h
  have h62 : (int.lit .u32 62).val = 62 := rfl
  have hquot : n / 62 < 2 ^ 32 := by omega
  have hq := batchSlugWordVal (n / 62) hquot
  have hcast : (n : Int).tdiv 62 = (n / 62 : Nat) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
    exact (Int.natCast_ediv n 62).symm
  have hd : div.divBitIntegerToZero (batchSlugWord n) (int.lit .u32 62) =
      .ok (batchSlugWord (n / 62)) := by
    rw [div.divBitIntegerToZero, div.div_BitInteger_ToZero, divSame_eq, hn, h62]
    simp only [IntTy.signed, Bool.false_eq_true, false_and, or_false,
      show ¬ (62 : Int) = 0 by decide, if_false, hcast]
    rfl
  have hr : div.bitSub (batchSlugWord n)
      (div.bitMul (batchSlugWord (n / 62)) (int.lit .u32 62)) =
        batchSlugWord (n % 62) := by
    apply Subtype.ext
    change wrapInt .u32 ((batchSlugWord n).val -
      (div.bitMul (batchSlugWord (n / 62)) (int.lit .u32 62)).val) = _
    rw [div.bitMul, mulSame_val, hn, hq, h62, wrapInt_sub_right]
    change wrapInt .u32 ((n : Int) - (n / 62 : Nat) * 62) =
      wrapInt .u32 (n % 62 : Nat)
    congr 1
    omega
  simp only [div.divremBitIntegerToZero, IntTy.signed, Bool.false_eq_true,
    if_false, div.divrem_Integer_Directed, hd, hr, Bind.bind, Except.bind,
    Pure.pure, Except.pure, reduceCtorEq, if_true]

/-- The Int index `1 + d` with an explicit Int cast instead of a congruence on `wrapInt`. -/
private theorem batchSlugIndex (digit : Nat) (h : digit < 62) :
    int.add (int.lit .i64 1) (int.widenTo .i64 (batchSlugWord digit)) =
      int.lit .i64 (digit + 1) := by
  apply Subtype.ext
  rw [int.add, add_int_val, widenTo_val, batchSlugWordVal digit (by omega)]
  have hw : wrapInt .i64 (digit : Int) = digit := cbIVal _ (by omega) (by omega)
  have hone : (int.lit .i64 1).val = 1 := cbIVal 1 (by omega) (by omega)
  have hrhs : (int.lit .i64 (digit + 1)).val = (digit : Int) + 1 :=
    cbIVal _ (by omega) (by omega)
  have hsum : (1 : Int) + (digit : Int) = (digit : Int) + 1 := Int.add_comm _ _
  rw [hw, hone, hrhs, hsum]
  exact cbIVal _ (by omega) (by omega)

private def batchSlugByte (digit : Nat) : UInt8 := UInt8.ofNat (digitCode digit)

private def batchSlugChar (digit : Nat) : UInt32 :=
  UInt32.ofNat (digitCode digit * 16777216)

private theorem batchSlugAlphabetTable :
    ∀ digit : Fin 62,
      strings.string.stringGetindex alphabet (int.lit .i64 (digit.val + 1)) =
          .ok (batchSlugChar digit.val) ∧
      strings.io.charUtf8Bytes (batchSlugChar digit.val) = [batchSlugByte digit.val] ∧
      (batchSlugByte digit.val).toNat = digitCode digit.val := by
  decide

private theorem batchSlugTableAt (digit : Nat) (h : digit < 62) :
    strings.string.stringGetindex alphabet (int.lit .i64 (digit + 1)) =
        .ok (batchSlugChar digit) ∧
      strings.io.charUtf8Bytes (batchSlugChar digit) = [batchSlugByte digit] ∧
      (batchSlugByte digit).toNat = digitCode digit :=
  batchSlugAlphabetTable ⟨digit, h⟩

private def batchSlugDigits : Nat → Nat → List UInt8
  | 0, _ => []
  | count + 1, n => batchSlugByte (n % 62) :: batchSlugDigits count (n / 62)

private theorem batchSlugDigitsLength (count n : Nat) :
    (batchSlugDigits count n).length = count := by
  induction count generalizing n with
  | zero => rfl
  | succ count ih => simp only [batchSlugDigits, List.length_cons, ih]

private theorem batchSlugDigitsAt (count n index : Nat) (h : index < count) :
    ∃ byte, (batchSlugDigits count n)[index]? = some byte ∧
      byte.toNat = digitCode ((n / 62 ^ index) % 62) := by
  induction count generalizing n index with
  | zero => omega
  | succ count ih =>
      cases index with
      | zero =>
          refine ⟨batchSlugByte (n % 62), rfl, ?_⟩
          simpa only [Nat.pow_zero, Nat.div_one] using
            (batchSlugAlphabetTable ⟨n % 62, Nat.mod_lt _ (by decide)⟩).2.2
      | succ index =>
          obtain ⟨byte, hat, hvalue⟩ := ih (n / 62) index (by omega)
          refine ⟨byte, hat, ?_⟩
          rw [Nat.pow_succ, Nat.mul_comm (62 ^ index) 62,
            ← Nat.div_div_eq_div_mul]
          exact hvalue

private theorem batchSlugNative (p : JInt .i64) :
    int.convert .i64 p = .ok p := by
  unfold int.convert JInt.convert
  rw [dite_eq_left p.property]

private theorem batchSlugMaxVal : iobuffer.imaxval.val = 2 ^ 63 - 1 :=
  cbIVal _ (by omega) (by omega)

private theorem batchSlugZeroVal : iobuffer.zero.val = 0 :=
  cbIVal 0 (by omega) (by omega)

private theorem batchSlugNegative : int.lt iobuffer.imaxval iobuffer.zero = false := by
  rw [lt_eq, batchSlugMaxVal, batchSlugZeroVal]
  exact decide_eq_false (by omega)

private theorem batchSlugFlags :
    iobuffer.openFlags (some true) (some true) none (some true) none =
      { read := true, write := true, create := true, truncate := true, append := false } :=
  rfl

private theorem batchSlugCsizeOf (x : JInt .i64) (n : Nat) (hx : x.val = n)
    (h : n ≤ 9223372036854775807) :
    int.convert .u64 x = .ok (JInt.wrap .u64 n) := by
  have hf : IntTy.u64.min ≤ x.val ∧ x.val ≤ IntTy.u64.max := by
    rw [hx]
    change 0 ≤ (n : Int) ∧ (n : Int) ≤ 18446744073709551615
    omega
  unfold int.convert JInt.convert
  rw [dite_eq_left hf]
  apply congrArg Except.ok
  apply Subtype.ext
  change x.val = wrapInt .u64 n
  rw [hx, wrapInt_of_inRange .u64 _ (by
    change 0 ≤ (n : Int) ∧ (n : Int) ≤ 18446744073709551615
    omega)]

/-- `min(typemax(Int), max(0, p))` when the minimum's second type index elaborates as `Int`. -/
private theorem batchSlugCsizeA (p : JInt .i64) :
    @int.convert .u64 .i64
        (@int.jmin .i64 .i64 iobuffer.imaxval (int.jmax iobuffer.zero p)) =
      .ok (JInt.wrap .u64 p.val.toNat) := by
  have hp := p.property
  change -9223372036854775808 ≤ p.val ∧ p.val ≤ 9223372036854775807 at hp
  have hval : (@int.jmin .i64 .i64 iobuffer.imaxval (int.jmax iobuffer.zero p)).val =
      p.val.toNat := by
    refine (@jmin_val .i64 .i64 iobuffer.imaxval (int.jmax iobuffer.zero p)).trans ?_
    rw [jmax_val, batchSlugMaxVal, batchSlugZeroVal]
    omega
  exact batchSlugCsizeOf _ _ hval (by omega)

/-- The same capacity when the minimum's second type index is `promote(Int, Int)`. -/
private theorem batchSlugCsizeB (p : JInt .i64) :
    @int.convert .u64 .i64
        (@int.jmin .i64 (IntTy.promote .i64 .i64) iobuffer.imaxval
          (int.jmax iobuffer.zero p)) =
      .ok (JInt.wrap .u64 p.val.toNat) := by
  have hp := p.property
  change -9223372036854775808 ≤ p.val ∧ p.val ≤ 9223372036854775807 at hp
  have hval : (@int.jmin .i64 (IntTy.promote .i64 .i64) iobuffer.imaxval
      (int.jmax iobuffer.zero p)).val = p.val.toNat := by
    rw [jmin_val, jmax_val, batchSlugMaxVal, batchSlugZeroVal]
    omega
  exact batchSlugCsizeOf _ _ hval (by omega)

private theorem batchSlugAllocate (allocation : Allocation) (initial : Nat → UInt8)
    (n : Nat) (h : n ≤ 9223372036854775807) :
    allocateString allocation initial (JInt.wrap .u64 n) =
      if n = 0 then pure []
      else match allocation.stringBytes n with
        | .allocated => pure ((List.range n).map initial)
        | .outOfMemory => strings.io.throwCallback (.string .outOfMemory) := by
  have hn : (JInt.wrap .u64 n).val = n :=
    wrapInt_of_inRange .u64 _ (by
      change 0 ≤ (n : Int) ∧ (n : Int) ≤ 18446744073709551615
      omega)
  have hlarge : ¬ 2 ^ 64 - 10 < n := by omega
  funext state
  unfold allocateString
  simp only [hn, Int.toNat_natCast]
  by_cases hz : n = 0
  · subst n
    rfl
  · cases ha : allocation.stringBytes n <;>
      simp [strings.string.jlAllocString, hz, hlarge, ha, liftString,
        strings.io.throwCallback, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]

/-- IOBuffer construction once the String and Memory allocations have succeeded. -/
private theorem batchSlugBufferAfter (allocation : Allocation) (initial : Nat → UInt8)
    (p : JInt .i64) (data : List UInt8)
    (hA : ∀ s, allocateString allocation initial (JInt.wrap .u64 p.val.toNat) s = .ok data s)
    (hM : ∀ s, stringToMemory allocation data s = .ok data s) :
    (allocation.bufferHeader = .allocated →
      newBufferState allocation initial p = .ok (cbBuf data 0)) ∧
    (allocation.bufferHeader = .outOfMemory →
      newBufferState allocation initial p = .error (.callback (.string .outOfMemory))) := by
  constructor
  · intro hb
    unfold newBufferState
    simp only [iobuffer.iobufferEmpty, iobuffer.source_IOBuffer_empty,
      iobuffer.bitsConversions, iobuffer.liftNative, iobuffer.liftIO, Except.mapError,
      batchSlugNative, batchSlugNegative, Bool.false_eq_true, ite_false,
      batchSlugCsizeA, batchSlugCsizeB, iobuffer.source_StringMemory,
      strings.string.stringN, strings.string.unsafeWrapMemory, hA, hM,
      iobuffer.source_new_generic_iobuffer, iobuffer.nativeInt, batchSlugFlags, access, hb,
      strings.io.liftBuffer, iobuffer.bufferAccess, iobuffer.bufferFields,
      iobuffer.updateBufferFields, iobuffer.newBuf, strings.io.throwCallback,
      Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
      get, getThe, MonadStateOf.get, EStateM.get, set, MonadStateOf.set, EStateM.set,
      modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
    try rfl
  · intro hb
    unfold newBufferState
    simp only [iobuffer.iobufferEmpty, iobuffer.source_IOBuffer_empty,
      iobuffer.bitsConversions, iobuffer.liftNative, iobuffer.liftIO, Except.mapError,
      batchSlugNative, batchSlugNegative, Bool.false_eq_true, ite_false,
      batchSlugCsizeA, batchSlugCsizeB, iobuffer.source_StringMemory,
      strings.string.stringN, strings.string.unsafeWrapMemory, hA, hM,
      iobuffer.source_new_generic_iobuffer, iobuffer.nativeInt, batchSlugFlags, access, hb,
      strings.io.liftBuffer, iobuffer.bufferAccess, iobuffer.bufferFields,
      iobuffer.updateBufferFields, iobuffer.newBuf, strings.io.throwCallback,
      Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
      get, getThe, MonadStateOf.get, EStateM.get, set, MonadStateOf.set, EStateM.set,
      modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]

/-- A failed String allocation stops IOBuffer construction with OutOfMemoryError. -/
private theorem batchSlugBufferAllocFail (allocation : Allocation) (initial : Nat → UInt8)
    (p : JInt .i64)
    (hA : ∀ s, allocateString allocation initial (JInt.wrap .u64 p.val.toNat) s =
      .error (.callback (.string .outOfMemory)) s) :
    newBufferState allocation initial p = .error (.callback (.string .outOfMemory)) := by
  unfold newBufferState
  simp only [iobuffer.iobufferEmpty, iobuffer.source_IOBuffer_empty,
    iobuffer.bitsConversions, iobuffer.liftNative, iobuffer.liftIO, Except.mapError,
    batchSlugNative, batchSlugNegative, Bool.false_eq_true, ite_false,
    batchSlugCsizeA, batchSlugCsizeB, iobuffer.source_StringMemory,
    strings.string.stringN, strings.string.unsafeWrapMemory, hA,
    Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]

/-- A failed Memory header allocation stops IOBuffer construction with OutOfMemoryError. -/
private theorem batchSlugBufferMemoryFail (allocation : Allocation) (initial : Nat → UInt8)
    (p : JInt .i64) (data : List UInt8)
    (hA : ∀ s, allocateString allocation initial (JInt.wrap .u64 p.val.toNat) s = .ok data s)
    (hM : ∀ s, stringToMemory allocation data s =
      .error (.callback (.string .outOfMemory)) s) :
    newBufferState allocation initial p = .error (.callback (.string .outOfMemory)) := by
  unfold newBufferState
  simp only [iobuffer.iobufferEmpty, iobuffer.source_IOBuffer_empty,
    iobuffer.bitsConversions, iobuffer.liftNative, iobuffer.liftIO, Except.mapError,
    batchSlugNative, batchSlugNegative, Bool.false_eq_true, ite_false,
    batchSlugCsizeA, batchSlugCsizeB, iobuffer.source_StringMemory,
    strings.string.stringN, strings.string.unsafeWrapMemory, hA, hM,
    Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]

private theorem batchSlugBufferNormal (allocation : Allocation) (initial : Nat → UInt8)
    (p : JInt .i64) :
    (Allocated allocation p →
      newBufferState allocation initial p =
        .ok (cbBuf ((List.range p.val.toNat).map initial) 0)) ∧
    (¬ Allocated allocation p →
      newBufferState allocation initial p = .error (.callback (.string .outOfMemory))) := by
  have hp := p.property
  change -9223372036854775808 ≤ p.val ∧ p.val ≤ 9223372036854775807 at hp
  have hn : p.val.toNat ≤ 9223372036854775807 := by omega
  have hallocate := batchSlugAllocate allocation initial p.val.toNat hn
  by_cases hz : p.val.toNat = 0
  · have hp0 : ¬ 0 < p.val := by omega
    have hD : (List.range p.val.toNat).map initial = [] := by rw [hz]; rfl
    have hA : ∀ s, allocateString allocation initial (JInt.wrap .u64 p.val.toNat) s =
        .ok [] s := by
      intro s
      rw [hallocate]
      simp only [if_pos hz, Pure.pure, EStateM.pure]
    have hM : ∀ s, stringToMemory allocation [] s = .ok [] s := fun _ => rfl
    have hbuf := batchSlugBufferAfter allocation initial p [] hA hM
    rw [hD]
    cases hb : allocation.bufferHeader with
    | allocated =>
        exact ⟨fun _ => hbuf.1 hb, fun ha => absurd ⟨hb, fun h => absurd h hp0⟩ ha⟩
    | outOfMemory =>
        exact ⟨fun ha => absurd (hb.symm.trans ha.1) (by decide), fun _ => hbuf.2 hb⟩
  · have hp0 : 0 < p.val := by omega
    have hlen : ((List.range p.val.toNat).map initial).length = p.val.toNat := by
      rw [List.length_map, List.length_range]
    have hne : ((List.range p.val.toNat).map initial).isEmpty = false := by
      cases hD : (List.range p.val.toNat).map initial with
      | nil =>
          rw [hD] at hlen
          simp only [List.length_nil] at hlen
          omega
      | cons head tail => rfl
    cases hs : allocation.stringBytes p.val.toNat with
    | outOfMemory =>
        have hA : ∀ s, allocateString allocation initial (JInt.wrap .u64 p.val.toNat) s =
            .error (.callback (.string .outOfMemory)) s := by
          intro s
          rw [hallocate]
          simp only [if_neg hz, hs, strings.io.throwCallback]
        have hfail := batchSlugBufferAllocFail allocation initial p hA
        exact ⟨fun ha => absurd (hs.symm.trans (ha.2 hp0).1) (by decide), fun _ => hfail⟩
    | allocated =>
        have hA : ∀ s, allocateString allocation initial (JInt.wrap .u64 p.val.toNat) s =
            .ok ((List.range p.val.toNat).map initial) s := by
          intro s
          rw [hallocate]
          simp only [if_neg hz, hs, Pure.pure, EStateM.pure]
        cases hm : allocation.memoryHeader with
        | outOfMemory =>
            have hM : ∀ s, stringToMemory allocation ((List.range p.val.toNat).map initial) s =
                .error (.callback (.string .outOfMemory)) s := by
              intro s
              simp only [stringToMemory, hne, hm, Bool.false_eq_true, ite_false,
                strings.io.throwCallback]
            have hfail := batchSlugBufferMemoryFail allocation initial p _ hA hM
            exact ⟨fun ha => absurd (hm.symm.trans (ha.2 hp0).2) (by decide), fun _ => hfail⟩
        | allocated =>
            have hM : ∀ s, stringToMemory allocation ((List.range p.val.toNat).map initial) s =
                .ok ((List.range p.val.toNat).map initial) s := by
              intro s
              simp only [stringToMemory, hne, hm, Bool.false_eq_true, ite_false,
                Pure.pure, EStateM.pure]
            have hbuf := batchSlugBufferAfter allocation initial p _ hA hM
            cases hb : allocation.bufferHeader with
            | allocated =>
                exact ⟨fun _ => hbuf.1 hb, fun ha => absurd ⟨hb, fun _ => ⟨hs, hm⟩⟩ ha⟩
            | outOfMemory =>
                exact ⟨fun ha => absurd (hb.symm.trans ha.1) (by decide), fun _ => hbuf.2 hb⟩

private def batchSlugByteStep (byte : UInt8) (count : iobuffer.I) :
    strings.io.BufferShowM OpError (ForInStep iobuffer.I) := do
  let written ← strings.io.liftBuffer (iobuffer.writeByte byte)
  pure (.yield (int.add count written))

private theorem batchSlugWriteCharAction {V : Type} (displaySize : JInt .i64 × JInt .i64)
    (c : UInt32) :
    strings.io.writeChar (strings.io.bufferCharIO (E := OpError) (V := V) displaySize)
        (.plain ()) c =
      EStateM.bind (forIn (strings.io.charUtf8Bytes c) (int.lit .i64 0) batchSlugByteStep)
        (fun count => pure count) := rfl

private theorem batchSlugWriteCharRun {V : Type} (displaySize : JInt .i64 × JInt .i64)
    (c : UInt32) (byte : UInt8) (hbytes : strings.io.charUtf8Bytes c = [byte])
    (state next : iobuffer.BufferState) (written : iobuffer.I)
    (hwrite : iobuffer.writeByte byte state = .ok written next) :
    strings.io.writeChar (strings.io.bufferCharIO (E := OpError) (V := V) displaySize)
        (.plain ()) c state = .ok (int.add (int.lit .i64 0) written) next := by
  rw [batchSlugWriteCharAction, hbytes]
  simp only [List.forIn_cons, List.forIn_nil, batchSlugByteStep, strings.io.liftBuffer,
    hwrite, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]

private theorem batchSlugWriteChar {V : Type} (displaySize : JInt .i64 × JInt .i64)
    (c : UInt32) (byte : UInt8) (hbytes : strings.io.charUtf8Bytes c = [byte])
    (data : List UInt8) (used : Nat) (hroom : used + 1 ≤ data.length)
    (hc : data.length < 2 ^ 63) :
    strings.io.writeChar (strings.io.bufferCharIO (E := OpError) (V := V) displaySize)
        (.plain ()) c (cbBuf data used) =
      .ok (int.add (int.lit .i64 0) (iobuffer.i 1)) (cbBuf (data.set used byte) (used + 1)) :=
  batchSlugWriteCharRun displaySize c byte hbytes _ _ _ (cbByteInPlace byte data used hroom hc)

private def batchSlugStep {V : Type} (displaySize : JInt .i64 × JInt .i64)
    (_index : JInt .i64) (y : JInt .u32) :
    strings.io.BufferShowM OpError (ForInStep (JInt .u32)) := do
  let (quotient, digit) ← liftArithmetic
    (div.divremBitIntegerToZero y (int.lit .u32 62))
  let index := int.add (int.lit .i64 1) (int.widenTo .i64 digit)
  let char ← liftString (strings.string.stringGetindex alphabet index)
  let _ ← strings.io.writeChar (strings.io.bufferCharIO (V := V) displaySize) (.plain ()) char
  pure (.yield quotient)

private theorem batchSlugStepApplied {V : Type} (displaySize : JInt .i64 × JInt .i64)
    (index : JInt .i64) (y quotient digit : JInt .u32) (char : UInt32)
    (state next : iobuffer.BufferState) (written : iobuffer.I)
    (hdiv : div.divremBitIntegerToZero y (int.lit .u32 62) = .ok (quotient, digit))
    (hchar : strings.string.stringGetindex alphabet
      (int.add (int.lit .i64 1) (int.widenTo .i64 digit)) = .ok char)
    (hwrite : strings.io.writeChar (strings.io.bufferCharIO (E := OpError) (V := V) displaySize)
      (.plain ()) char state = .ok written next) :
    batchSlugStep (V := V) displaySize index y state = .ok (.yield quotient) next := by
  simp only [batchSlugStep, hdiv, liftArithmetic, hchar, liftString, hwrite,
    Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]

private theorem batchSlugStepRun {V : Type} (displaySize : JInt .i64 × JInt .i64)
    (index : JInt .i64) (n : Nat) (hn : n < 2 ^ 32) (data : List UInt8) (used : Nat)
    (hroom : used + 1 ≤ data.length) (hc : data.length < 2 ^ 63) :
    batchSlugStep (V := V) displaySize index (batchSlugWord n) (cbBuf data used) =
      .ok (.yield (batchSlugWord (n / 62)))
        (cbBuf (data.set used (batchSlugByte (n % 62))) (used + 1)) := by
  have hd : n % 62 < 62 := Nat.mod_lt _ (by decide)
  have htable := batchSlugTableAt (n % 62) hd
  have hwrite := batchSlugWriteChar (V := V) displaySize (batchSlugChar (n % 62))
    (batchSlugByte (n % 62)) htable.2.1 data used hroom hc
  apply batchSlugStepApplied displaySize index _ _ _ _ _ _ _ (batchSlugDivrem n hn) _ hwrite
  rw [batchSlugIndex (n % 62) hd]
  exact htable.1

private theorem batchSlugForInCons {V : Type} (displaySize : JInt .i64 × JInt .i64)
    (index : JInt .i64) (indices : List (JInt .i64)) (y y' : JInt .u32)
    (state next : iobuffer.BufferState)
    (hstep : batchSlugStep (V := V) displaySize index y state = .ok (.yield y') next) :
    (forIn (index :: indices) y (batchSlugStep (V := V) displaySize)) state =
      (forIn indices y' (batchSlugStep (V := V) displaySize)) next := by
  simp only [List.forIn_cons, hstep, Bind.bind, EStateM.bind]

private theorem batchSlugLoop {V : Type} (displaySize : JInt .i64 × JInt .i64)
    (indices : List (JInt .i64)) (n : Nat) (hn : n < 2 ^ 32)
    (data : List UInt8) (used : Nat)
    (hroom : used + indices.length ≤ data.length) (hc : data.length < 2 ^ 63) :
    ∃ final output,
      (forIn indices (batchSlugWord n) (batchSlugStep (V := V) displaySize))
          (cbBuf data used) =
        .ok final (cbBuf output (used + indices.length)) ∧
      output.take (used + indices.length) = data.take used ++ batchSlugDigits indices.length n ∧
      output.length = data.length := by
  induction indices generalizing n data used with
  | nil =>
      refine ⟨batchSlugWord n, data, ?_, ?_, rfl⟩
      · simp only [List.forIn_nil, List.length_nil, Nat.add_zero, Pure.pure, EStateM.pure]
      · simp only [List.length_nil, Nat.add_zero, batchSlugDigits, List.append_nil]
  | cons index indices ih =>
      have hlen : (index :: indices).length = indices.length + 1 := rfl
      rw [hlen] at hroom ⊢
      have h1 : used + 1 ≤ data.length := by omega
      have hstep := batchSlugStepRun (V := V) displaySize index n hn data used h1 hc
      have hset : (data.set used (batchSlugByte (n % 62))).length = data.length := by
        simp only [List.length_set]
      obtain ⟨final, output, hrest, htake, hout⟩ := ih (n / 62) (by omega)
        (data.set used (batchSlugByte (n % 62))) (used + 1)
        (by rw [hset]; omega) (by rw [hset]; exact hc)
      refine ⟨final, output, ?_, ?_, ?_⟩
      · rw [batchSlugForInCons displaySize index indices (batchSlugWord n)
          (batchSlugWord (n / 62)) _ _ hstep,
          show used + (indices.length + 1) = used + 1 + indices.length by omega]
        exact hrest
      · rw [show used + (indices.length + 1) = used + 1 + indices.length by omega, htake,
          cbSetTake data used _ (by omega)]
        simp only [batchSlugDigits, List.append_assoc, List.singleton_append]
      · rw [hout, hset]

private theorem batchSlugRange (p : JInt .i64) :
    ∃ indices,
      range.colon_T_T_Real (int.lit .i64 1) p = .ok indices ∧
      (range.unitRangeList indices.start indices.stop).length = p.val.toNat := by
  have hle := le_eq (int.lit .i64 1) p
  have hone : (int.lit .i64 1).val = 1 := rfl
  rw [hone] at hle
  have hr : range.colon_T_T_Real (int.lit .i64 1) p =
      if 1 ≤ p.val then .ok ⟨int.lit .i64 1, p⟩
      else .ok ⟨int.lit .i64 1, int.lit .i64 0⟩ := by
    change (Except.bind
      (if int.le (int.lit .i64 1) p then Except.ok p else Except.ok (int.lit .i64 0))
      (fun last => Except.ok (⟨int.lit .i64 1, last⟩ : range.UnitRange (JInt .i64)))) = _
    rw [hle]
    by_cases positive : 1 ≤ p.val <;> simp [positive] <;> rfl
  by_cases hp : 1 ≤ p.val
  · refine ⟨⟨int.lit .i64 1, p⟩, ?_, ?_⟩
    · simpa only [hp, if_true] using hr
    · simp only [range.unitRangeList, hone, show ¬ p.val < 1 by omega, if_false,
        List.length_map, List.length_range, Int.sub_add_cancel]
  · refine ⟨⟨int.lit .i64 1, int.lit .i64 0⟩, ?_, ?_⟩
    · simpa only [hp, if_false] using hr
    · have hn : p.val.toNat = 0 := by omega
      rw [hn]
      rfl

private theorem batchSlugAlphabetLength :
    (strings.string.stringLength alphabet).val = 62 := by
  decide

private theorem batchSlugAlphabetConversion :
    int.convert .u32 (strings.string.stringLength alphabet) = .ok (int.lit .u32 62) := by
  have hf : IntTy.u32.min ≤ (strings.string.stringLength alphabet).val ∧
      (strings.string.stringLength alphabet).val ≤ IntTy.u32.max := by
    rw [batchSlugAlphabetLength]
    decide
  unfold int.convert JInt.convert
  rw [dite_eq_left hf]
  apply congrArg Except.ok
  apply Subtype.ext
  change (strings.string.stringLength alphabet).val = (int.lit .u32 62).val
  rw [batchSlugAlphabetLength]
  exact (wrapInt_of_inRange .u32 62 (by decide)).symm

private theorem batchSlugRun {V Ty : Type} (allocation : Allocation)
    (initial : Nat → UInt8) (contextValues : JuliaLean.base.show.AnyOps V Ty)
    (displaySize : JInt .i64 × JInt .i64) (n : Nat) (hn : n < 2 ^ 32)
    (p : JInt .i64) :
    (Allocated allocation p →
      slug allocation initial contextValues displaySize (batchSlugWord n) p =
        .ok ⟨batchSlugDigits p.val.toNat n⟩) ∧
    (¬ Allocated allocation p →
      slug allocation initial contextValues displaySize (batchSlugWord n) p =
        .error (.callback (.string .outOfMemory))) := by
  have hbuffer := batchSlugBufferNormal allocation initial p
  constructor
  · intro ha
    have hnew := hbuffer.1 ha
    obtain ⟨indices, hrange, hlength⟩ := batchSlugRange p
    have hp := p.property
    change -9223372036854775808 ≤ p.val ∧ p.val ≤ 9223372036854775807 at hp
    have hdata : ((List.range p.val.toNat).map initial).length = p.val.toNat := by
      rw [List.length_map, List.length_range]
    obtain ⟨finalWord, output, hloop, hprefix, houtput⟩ := batchSlugLoop (V := V) displaySize
      (range.unitRangeList indices.start indices.stop) n hn
      ((List.range p.val.toNat).map initial) 0
      (by rw [hlength, hdata]; omega) (by rw [hdata]; omega)
    simp only [Nat.zero_add, hlength, List.take_zero, List.nil_append] at hloop hprefix
    obtain ⟨finalState, htake⟩ := cbTakeString output p.val.toNat (by omega)
    rw [cbRunApply, hprefix] at htake
    unfold slug sprintExact
    simp only [hnew, Bind.bind, Except.bind, strings.io.sprintContext,
      batchSlugAlphabetConversion, hrange, liftArithmetic, liftRange,
      Pure.pure, EStateM.pure]
    change (match
      (do
        let _ ← (do
          let _ ← forIn (range.unitRangeList indices.start indices.stop)
            (batchSlugWord n) (batchSlugStep (V := V) displaySize)
          pure () : strings.io.BufferShowM OpError Unit)
        strings.io.liftBuffer iobuffer.takestring)
          (cbBuf ((List.range p.val.toNat).map initial) 0) with
      | .ok bytes _ => Except.ok (⟨bytes⟩ : strings.io.JuliaString)
      | .error error _ => Except.error error) = _
    simp only [Bind.bind, EStateM.bind, hloop, Pure.pure, EStateM.pure,
      strings.io.liftBuffer, htake]
  · intro ha
    have hnew := hbuffer.2 ha
    simp only [slug, sprintExact, hnew, Bind.bind, Except.bind]

private theorem batchSlugInvariant : OutputInvariant := by
  intro V Ty allocation initial contextValues displaySize x p
  have hx := x.property
  change 0 ≤ x.val ∧ x.val ≤ 4294967295 at hx
  have hn : x.val.toNat < 2 ^ 32 := by omega
  have hword : batchSlugWord x.val.toNat = x := by
    apply Subtype.ext
    rw [batchSlugWordVal _ hn]
    omega
  have hrun := batchSlugRun allocation initial contextValues displaySize x.val.toNat hn p
  rw [hword] at hrun
  constructor
  · intro ha
    refine ⟨⟨batchSlugDigits p.val.toNat x.val.toNat⟩, hrun.1 ha,
      batchSlugDigitsLength _ _, ?_⟩
    intro index hi
    apply batchSlugDigitsAt
    simpa only [batchSlugDigitsLength] using hi
  · exact hrun.2


end JuliaLean.Proofs.base.loading.Models1Group9.Slug

namespace JuliaLean.Proofs.base.loading.Models1Group9.Slug
open JuliaLean JuliaLean.Reasonable
open JuliaLean.base.loading.Models1Group9.Slug

private theorem digitCodeRanges (digit : Nat) (hdigit : digit < 62) :
    (65 ≤ digitCode digit ∧ digitCode digit ≤ 90) ∨
    (97 ≤ digitCode digit ∧ digitCode digit ≤ 122) ∨
    (48 ≤ digitCode digit ∧ digitCode digit ≤ 57) := by
  unfold digitCode
  split
  · left; omega
  · split
    · right; left; omega
    · right; right; omega


end JuliaLean.Proofs.base.loading.Models1Group9.Slug

namespace JuliaLean.Proofs.base.loading.Models1Group9.CRCSlugs
open JuliaLean JuliaLean.Reasonable
open JuliaLean.base.loading
open JuliaLean.base.loading.Models1Group9.CRCSlugs

private theorem byteIndexOfMembership (bytes : List UInt8) (byte : UInt8)
    (h : byte ∈ bytes) : ∃ index, index < bytes.length ∧ bytes[index]? = some byte := by
  induction bytes with
  | nil => cases h
  | cons first rest ih =>
      cases h with
      | head => exact ⟨0, by simp, rfl⟩
      | tail _ ht =>
          obtain ⟨index, hi, he⟩ := ih ht
          exact ⟨index + 1, by simpa using hi, he⟩

private theorem slugFormatOfInvariant (hslug : Slug.OutputInvariant)
    {V Ty : Type} (allocation : JuliaLean.base.loading.Models1Group9.Slug.Allocation)
    (initial : Nat → UInt8) (contextValues : JuliaLean.base.show.AnyOps V Ty)
    (displaySize : JInt64 × JInt64) (crc : JInt .u32) (p : JInt64) :
    Format (Slug.Allocated allocation p) p
      (JuliaLean.base.loading.Models1Group9.Slug.slug
        allocation initial contextValues displaySize crc p) := by
  have h := hslug V Ty allocation initial contextValues displaySize crc p
  constructor
  · intro allocated
    obtain ⟨output, run, length, digits⟩ := h.1 allocated
    refine ⟨output, run, length, ?_⟩
    intro byte hbyte
    obtain ⟨index, hindex, lookup⟩ := byteIndexOfMembership output.bytes byte hbyte
    obtain ⟨observed, hobserved, value⟩ := digits index hindex
    have he : observed = byte := Option.some.inj (hobserved.symm.trans lookup)
    subst observed
    unfold IsDigit
    rw [value]
    exact Slug.digitCodeRanges _ (Nat.mod_lt _ (by decide))
  · exact h.2

private theorem formattingOfInvariant (hslug : Slug.OutputInvariant) : Formatting := by
  intro V Ty runtime references allocation initial contextValues displaySize uuid sha1 p hwidth
  have package := slugFormatOfInvariant hslug allocation initial contextValues displaySize
    (runtime.jlCrc32c (JInt.wrap .u32 0) (.uint128Ref uuid.value) (JInt.wrap .u64 16)) p
  cases huint : references.uint128 with
  | outOfMemory =>
      simp [packageSlug, versionSlug, crcUUID, crcUInt128, liftReference,
        Format, PackageAllocated, VersionAllocated, huint,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
  | allocated =>
      constructor
      · simpa [packageSlug, crcUUID, crcUInt128, liftReference,
          PackageAllocated, huint, Bind.bind, Except.bind, Pure.pure, Except.pure] using package
      · cases htuple : references.tuple with
        | outOfMemory =>
            simp [versionSlug, crcUUID, crcUInt128, crcTuple, refTuple, liftReference,
              Format, VersionAllocated, PackageAllocated, huint, htuple,
              Bind.bind, Except.bind, Pure.pure, Except.pure]
        | allocated =>
            have version := slugFormatOfInvariant hslug allocation initial contextValues
              displaySize
              (unsafeCrc32c runtime (.tupleRef ⟨sha1.bytes⟩)
                (JuliaLean.base.int.rem_BitInteger_Type .u64
                  (JInt.wrap .i64 (Int.ofNat (JuliaLean.base.tuple.lengthTuple sha1.bytes))))
                (runtime.jlCrc32c (JInt.wrap .u32 0) (.uint128Ref uuid.value)
                  (JInt.wrap .u64 16))) p
            simpa [versionSlug, crcUUID, crcUInt128, crcTuple, refTuple, liftReference,
              VersionAllocated, PackageAllocated, huint, htuple,
              Bind.bind, Except.bind, Pure.pure, Except.pure] using version


end JuliaLean.Proofs.base.loading.Models1Group9.CRCSlugs

namespace JuliaLean.Proofs.base.loading.Models1Group9.Slug

theorem OutputInvariantReasonable_proven : OutputInvariantReasonable := by
  intro V Ty allocation initial contextValues displaySize x p _ _ _ _
  exact batchSlugInvariant V Ty allocation initial contextValues displaySize x p

theorem OutputInvariant_proven : OutputInvariant := batchSlugInvariant


end JuliaLean.Proofs.base.loading.Models1Group9.Slug

namespace JuliaLean.Proofs.base.loading.Models1Group9.CRCSlugs

theorem FormattingReasonable_proven : FormattingReasonable := by
  intro V Ty runtime references allocation initial contextValues displaySize uuid sha1 p
    _ _ _ _ _ hwidth
  exact formattingOfInvariant Slug.batchSlugInvariant runtime references allocation initial
    contextValues displaySize uuid sha1 p hwidth

theorem Formatting_proven : Formatting := formattingOfInvariant Slug.batchSlugInvariant


end JuliaLean.Proofs.base.loading.Models1Group9.CRCSlugs
