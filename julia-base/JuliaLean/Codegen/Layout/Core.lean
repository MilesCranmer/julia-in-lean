import Lean

/-!
C integer arithmetic helpers and the layout record shared by the codegen layout models.
Mirrors pieces of src/support/dtypes.h, src/julia_internal.h and src/julia.h at master
f755f49a9e41380d7da126b3c1db9fe7f83dd027 for the x86_64 Linux target.

The records expose decoded natural-number views of the packed C descriptors.
`Datatype.lean` performs the source arithmetic at its C widths before decoding.
The arithmetic lemmas below concern mathematical round-up and powers of two.
-/

namespace JuliaLean.Codegen.Layout

/-- Mathematical round-up used in layout specifications. It agrees with the C
`LLT_ALIGN` bit expression for power-of-two alignments when the addition does not
overflow; `Datatype.align64` retains C wrapping even outside that domain. -/
def lltAlign (x al : Nat) : Nat := if al = 0 then 0 else (x + al - 1) / al * al

/-- Mathematical next power of two. `Datatype.nextPower32` separately mirrors the
32-bit C implementation, including its overflow-to-zero behavior. -/
def nextPowerOfTwo (x : Nat) : Nat := if x = 0 then 0 else go x 1
where
  /-- Double `acc` (a power of two) until it reaches `x`; fuel `x` suffices because
  `x ≤ 2^x` for every `x`. Structural so the kernel can evaluate it under `decide`. -/
  go : Nat → Nat → Nat
    | 0, acc => acc
    | fuel + 1, acc => if x ≤ acc then acc else go fuel (2 * acc)

/-- `MAX_ALIGN` on x86_64 (src/julia_internal.h:117-119): "int128 is 16 bytes aligned on
aarch64, riscv, x86 and ppc64". -/
def maxAlign : Nat := 16

/-- `JL_SMALL_BYTE_ALIGNMENT` (src/julia_internal.h:672). -/
def jlSmallByteAlignment : Nat := 16

/-- `JL_HEAP_ALIGNMENT` (src/julia_internal.h:674): every GC-heap-allocated object address
is a multiple of this. Pool pages are `GC_PAGE_SZ`-aligned and carved into slots whose
size is a multiple of `JL_SMALL_BYTE_ALIGNMENT` (src/gc-stock.c:792-797); perm objects go
through `jl_gc_permobj`, which aligns to 16 whenever the allocation exceeds 16 bytes
(src/gc-stock.c:4402-4413). -/
def jlHeapAlignment : Nat := jlSmallByteAlignment

/-- `MAX_ATOMIC_SIZE` on x86_64 (src/julia.h:57-61). -/
def maxAtomicSize : Nat := 16

/-- `sizeof(void*)` on the 64-bit target. -/
def ptrSize : Nat := 8

/-- `sizeof(jl_mutex_t)` on the 64-bit target: `_Atomic(jl_task_t*) owner;
uint32_t count` (src/julia_threads.h:167-171), 16 bytes with 8-byte alignment. -/
def mutexSize : Nat := 16

/-- `jl_fielddesc_type_t` (src/julia.h:715-720): the packing width of the field
descriptor and pointer-offset tables inside a `jl_datatype_layout_t`. -/
inductive FDKind where
  | fd8 | fd16 | fd32
  deriving Repr, DecidableEq, Inhabited

/-- One `jl_fielddesc32_t` (src/julia.h:709-713): byte offset and size of one field,
and whether the field is a boxed `jl_value_t*`. -/
structure FieldDesc where
  offset : Nat
  size : Nat
  isptr : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The parts of `jl_datatype_layout_t` (src/julia.h:723-755) the models compute, with
the trailing field descriptor table (`fields`) and pointer word-offset table
(`pointers`, `jl_dt_layout_ptrs`, src/julia.h:1745-1751) kept as lists.

`pointers` holds word offsets relative to the data start, exactly as stored in the
packed `ptr8/ptr16/ptr32` table; `firstPtr` is `first_ptr` (index of the first pointer
word, -1 when there is no table). -/
structure LayoutRec where
  size : Nat
  nfields : Nat
  alignment : Nat
  haspadding : Bool
  isbitsegal : Bool
  fielddesc : FDKind
  npointers : Nat
  firstPtr : Int
  unusedBits : Nat := 0
  arrayelemIsboxed : Bool := false
  arrayelemIsunion : Bool := false
  arrayelemIsatomic : Bool := false
  arrayelemIslocked : Bool := false
  fields : List FieldDesc := []
  pointers : List Nat := []
  deriving Repr, Inhabited

/-- The result of `jl_compute_field_offsets`: the layout plus `st->zeroinit`
(src/datatype.c:879). -/
structure ComputedLayout where
  layout : LayoutRec
  zeroinit : Bool
  deriving Repr, Inhabited

/-- `lltAlign` is a multiple of the alignment (src/support/dtypes.h:265). -/
theorem dvd_lltAlign {x al : Nat} (h : al ≠ 0) : al ∣ lltAlign x al := by
  exact ⟨(x + al - 1) / al, by simp [lltAlign, h, Nat.mul_comm]⟩

/-- Rounding up never shrinks the value. -/
theorem le_lltAlign {x al : Nat} (h : al ≠ 0) : x ≤ lltAlign x al := by
  simp only [lltAlign, h, ↓reduceIte]
  have hd : (x + al - 1) / al * al + (x + al - 1) % al = x + al - 1 := by
    simpa [Nat.mul_comm] using Nat.div_add_mod (x + al - 1) al
  have hm : (x + al - 1) % al < al := Nat.mod_lt _ (Nat.pos_of_ne_zero (by omega))
  omega

/-- Rounding up an already-aligned value does nothing. -/
theorem lltAlign_self {x al : Nat} (h : al ≠ 0) (hd : al ∣ x) : lltAlign x al = x := by
  obtain ⟨k, rfl⟩ := hd
  simp only [lltAlign, h, ↓reduceIte]
  have hal : 1 ≤ al := Nat.pos_of_ne_zero h
  have : (al * k + al - 1) / al = k := by
    rw [show al * k + al - 1 = al - 1 + al * k by omega]
    rw [Nat.add_mul_div_left _ _ hal, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  rw [this, Nat.mul_comm]

/-- If rounding up does nothing, the value was already aligned. -/
theorem dvd_of_lltAlign_eq {x al : Nat} (h : al ≠ 0) (he : lltAlign x al = x) : al ∣ x :=
  he ▸ dvd_lltAlign h

/-- `nextPowerOfTwo` is positive on positive inputs. -/
theorem nextPowerOfTwo_pos {x : Nat} (h : 1 ≤ x) : 1 ≤ nextPowerOfTwo x := by
  unfold nextPowerOfTwo
  simp [Nat.ne_of_gt h]
  suffices ∀ fuel acc, 1 ≤ acc → 1 ≤ nextPowerOfTwo.go x fuel acc from this x 1 (by decide)
  intro fuel acc hacc
  induction fuel generalizing acc with
  | zero => simp [nextPowerOfTwo.go, hacc]
  | succ fuel ih =>
    simp only [nextPowerOfTwo.go]
    split
    · exact hacc
    · exact ih (2 * acc) (by omega)

/-- `nextPowerOfTwo` never undershoots. -/
theorem le_nextPowerOfTwo (x : Nat) : x ≤ nextPowerOfTwo x := by
  unfold nextPowerOfTwo
  split
  · simp [*]
  · rename_i hx
    have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx
    suffices ∀ fuel acc, 1 ≤ acc → x ≤ fuel + acc → x ≤ nextPowerOfTwo.go x fuel acc from
      this x 1 (by decide) (by omega)
    intro fuel acc hacc hle
    induction fuel generalizing acc with
    | zero => simp [nextPowerOfTwo.go]; omega
    | succ fuel ih =>
      simp only [nextPowerOfTwo.go]
      split
      · assumption
      · next hgt =>
        apply ih (2 * acc) (by omega)
        omega

/-- `nextPowerOfTwo` returns a power of two on positive inputs. -/
theorem nextPowerOfTwo_isPow2 {x : Nat} (h : 1 ≤ x) : ∃ k, nextPowerOfTwo x = 2 ^ k := by
  unfold nextPowerOfTwo
  simp [Nat.ne_of_gt h]
  suffices ∀ fuel acc, (∃ k, acc = 2 ^ k) → ∃ k, nextPowerOfTwo.go x fuel acc = 2 ^ k from
    this x 1 ⟨0, rfl⟩
  intro fuel acc hp
  induction fuel generalizing acc with
  | zero => simp [nextPowerOfTwo.go, hp]
  | succ fuel ih =>
    simp only [nextPowerOfTwo.go]
    split
    · exact hp
    · exact ih (2 * acc) (by obtain ⟨k, rfl⟩ := hp; exact ⟨k + 1, by rw [Nat.pow_succ]; omega⟩)

/-- A power of two divides the result of `nextPowerOfTwo` whenever it is at most the
input: the result is a power of two at least as large. -/
theorem dvd_nextPowerOfTwo {x e : Nat} (he : ∃ j, e = 2 ^ j) (h1 : 1 ≤ x) (he2 : e ≤ x) :
    e ∣ nextPowerOfTwo x := by
  obtain ⟨k, hk⟩ := nextPowerOfTwo_isPow2 h1
  obtain ⟨j, rfl⟩ := he
  rw [hk]
  have : 2 ^ j ≤ 2 ^ k := Nat.le_trans he2 (hk ▸ le_nextPowerOfTwo x)
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp this
  exact Nat.pow_dvd_pow 2 this

end JuliaLean.Codegen.Layout
