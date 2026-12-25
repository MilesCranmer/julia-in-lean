import JuliaLean.base.intfuncs
import JuliaLean.Proofs.Search.roundints.Grid

/-!
New cross-call consequences of the digit documentation. The supplied
`Proofs/base/intfuncs.lean` already registers mathematical digit counts,
reconstruction, digit ranges, allocation shape, and error cases. This file
adds relationships between calls with different padding or destination data.
No implementation is replaced here; every call uses the supplied model.
-/

namespace JuliaLean.Proofs.Search.roundints.Digits

open JuliaLean JuliaLean.Registry JuliaLean.base.intfuncs

/-- Increasing the requested minimum length cannot decrease the digit count.
The quantifiers include all machine integer types and all supplied callees.
Source: base/intfuncs.jl:845-849, the documented padding contract. -/
def PaddingMonotone : Prop :=
  ∀ (c : DigitCallees) (t b p q : IntTy) (n : JInt t) (base : JInt b)
    (lo : JInt p) (hi : JInt q) (small large : Int),
  lo.val ≤ hi.val →
  ndigitsBits c n base lo = .ok small →
  ndigitsBits c n base hi = .ok large → small ≤ large

/-- Replacing a smaller minimum length by a larger one only adds padding.
This specifies the relationship between two independent successful calls,
not the implementation's internal digit-count helper. -/
def PaddingAbsorption : Prop :=
  ∀ (c : DigitCallees) (t b p q : IntTy) (n : JInt t) (base : JInt b)
    (lo : JInt p) (hi : JInt q) (small large : Int),
  lo.val ≤ hi.val →
  ndigitsBits c n base lo = .ok small →
  ndigitsBits c n base hi = .ok large → large = max hi.val small

/-- `digits` preserves all existing low-order digits when padding increases.
Source: base/intfuncs.jl:1170-1174; higher indices are more significant. -/
def PaddingPrefix : Prop :=
  ∀ (c : DigitCallees) (t b p q e : IntTy) (n : JInt t) (base : JInt b)
    (lo : JInt p) (hi : JInt q) (small large : Vector (JInt e)),
  lo.val ≤ hi.val →
  digitsBits c e n base lo = .ok small →
  digitsBits c e n base hi = .ok large →
  large.values.take small.values.length = small.values

/-- `digits!` overwrites its destination, so equal-sized vectors have the
same resulting digit values regardless of their previous contents.
Source: base/intfuncs.jl:1224-1228, "Fills an array" and excess-zero promise. -/
def InitialContentsIndependent : Prop :=
  ∀ (t b e : IntTy) (n : JInt t) (base : JInt b)
    (left right outLeft outRight : Vector (JInt e)),
  left.first = right.first → left.values.length = right.values.length →
  digitsBangBits left n base = .ok outLeft →
  digitsBangBits right n base = .ok outRight →
  outLeft.values = outRight.values

/-- The low-order digits of a longer `digits!` call agree with a shorter
call, even when either destination is too short to represent the input.
Source: base/intfuncs.jl:1224-1228, insufficient length keeps low digits. -/
def FillPrefix : Prop :=
  ∀ (t b e : IntTy) (n : JInt t) (base : JInt b)
    (small large outSmall outLarge : Vector (JInt e)),
  small.first = large.first → small.values.length ≤ large.values.length →
  digitsBangBits small n base = .ok outSmall →
  digitsBangBits large n base = .ok outLarge →
  outLarge.values.take small.values.length = outSmall.values

theorem padding_absorption : PaddingAbsorption := by
  intro c t b p q n base lo hi small large hpad hs hl
  unfold ndigitsBits ndigits at hs hl
  cases hcount : ndigitsZeroBits c n base with
  | error err =>
    rw [hcount] at hs
    change (Except.error err : Jl Int) = .ok small at hs
    cases hs
  | ok count =>
    rw [hcount] at hs hl
    change (Except.ok (max lo.val count.val) : Jl Int) = .ok small at hs
    change (Except.ok (max hi.val count.val) : Jl Int) = .ok large at hl
    have hs' := Except.ok.inj hs
    have hl' := Except.ok.inj hl
    omega

theorem padding_monotone : PaddingMonotone := by
  intro c t b p q n base lo hi small large hpad hs hl
  have h := padding_absorption c t b p q n base lo hi small large hpad hs hl
  omega

/-- Furthest common base case for the pending overwrite/prefix proofs:
every successful fill of an empty destination preserves that destination. -/
theorem fill_empty {t b e : IntTy} (n : JInt t) (base : JInt b)
    (before after : Vector (JInt e)) (empty : before.values = [])
    (returned : digitsBangBits before n base = .ok after) : after = before := by
  unfold digitsBangBits digitsBang at returned
  split at returned
  · cases returned
  · split at returned
    · cases returned
    · have he : before = after := by
        simpa [empty, Pure.pure, Except.pure] using returned
      exact he.symm

theorem fill_prefix_empty {t b e : IntTy} (n : JInt t) (base : JInt b)
    (small outSmall outLarge : Vector (JInt e)) (empty : small.values = [])
    (returned : digitsBangBits small n base = .ok outSmall) :
    outLarge.values.take small.values.length = outSmall.values := by
  rw [fill_empty n base small outSmall empty returned, empty]
  rfl

theorem initial_contents_empty {t b e : IntTy} (n : JInt t) (base : JInt b)
    (left right outLeft outRight : Vector (JInt e))
    (hl : left.values = []) (hr : right.values = [])
    (retLeft : digitsBangBits left n base = .ok outLeft)
    (retRight : digitsBangBits right n base = .ok outRight) :
    outLeft.values = outRight.values := by
  rw [fill_empty n base left outLeft hl retLeft,
    fill_empty n base right outRight hr retRight, hl, hr]

theorem padding_prefix_empty {e : IntTy} (small large : Vector (JInt e))
    (empty : small.values = []) :
    large.values.take small.values.length = small.values := by
  rw [empty]
  rfl

def entries : List Entry := [
  { id := "roundints-digits-padding-monotone", juliaFile := "base/intfuncs.jl",
    juliaFns := ["ndigits"], statement := "Increasing padding never decreases a successful digit count.",
    source := "docstring base/intfuncs.jl:845-849", status := .proven,
    prop := ``PaddingMonotone, thm := some ``padding_monotone },
  { id := "roundints-digits-padding-absorption", juliaFile := "base/intfuncs.jl",
    juliaFns := ["ndigits"], statement := "Larger padding changes an earlier count only by its new minimum length.",
    source := "docstring base/intfuncs.jl:845-849", status := .proven,
    prop := ``PaddingAbsorption, thm := some ``padding_absorption },
]

end JuliaLean.Proofs.Search.roundints.Digits
