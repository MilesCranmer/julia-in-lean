import JuliaLean.Proofs.base.intfuncs

namespace JuliaLean.Proofs.base.intfuncs.holdRestated

open JuliaLean JuliaLean.base.intfuncs

private theorem store_safe (buf : Buffer) (i : Int) (byte : Nat)
    (h : BufferSafe buf) (hi : 1 ≤ i ∧ i ≤ buf.bytes.length) :
    BufferSafe (store buf i byte) := by
  refine ⟨?_, h.2⟩
  intro j hj
  simp only [store, List.mem_append, List.mem_singleton] at hj
  simpa only [store, List.length_set] using hj.elim (h.1 _) (fun he => he ▸ hi)

private theorem readTable_safe (buf : Buffer) (i : Int) (size : Nat)
    (h : BufferSafe buf) (hi : 1 ≤ i ∧ i ≤ size) :
    BufferSafe (readTable buf i size) := by
  refine ⟨h.1, ?_⟩
  intro access found
  simp only [readTable, List.mem_append, List.mem_singleton] at found
  rcases found with found | rfl
  · exact h.2 _ found
  · exact hi

private theorem loop_store_safe (buf : Buffer) (neg : Bool) (i : Int) (byte : Nat)
    (h : BufferSafe buf) (hi : i ≤ buf.bytes.length) (live : boolInt neg < i) :
    BufferSafe (store buf i byte) :=
  store_safe buf i byte h ⟨by cases neg <;> simp [boolInt] at live <;> omega, hi⟩

private theorem octLoop_safe {U : Type} (lowByte : U → Nat) (shr : U → Nat → U)
    (neg : Bool) (fuel : Nat) (buf : Buffer) (x : U) (i : Int)
    (h : BufferSafe buf) (hi : i ≤ buf.bytes.length) :
    BufferSafe (octLoop lowByte shr neg fuel buf x i) ∧
      (octLoop lowByte shr neg fuel buf x i).bytes.length = buf.bytes.length := by
  induction fuel generalizing buf x i with
  | zero => exact ⟨h, rfl⟩
  | succ fuel ih =>
    rw [octLoop]
    by_cases stop : i ≤ boolInt neg
    · rw [if_pos stop]
      exact ⟨h, rfl⟩
    · rw [if_neg stop]
      let next := store buf i (48 + lowByte x % 8)
      have hn : next.bytes.length = buf.bytes.length := List.length_set
      obtain ⟨hs, hl⟩ := ih next (shr x 3) (i - 1)
        (loop_store_safe buf neg i _ h hi (by omega)) (by rw [hn]; omega)
      exact ⟨hs, hl.trans hn⟩

private theorem baseLoop_safe {I : Type} (o : IntegerOps I)
    (rem : I → Int → Jl Int) (div : I → Int → Jl I)
    (mod : I → Int → Jl Int) (cld : I → Int → Jl I)
    (base : Int) (large neg : Bool) (good : I → Prop)
    (remInRange : ∀ x r, 0 < base → good x → rem x base = .ok r →
      0 ≤ r ∧ r < (if large then 62 else 36 : Int))
    (modInRange : ∀ x r, ¬ 0 < base → good x → mod x (-base) = .ok r →
      0 ≤ r ∧ r < (if large then 62 else 36 : Int))
    (divGood : ∀ x q, 0 < base → good x → div x base = .ok q → good q)
    (cldGood : ∀ x q, ¬ 0 < base → good x → cld x base = .ok q → good q)
    (fuel : Nat) (x : I) (i : Int) (buf out : Buffer)
    (hgood : good x) (hbuf : BufferSafe buf) (hi : i ≤ buf.bytes.length)
    (hrun : baseLoop o rem div mod cld base large neg fuel x i buf = .ok out) :
    BufferSafe out ∧ out.bytes.length = buf.bytes.length := by
  induction fuel generalizing x i buf out with
  | zero => cases hrun; exact ⟨hbuf, rfl⟩
  | succ fuel ih =>
    rw [baseLoop] at hrun
    by_cases stop : i ≤ boolInt neg
    · rw [if_pos stop] at hrun
      cases hrun
      exact ⟨hbuf, rfl⟩
    · rw [if_neg stop] at hrun
      have live : boolInt neg < i := by omega
      have write (f : I → Int → Jl I) (rhs r : Int)
          (hpair : 0 ≤ r ∧ r < (if large then 62 else 36 : Int))
          (hnext : ∀ q, f x rhs = .ok q → good q)
          (hcall : (do
            let ch ← digitChar large r.toNat
            let q ← f x rhs
            baseLoop o rem div mod cld base large neg fuel q (i - 1)
              (store (readTable buf (r + 1) (if large then 62 else 36)) i ch)) = .ok out) :
          BufferSafe out ∧ out.bytes.length = buf.bytes.length := by
        cases hch : digitChar large r.toNat with
        | error e => simp [hch, Bind.bind, Except.bind] at hcall
        | ok ch =>
          cases hq : f x rhs with
          | error e => simp [hch, hq, Bind.bind, Except.bind] at hcall
          | ok q =>
            let read := readTable buf (r + 1) (if large then 62 else 36)
            let next := store read i ch
            have hread : BufferSafe read :=
              readTable_safe _ _ _ hbuf (by cases large <;> simp_all <;> omega)
            have hn : next.bytes.length = buf.bytes.length := List.length_set
            have hs : BufferSafe next := loop_store_safe read neg i ch hread hi live
            obtain ⟨hout, hl⟩ := ih q (i - 1) next out (hnext q hq) hs
              (by rw [hn]; omega) (by simpa only [hch, hq, Bind.bind, Except.bind] using hcall)
            exact ⟨hout, hl.trans hn⟩
      by_cases positive : 0 < base
      · rw [if_pos positive] at hrun
        cases hrem : rem x base with
        | error e => simp [hrem, Bind.bind, Except.bind] at hrun
        | ok r =>
          exact write div base r (remInRange x r positive hgood hrem)
            (fun q => divGood x q positive hgood)
            (by simpa only [hrem, Bind.bind, Except.bind] using hrun)
      · rw [if_neg positive] at hrun
        cases hmod : mod x (-base) with
        | error e => simp [hmod, Bind.bind, Except.bind] at hrun
        | ok r =>
          exact write cld base r (modInRange x r positive hgood hmod)
            (fun q => cldGood x q positive hgood)
            (by simpa only [hmod, Bind.bind, Except.bind] using hrun)

open JuliaLean.Derived.Topic4.Group12.FormatWork in
private theorem signedCountBuffer_safe (count : Int) (neg : Bool) (buf : Buffer)
    (hc : 0 ≤ count ∧ count ≤ 9223372036854775807)
    (hr : newBuffer (wrapInt .i64 (boolInt neg + count)) = .ok buf) :
    BufferSafe buf ∧ (buf.bytes.length : Int) = boolInt neg + count ∧
      wrapInt .i64 (boolInt neg + count) = boolInt neg + count := by
  let length := boolInt neg + count
  have hsign : 0 ≤ boolInt neg ∧ boolInt neg ≤ 1 := by cases neg <;> decide
  have hn : 0 ≤ length := by dsimp [length]; omega
  have hf : length ≤ 9223372036854775807 := by
    by_cases hfit : length ≤ 9223372036854775807
    · exact hfit
    · have hlen : length = 9223372036854775808 := by dsimp [length] at hfit ⊢; omega
      have he : wrapInt .i64 length = -9223372036854775808 := by rw [hlen]; decide
      change newBuffer (wrapInt .i64 length) = .ok buf at hr
      rw [he, newBuffer_negative _ (by decide)] at hr
      cases hr
  have hw : wrapInt .i64 length = length :=
    wrapInt_of_inRange .i64 length ⟨by change -9223372036854775808 ≤ length; omega, hf⟩
  have hu : length ≤ IntTy.max .u64 := by change length ≤ 18446744073709551615; omega
  change newBuffer (wrapInt .i64 length) = .ok buf at hr
  rw [hw, newBuffer_nonnegative length hn hu] at hr
  cases hr
  exact ⟨by simp [BufferSafe], by simpa only [List.length_replicate] using Int.toNat_of_nonneg hn, hw⟩

theorem baseString_storeBounds {I B : Type} (ops : IntegerOps I) (bases : IntegerOps B)
    (remInt : B → JInt64) (rem : I → Int → Jl Int) (div : I → Int → Jl I)
    (mod : I → Int → Jl Int) (cld : I → Int → Jl I)
    (ndigits : I → JInt64 → JInt64 → Jl JInt64)
    (base : B) (x : I) (pad : JInt64) (neg : Bool) (out : Buffer)
    (good : I → Prop) (hg : good x)
    (hrem : ∀ y r, 0 < (remInt base).val → good y → rem y (remInt base).val = .ok r →
      0 ≤ r ∧ r < (if (remInt base).val.natAbs > 36 then 62 else 36 : Int))
    (hmod : ∀ y r, ¬ 0 < (remInt base).val → good y → mod y (-(remInt base).val) = .ok r →
      0 ≤ r ∧ r < (if (remInt base).val.natAbs > 36 then 62 else 36 : Int))
    (hdiv : ∀ y q, 0 < (remInt base).val → good y → div y (remInt base).val = .ok q → good q)
    (hcld : ∀ y q, ¬ 0 < (remInt base).val → good y → cld y (remInt base).val = .ok q → good q)
    (hcount : ∀ count, ndigits x (remInt base) pad = .ok count → 0 ≤ count.val)
    (hrun : baseString ops bases remInt rem div mod cld ndigits base x pad neg = .ok out) :
    BufferSafe out := by
  unfold baseString at hrun
  split at hrun
  · cases hrun
  · split at hrun
    · cases hrun
    · cases hd : ndigits x (remInt base) pad with
      | error e => simp [hd, Bind.bind, Except.bind] at hrun
      | ok count =>
        let n := wrapInt .i64 (boolInt neg + count.val)
        simp only [hd, Bind.bind, Except.bind] at hrun
        change (newBuffer n).bind _ = .ok out at hrun
        cases hbuf : newBuffer n with
        | error e => simp [hbuf, Except.bind] at hrun
        | ok buf =>
          have hmax : count.val ≤ 9223372036854775807 := count.property.2
          obtain ⟨hsafe, hlen, hnowrap⟩ := signedCountBuffer_safe count.val neg buf
            ⟨hcount count hd, hmax⟩ hbuf
          let large := decide ((remInt base).val.natAbs > 36)
          let action := baseLoop ops rem div mod cld (remInt base).val large neg
            (n.toNat + 1) x n buf
          have hind : n ≤ buf.bytes.length := Int.le_of_eq (hnowrap.trans hlen.symm)
          simp only [hbuf, Except.bind] at hrun
          change (do let b ← action; pure (minusSign neg b)) = .ok out at hrun
          cases hbase : action with
          | error e => simp [hbase, Bind.bind, Except.bind] at hrun
          | ok final =>
            have he : minusSign neg final = out := by
              simpa only [hbase, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] using hrun
            have hrem' : ∀ y r, 0 < (remInt base).val → good y → rem y (remInt base).val = .ok r →
                0 ≤ r ∧ r < (if large then 62 else 36 : Int) := by
              simpa only [large, decide_eq_true_eq] using hrem
            have hmod' : ∀ y r, ¬ 0 < (remInt base).val → good y → mod y (-(remInt base).val) = .ok r →
                0 ≤ r ∧ r < (if large then 62 else 36 : Int) := by
              simpa only [large, decide_eq_true_eq] using hmod
            obtain ⟨hs, hl⟩ := baseLoop_safe ops rem div mod cld (remInt base).val large neg good
              hrem' hmod' hdiv hcld (n.toNat + 1) x n buf final hg hsafe hind hbase
            rw [← he]
            cases neg with
            | false => exact hs
            | true =>
              change BufferSafe (store final 1 45)
              apply store_safe _ _ _ hs
              rw [hl, hlen]
              change 1 ≤ (1 : Int) ∧ 1 ≤ 1 + count.val
              have hp := hcount count hd
              omega

theorem oct_storeBounds {U : Type} (top : U → Nat) (lowByte : U → Nat)
    (shr : U → Nat → U) (x : U) (pad : JInt64) (neg : Bool) (out : Buffer)
    (hwidth : top x ≤ 137438953408)
    (hrun : oct top lowByte shr x pad neg = .ok out) : BufferSafe out := by
  let m : Int := ((top x : Int) + 2) / 3
  let count := max pad.val m
  let length := wrapInt .i64 (boolInt neg + count)
  have hmax := pad.property.2
  change pad.val ≤ 9223372036854775807 at hmax
  have hm : 0 ≤ m ∧ m ≤ 9223372036854775807 := by dsimp [m]; omega
  have hc : 0 ≤ count ∧ count ≤ 9223372036854775807 := by dsimp [count]; omega
  unfold oct at hrun
  change (newBuffer length >>= _) = .ok out at hrun
  cases hcall : newBuffer length with
  | error e => simp [hcall, Bind.bind, Except.bind] at hrun
  | ok initial =>
    obtain ⟨hsafe, hinitial, hw⟩ := signedCountBuffer_safe count neg initial hc hcall
    rw [hcall] at hrun
    let final := octLoop lowByte shr neg (length.toNat + 1) initial x length
    obtain ⟨hs, hfinal⟩ := octLoop_safe lowByte shr neg (length.toNat + 1) initial x length
      hsafe (Int.le_of_eq (hw.trans hinitial.symm))
    have he : minusSign neg final = out := Except.ok.inj hrun
    rw [← he]
    cases neg with
    | false => exact hs
    | true =>
      change BufferSafe (store final 1 45)
      apply store_safe _ _ _ hs
      rw [hfinal, hinitial]
      change 1 ≤ (1 : Int) ∧ 1 ≤ 1 + count
      omega

private theorem binLoop1_safe {U : Type} (lowByte : U → Nat) (shr : U → Nat → U)
    (neg : Bool) (fuel : Nat) (buf : Buffer) (x : U) (i : Int)
    (h : BufferSafe buf) (hi : i ≤ buf.bytes.length) :
    let out := binLoop1 lowByte shr neg fuel buf x i
    BufferSafe out ∧ out.bytes.length = buf.bytes.length := by
  induction fuel generalizing buf x i with
  | zero => exact ⟨h, rfl⟩
  | succ fuel ih =>
    rw [binLoop1]
    by_cases stop : i ≤ boolInt neg
    · rw [if_pos stop]
      exact ⟨h, rfl⟩
    · rw [if_neg stop]
      let next := store buf i (48 + lowByte x % 2)
      have hn : next.bytes.length = buf.bytes.length := List.length_set
      obtain ⟨hs, hl⟩ := ih next (shr x 1) (i - 1)
        (loop_store_safe buf neg i _ h hi (by omega)) (by rw [hn]; omega)
      exact ⟨hs, hl.trans hn⟩

private theorem binLoop4_safe {U : Type} (lowByte : U → Nat) (shr : U → Nat → U)
    (fuel : Nat) (buf : Buffer) (x : U) (i : Int)
    (h : BufferSafe buf) (hi : i ≤ buf.bytes.length) :
    let (out, _, next) := binLoop4 lowByte shr fuel buf x i
    BufferSafe out ∧ out.bytes.length = buf.bytes.length ∧ next ≤ i := by
  induction fuel generalizing buf x i with
  | zero => exact ⟨h, rfl, Int.le_refl _⟩
  | succ fuel ih =>
    rw [binLoop4]
    by_cases stop : i < 4
    · rw [if_pos stop]
      exact ⟨h, rfl, Int.le_refl _⟩
    · rw [if_neg stop]
      dsimp only
      let packed := JuliaLean.base.int.mulWrap (JuliaLean.base.int.lit .u32 (lowByte x % 256))
        (JuliaLean.base.int.lit .u32 0x08040201)
      let shifted := JuliaLean.base.int.lshr_int packed (JuliaLean.base.int.lit .u8 3)
      let d := (JuliaLean.base.int.addWrap (JuliaLean.base.int.lit .u32 0x30303030)
        (JuliaLean.base.int.band shifted (JuliaLean.base.int.lit .u32 0x01010101))).val.toNat
      let b₁ := store buf (i - 3) (d % 256)
      let b₂ := store b₁ (i - 2) (d / 2^8 % 256)
      let b₃ := store b₂ (i - 1) (d / 2^16 % 256)
      let b₄ := store b₃ i (d / 2^24 % 256)
      have hl₁ : b₁.bytes.length = buf.bytes.length := List.length_set
      have hl₂ : b₂.bytes.length = buf.bytes.length := (List.length_set).trans hl₁
      have hl₃ : b₃.bytes.length = buf.bytes.length := (List.length_set).trans hl₂
      have hl₄ : b₄.bytes.length = buf.bytes.length := (List.length_set).trans hl₃
      have hs₁ : BufferSafe b₁ := store_safe _ _ _ h ⟨by omega, by omega⟩
      have hs₂ : BufferSafe b₂ := store_safe _ _ _ hs₁ ⟨by omega, by rw [hl₁]; omega⟩
      have hs₃ : BufferSafe b₃ := store_safe _ _ _ hs₂ ⟨by omega, by rw [hl₂]; omega⟩
      have hs₄ : BufferSafe b₄ := store_safe _ _ _ hs₃ ⟨by omega, by rw [hl₃]; omega⟩
      obtain ⟨hs, hl, hn⟩ := ih b₄ (shr x 4) (i - 4) hs₄ (by rw [hl₄]; omega)
      exact ⟨hs, hl.trans hl₄, Int.le_trans hn (by omega)⟩

theorem bin_storeBounds {U : Type} (top : U → Nat) (lowByte : U → Nat)
    (shr : U → Nat → U) (x : U) (pad : JInt64) (neg : Bool) (out : Buffer)
    (hwidth : top x ≤ 137438953408)
    (hrun : bin top lowByte shr x pad neg = .ok out) : BufferSafe out := by
  let count := max pad.val (top x : Int)
  let length := wrapInt .i64 (boolInt neg + count)
  have hmax : pad.val ≤ 9223372036854775807 := pad.property.2
  have hc : 0 ≤ count ∧ count ≤ 9223372036854775807 := by dsimp [count]; omega
  unfold bin at hrun
  change (newBuffer length >>= _) = .ok out at hrun
  cases hcall : newBuffer length with
  | error e => simp [hcall, Bind.bind, Except.bind] at hrun
  | ok initial =>
    obtain ⟨hsafe, hinitial, hw⟩ := signedCountBuffer_safe count neg initial hc hcall
    rw [hcall] at hrun
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hrun
    change (let (buf, y, i) := binLoop4 lowByte shr (length.toNat / 4 + 1) initial x length
      Except.ok (minusSign neg (binLoop1 lowByte shr neg (length.toNat + 1) buf y i))) = .ok out at hrun
    have hchunk := binLoop4_safe lowByte shr (length.toNat / 4 + 1) initial x length
      hsafe (Int.le_of_eq (hw.trans hinitial.symm))
    generalize binLoop4 lowByte shr (length.toNat / 4 + 1) initial x length = chunk at hchunk hrun
    obtain ⟨buf, y, i⟩ := chunk
    obtain ⟨hs, hl, hi⟩ := hchunk
    obtain ⟨hs', hl'⟩ := binLoop1_safe lowByte shr neg (length.toNat + 1) buf y i hs
      (by rw [hl, hinitial, ← hw]; exact hi)
    have he : minusSign neg (binLoop1 lowByte shr neg (length.toNat + 1) buf y i) = out :=
      Except.ok.inj hrun
    rw [← he]
    cases neg with
    | false => exact hs'
    | true =>
      change BufferSafe (store (binLoop1 lowByte shr true (length.toNat + 1) buf y i) 1 45)
      apply store_safe _ _ _ hs'
      rw [hl', hl, hinitial]
      change 1 ≤ (1 : Int) ∧ 1 ≤ 1 + count
      omega

private theorem hexLoop_safe {U : Type} (lowByte : U → Nat) (shr : U → Nat → U)
    (fuel : Nat) (buf : Buffer) (x : U) (i : Int)
    (h : BufferSafe buf) (hi : i ≤ buf.bytes.length) :
    let (out, _, next) := hexLoop lowByte shr fuel buf x i
    BufferSafe out ∧ out.bytes.length = buf.bytes.length ∧ next ≤ i := by
  induction fuel generalizing buf x i with
  | zero => exact ⟨h, rfl, Int.le_refl _⟩
  | succ fuel ih =>
    rw [hexLoop]
    by_cases stop : i < 2
    · rw [if_pos stop]
      exact ⟨h, rfl, Int.le_refl _⟩
    · rw [if_neg stop]
      dsimp only
      let byte := lowByte x % 256
      let first := store buf (i - 1) (hexChar (byte / 16))
      let next := store first i (hexChar (byte % 16))
      have hfirst : first.bytes.length = buf.bytes.length := List.length_set
      have hnext : next.bytes.length = buf.bytes.length := List.length_set.trans hfirst
      have hs₁ : BufferSafe first := store_safe _ _ _ h ⟨by omega, by omega⟩
      have hs₂ : BufferSafe next := store_safe _ _ _ hs₁ ⟨by omega, by rw [hfirst]; omega⟩
      obtain ⟨hs, hl, hn⟩ := ih next (shr x 8) (i - 2) hs₂ (by rw [hnext]; omega)
      exact ⟨hs, hl.trans hnext, Int.le_trans hn (by omega)⟩

theorem hex_storeBounds {U : Type} (top : U → Nat) (lowByte : U → Nat)
    (shr : U → Nat → U) (x : U) (pad : JInt64) (neg : Bool) (out : Buffer)
    (hwidth : top x ≤ 137438953408)
    (hrun : hex top lowByte shr x pad neg = .ok out) : BufferSafe out := by
  let count := max pad.val (((top x : Int) + 3) / 4)
  let length := wrapInt .i64 (boolInt neg + count)
  have hmax : pad.val ≤ 9223372036854775807 := pad.property.2
  have hc : 0 ≤ count ∧ count ≤ 9223372036854775807 := by dsimp [count]; omega
  unfold hex at hrun
  change (newBuffer length >>= _) = .ok out at hrun
  cases hcall : newBuffer length with
  | error e => simp [hcall, Bind.bind, Except.bind] at hrun
  | ok initial =>
    obtain ⟨hsafe, hinitial, hw⟩ := signedCountBuffer_safe count neg initial hc hcall
    simp only [hcall, Bind.bind, Except.bind, Pure.pure, Except.pure] at hrun
    change (let (buf, y, i) := hexLoop lowByte shr (length.toNat / 2 + 1) initial x length
      Except.ok (minusSign neg (if i > boolInt neg then store buf i (hexChar (lowByte y % 16)) else buf))) = .ok out at hrun
    have hchunk := hexLoop_safe lowByte shr (length.toNat / 2 + 1) initial x length
      hsafe (Int.le_of_eq (hw.trans hinitial.symm))
    generalize hexLoop lowByte shr (length.toNat / 2 + 1) initial x length = chunk at hchunk hrun
    obtain ⟨buf, y, i⟩ := chunk
    obtain ⟨hs, hl, hi⟩ := hchunk
    let final := if i > boolInt neg then store buf i (hexChar (lowByte y % 16)) else buf
    have hfinal : BufferSafe final ∧ final.bytes.length = buf.bytes.length := by
      dsimp only [final]
      split
      · rename_i live
        exact ⟨loop_store_safe _ _ _ _ hs (by rw [hl, hinitial, ← hw]; exact hi) live,
          List.length_set⟩
      · exact ⟨hs, rfl⟩
    have he : minusSign neg final = out := Except.ok.inj hrun
    rw [← he]
    cases neg with
    | false => exact hfinal.1
    | true =>
      change BufferSafe (store final 1 45)
      apply store_safe _ _ _ hfinal.1
      rw [hfinal.2, hl, hinitial]
      change 1 ≤ (1 : Int) ∧ 1 ≤ 1 + count
      omega

open JuliaLean.Derived.Topic4.Group12.NativeFormatWork (topBit_bound) in
theorem radixStoreBounds_native {t : IntTy} (x : JInt t) (pad : JInt64) (neg : Bool)
    (out : Buffer) :
    (formatBin x pad neg = .ok out → BufferSafe out) ∧
    (formatOct x pad neg = .ok out → BufferSafe out) ∧
    (formatHex x pad neg = .ok out → BufferSafe out) := by
  have ht : topBit x ≤ 137438953408 := Nat.le_trans (topBit_bound x) (by decide)
  exact ⟨bin_storeBounds _ _ _ x pad neg out ht,
    oct_storeBounds _ _ _ x pad neg out ht, hex_storeBounds _ _ _ x pad neg out ht⟩

open approvedLayer3.Concrete (bigTopBit bigBin bigOct bigHex) in
theorem radixStoreBounds_big (n : Int) (pad : JInt64) (neg : Bool) (out : Buffer)
    (h : BigIntRepresentable n) :
    (bigBin n pad neg = .ok out → BufferSafe out) ∧
    (bigOct n pad neg = .ok out → BufferSafe out) ∧
    (bigHex n pad neg = .ok out → BufferSafe out) := by
  obtain ⟨limbs, hlimbs, hmag⟩ := h
  have ht : bigTopBit n ≤ 137438953408 := by
    by_cases hz : n = 0
    · simp [bigTopBit, hz]
    · have hk := (Nat.log2_lt (n := n.natAbs) (by omega)).mpr hmag
      simp only [bigTopBit, hz, ite_false]
      omega
  exact ⟨bin_storeBounds _ _ _ n pad neg out ht,
    oct_storeBounds _ _ _ n pad neg out ht, hex_storeBounds _ _ _ n pad neg out ht⟩

open JuliaLean.Derived.Topic4.Group12.FormatWork in
theorem bitstring_storeBounds {U : Type} (bits : Nat) (bitcastByte zextByte truncByte : U → Nat)
    (shr : U → Nat → U) (x : U) (out : Buffer)
    (hbits : (bits : Int) ≤ IntTy.max .u64)
    (hrun : bitstring true bits bitcastByte zextByte truncByte shr x = .ok out) :
    BufferSafe out := by
  let lowByte := fun x => if bits == 8 then bitcastByte x else
    if bits < 8 then zextByte x else truncByte x
  let initial : Buffer := ⟨List.replicate bits 0, [], []⟩
  have hi : initial.bytes.length = bits := List.length_replicate
  have hs : BufferSafe initial := by simp [BufferSafe, initial]
  unfold bitstring at hrun
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hrun
  rw [show newBuffer (bits : Int) = .ok initial from
    newBuffer_nonnegative _ (Int.natCast_nonneg _) hbits] at hrun
  have hchunk := binLoop4_safe lowByte shr (bits / 4 + 1) initial x bits hs (by rw [hi]; exact Int.le_refl _)
  change (Except.ok initial >>= fun buf =>
    let (buf, y, i) := binLoop4 lowByte shr (bits / 4 + 1) buf x bits
    pure (binLoop1 lowByte shr false (i.toNat + 1) buf y i)) = .ok out at hrun
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hrun
  generalize binLoop4 lowByte shr (bits / 4 + 1) initial x bits = chunk at hchunk hrun
  obtain ⟨buf, y, i⟩ := chunk
  obtain ⟨hbuf, hl, hindex⟩ := hchunk
  have hout : binLoop1 lowByte shr false (i.toNat + 1) buf y i = out := Except.ok.inj hrun
  rw [← hout]
  exact (binLoop1_safe lowByte shr false (i.toNat + 1) buf y i hbuf
    (by rw [hl, hi]; exact hindex)).1

theorem nativeBitstring_storeBounds {t : IntTy} (x : JInt t) (out : Buffer)
    (hrun : bitstringBits x = .ok out) : BufferSafe out :=
  bitstring_storeBounds _ _ _ _ _ x out (by cases t <;> decide) hrun

theorem floatBitstring_storeBounds {T : JuliaLean.base.float.FTy}
    (x : JuliaLean.base.float.FV T) (out : Buffer)
    (hrun : approvedLayer3.Concrete.floatBitstring x = .ok out) : BufferSafe out :=
  bitstring_storeBounds _ _ _ _ _ x out (by cases T <;> decide) hrun

theorem primitiveBitstring_storeBounds {bits : Nat} (x : BitVec bits) (out : Buffer)
    (hb : bits < 2 ^ 23)
    (hrun : approvedLayer3.Concrete.primitiveBitstring x = .ok out) : BufferSafe out := by
  apply bitstring_storeBounds _ _ _ _ _ x out _ hrun
  change (bits : Int) ≤ 18446744073709551615
  change bits < 8388608 at hb
  omega

private theorem foldlM_preserves {S A : Type} (good : S → Prop) (allowed : A → Prop)
    (step : S → A → Jl S)
    (hstep : ∀ x a y, good x → allowed a → step x a = .ok y → good y)
    (fuel : List A) (hfuel : ∀ a ∈ fuel, allowed a)
    (x y : S) (hx : good x) (hrun : fuel.foldlM step x = .ok y) : good y := by
  induction fuel generalizing x with
  | nil =>
    have he : x = y := Except.ok.inj hrun
    rwa [← he]
  | cons a tail ih =>
    rw [List.foldlM_cons] at hrun
    cases he : step x a with
    | error e => simp [he, Bind.bind, Except.bind] at hrun
    | ok next =>
      exact ih (fun a ha => hfuel a (List.mem_cons_of_mem _ ha)) next
        (hstep x a next hx (hfuel a (by simp)) he)
        (by simpa only [he, Bind.bind, Except.bind] using hrun)

private def DecBufferSafe (length : Nat) (buf : Buffer) (i : Int) : Prop :=
  BufferSafe buf ∧ buf.bytes.length = length ∧ i ≤ (length : Int)

private theorem decimalPairStore_safe (buf : Buffer) (i : Int) (r byte length : Nat)
    (hb : BufferSafe buf) (hl : buf.bytes.length = length)
    (hi : 2 ≤ i) (hu : i ≤ (length : Int)) (hr : r < 100) :
    DecBufferSafe length
      (store (store (readTable buf (r + 1) 100) i (byte / 256 % 256)) (i - 1) (byte % 256)) (i - 2) := by
  let read := readTable buf (r + 1) 100
  let first := store read i (byte / 256 % 256)
  have hread : BufferSafe read := readTable_safe _ _ _ hb (by omega)
  have hfirst : BufferSafe first := store_safe _ _ _ hread ⟨by omega, by change i ≤ buf.bytes.length; omega⟩
  have hlen : first.bytes.length = length := List.length_set.trans hl
  exact ⟨store_safe _ _ _ hfirst ⟨by omega, by rw [hlen]; omega⟩,
    List.length_set.trans hlen, by omega⟩

private theorem decimalChunkStore_safe (i : Int) (buf out : Buffer) (r rest length : Nat)
    (hb : DecBufferSafe length buf i) (hi : 9 < i)
    (hrun : (List.range 4).foldlM (fun (s : Buffer × Nat) (j : Nat) => do
      let rem := s.2 % 100
      let v ← decimalPair rem
      let str := readTable s.1 (rem + 1) 100
      let str := store str (i - 2 * (j : Int)) (v / 256 % 256)
      let str := store str (i - 2 * (j : Int) - 1) (v % 256)
      pure (str, s.2 / 100)) (buf, r) = .ok (out, rest)) :
    DecBufferSafe length (store out (i - 8) (48 + rest % 256)) (i - 9) := by
  let good := fun (s : Buffer × Nat) => DecBufferSafe length s.1 i
  have h : good (out, rest) := by
    apply foldlM_preserves good (· < 4) _ _ _ _ _ _ hb hrun
    · rintro ⟨b, r⟩ j ⟨b', r'⟩ ⟨hb', hl, hu⟩ hj he
      cases hpair : decimalPair (r % 100) with
      | error e => simp [hpair, Bind.bind, Except.bind] at he
      | ok value =>
        simp only [hpair, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at he
        have hs := decimalPairStore_safe b (i - 2 * (j : Int)) (r % 100) value length
          hb' hl (by omega) (by omega) (Nat.mod_lt _ (by decide))
        exact ⟨(congrArg Prod.fst he) ▸ hs.1, (congrArg Prod.fst he) ▸ hs.2.1, hu⟩
    · intro a ha
      exact List.mem_range.mp ha
  obtain ⟨hs, hl, hu⟩ := h
  exact ⟨store_safe _ _ _ hs ⟨by omega, by rw [hl]; omega⟩,
    List.length_set.trans hl, by omega⟩

private theorem repeatM_preserves {S : Type} (good : S → Prop) (step : S → Jl S)
    (hstep : ∀ x y, good x → step x = .ok y → good y)
    (fuel : Nat) (x y : S) (hx : good x) (hrun : repeatM fuel step x = .ok y) : good y :=
  foldlM_preserves good (fun _ => True) (fun x _ => step x)
    (fun x _ y hx _ hr => hstep x y hx hr) (List.range fuel) (fun _ _ => trivial) x y hx hrun

theorem dec_storeBounds {U : Type} (value : U → Int) (divrem : U → Nat → Jl (U × Nat))
    (ndigits : U → JInt64 → Jl JInt64) (toUInt : U → JInt .u64)
    (x : U) (pad : JInt64) (neg : Bool) (out : Buffer)
    (hcount : ∀ count, ndigits x pad = .ok count → 0 ≤ count.val)
    (hrun : dec value divrem ndigits toUInt x pad neg = .ok out) : BufferSafe out := by
  unfold dec at hrun
  cases hd : ndigits x pad with
  | error e => simp [hd, Bind.bind, Except.bind] at hrun
  | ok count =>
    simp only [hd, Bind.bind, Except.bind] at hrun
    let n := wrapInt .i64 (boolInt neg + count.val)
    change (newBuffer n).bind _ = .ok out at hrun
    cases hnew : newBuffer n with
    | error e => simp [hnew, Except.bind] at hrun
    | ok buf =>
      obtain ⟨hs, hl, hw⟩ := signedCountBuffer_safe count.val neg buf
        ⟨hcount count hd, count.property.2⟩ hnew
      have hi : n = (buf.bytes.length : Int) := hw.trans hl.symm
      simp only [hnew, Except.bind] at hrun
      let chunk := fun (s : Buffer × U × Int) => do
        let (str, x, i) := s
        if i > 9 ∧ value x > IntTy.max .u64 then
          let (d, r) ← divrem x 1000000000
          let (str, r32) ← (List.range 4).foldlM (fun (s : Buffer × Nat) (j : Nat) => do
            let rem := s.2 % 100
            let v ← decimalPair rem
            let str := readTable s.1 (rem + 1) 100
            let str := store str (i - 2 * (j : Int)) (v / 256 % 256)
            let str := store str (i - 2 * (j : Int) - 1) (v % 256)
            pure (str, s.2 / 100)) (str, r % 2^32)
          pure (store str (i - 8) (48 + r32 % 256), d, i - 9)
        else pure s
      change (repeatM (n.toNat / 9 + 1) chunk (buf, x, n)).bind _ = .ok out at hrun
      cases hm : repeatM (n.toNat / 9 + 1) chunk (buf, x, n) with
      | error e => simp [hm, Except.bind] at hrun
      | ok middle =>
        have hmiddle := repeatM_preserves
          (fun s : Buffer × U × Int => DecBufferSafe buf.bytes.length s.1 s.2.2)
          chunk (by
            rintro ⟨b, u, i⟩ ⟨b', u', i'⟩ hvalid hcall
            dsimp only [chunk] at hcall
            split at hcall
            · rename_i guard
              cases hdiv : divrem u 1000000000 with
              | error e => simp [hdiv, Bind.bind, Except.bind] at hcall
              | ok result =>
                rcases result with ⟨q, r⟩
                simp only [hdiv, Bind.bind, Except.bind] at hcall
                split at hcall
                · contradiction
                · rename_i result hfold
                  rcases result with ⟨b₂, r₂⟩
                  have h := decimalChunkStore_safe _ _ _ _ _ _ hvalid guard.1 hfold
                  cases hcall
                  exact h
            · cases hcall
              exact hvalid)
          _ _ _ (show DecBufferSafe buf.bytes.length buf n from ⟨hs, rfl, Int.le_of_eq hi⟩) hm
        obtain ⟨buf', x', i⟩ := middle
        simp only [hm, Except.bind] at hrun
        let pair := fun (s : Buffer × JInt .u64 × Int) => do
          let (str, y, i) := s
          if i ≥ 2 then
            let d := JuliaLean.base.int.lit .u64 (y.val / 100)
            let r := (y.val % 100).toNat
            let v ← decimalPair r
            let str := readTable str (r + 1) 100
            pure (store (store str i (v / 256 % 256)) (i - 1) (v % 256), d, i - 2)
          else pure s
        change (repeatM (i.toNat / 2 + 1) pair (buf', toUInt x', i)).bind _ = .ok out at hrun
        cases hf : repeatM (i.toNat / 2 + 1) pair (buf', toUInt x', i) with
        | error e => simp [hf, Except.bind] at hrun
        | ok finish =>
          have hfinish := repeatM_preserves
            (fun s : Buffer × JInt .u64 × Int => DecBufferSafe buf.bytes.length s.1 s.2.2)
            pair (by
              rintro ⟨b, y, i⟩ ⟨b', y', i'⟩ ⟨hb, hlen, hupper⟩ he
              dsimp only [pair] at he
              split at he
              · rename_i htwo
                let r := (y.val % 100).toNat
                have hr : r < 100 := by
                  have h := Int.emod_lt_of_pos y.val (by decide : (0 : Int) < 100)
                  dsimp only [r]; omega
                cases hread : decimalPair r with
                | error e => simp [r, hread, Bind.bind, Except.bind] at he
                | ok byte =>
                  change (decimalPair r).bind _ = .ok _ at he
                  rw [hread] at he
                  cases he
                  exact decimalPairStore_safe _ _ _ _ _ hb hlen htwo hupper hr
              · cases he
                exact ⟨hb, hlen, hupper⟩)
            _ _ _ hmiddle hf
          obtain ⟨b, y, k⟩ := finish
          simp only [hf, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at hrun
          let final := if k > boolInt neg then store b k (48 + (y.val % 10).toNat % 256) else b
          have he : minusSign neg final = out := hrun
          obtain ⟨hbuf, hlen, hupper⟩ := hfinish
          have hfinal : BufferSafe final ∧ final.bytes.length = buf.bytes.length := by
            dsimp only [final]
            split
            · rename_i live
              exact ⟨loop_store_safe _ _ _ _ hbuf (by rw [hlen]; exact hupper) live,
                List.length_set.trans hlen⟩
            · exact ⟨hbuf, hlen⟩
          rw [← he]
          cases neg with
          | false => exact hfinal.1
          | true =>
            change BufferSafe (store final 1 45)
            apply store_safe _ _ _ hfinal.1
            rw [hfinal.2, hl]
            change 1 ≤ (1 : Int) ∧ 1 ≤ 1 + count.val
            have hp := hcount count hd
            omega

private theorem maxDigitCount_nonnegative (count pad : JInt64) (hc : 0 ≤ count.val) :
    0 ≤ (JuliaLean.base.int.lit .i64 (max pad.val count.val)).val := by
  have hlo : 0 ≤ max pad.val count.val := Int.le_trans hc (Int.le_max_right _ _)
  have hhi : max pad.val count.val ≤ IntTy.max .i64 :=
    Int.max_le.mpr ⟨pad.property.2, count.property.2⟩
  rw [JuliaLean.Proofs.base.int.lit_of_fits
    (show fits .i64 (max pad.val count.val) from
      ⟨Int.le_trans (by decide) hlo, hhi⟩)]
  exact hlo

open JuliaLean.Derived.Topic4.Group12.PositiveCountWork (native_of_positive_count) in
theorem nativeDecimal_storeBounds (digits : DefaultDecimalGeneric)
    (t : IntTy) (x : JInt t) (pad : JInt64) (neg : Bool) (out : Buffer)
    (hrun : formatDec digitCallees x pad neg = .ok out) : BufferSafe out := by
  unfold formatDec at hrun
  apply dec_storeBounds _ _ _ _ _ _ _ _ _ hrun
  intro count hcount
  obtain ⟨d, hcall, hs⟩ := digits.1 t x
  change ndigitsPositiveBits x (JuliaLean.base.int.lit .i64 10) = .ok d at hcall
  have hbase : (JuliaLean.base.int.lit .i64 10).val = 10 := rfl
  have hnd := (native_of_positive_count digitCallees x (JuliaLean.base.int.lit .i64 10)
    pad d (by decide) hcall (by simpa only [hbase] using hs)).1
  rw [hnd] at hcount
  have he : JuliaLean.base.int.lit .i64 (max pad.val d.val) = count := Except.ok.inj hcount
  rw [← he]
  exact maxDigitCount_nonnegative d pad hs.1

open approvedLayer3.Concrete (bigDec bigDivrem bigNdigits bigZero bigPositive) in
theorem bigDecimal_storeBounds (digits : DefaultDecimalGeneric)
    (decimal : Int → Jl JInt64) (x : Int) (pad : JInt64) (neg : Bool) (out : Buffer)
    (hx : BigIntRepresentable x) (hrun : bigDec decimal x pad neg = .ok out) :
    BufferSafe out := by
  unfold bigDec at hrun
  apply dec_storeBounds _ _ _ _ _ _ _ _ _ hrun
  intro count hcount
  obtain ⟨d, hcall, hs⟩ := digits.2 decimal x hx
  change bigPositive decimal x 10 = .ok d at hcall
  have hnd : bigNdigits decimal x 10 pad.val = .ok (max pad.val d.val) := by
    simp only [bigNdigits, ndigits, bigZero, ndigitsZero, id,
      show ¬ (10 : Int) < -1 by decide, show (10 : Int) > 1 by decide,
      ite_false, ite_true, hcall, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [hnd] at hcount
  have he : JuliaLean.base.int.lit .i64 (max pad.val d.val) = count := Except.ok.inj hcount
  rw [← he]
  exact maxDigitCount_nonnegative d pad hs.1

private def AppendFootprint (before after : Buffer) : Prop :=
  ∃ writes reads, after.bytes.length = before.bytes.length ∧
    after.writes = before.writes ++ writes ∧ after.tableReads = before.tableReads ++ reads ∧
    (∀ i ∈ writes, 1 ≤ i ∧ i ≤ (before.bytes.length : Int)) ∧
    (∀ r ∈ reads, 1 ≤ r.1 ∧ r.1 ≤ (r.2 : Int))

private theorem appendFootprint_refl (buf : Buffer) : AppendFootprint buf buf :=
  ⟨[], [], rfl, (List.append_nil _).symm, (List.append_nil _).symm, by simp, by simp⟩

private theorem AppendFootprint.trans {a b c : Buffer}
    (h : AppendFootprint a b) (k : AppendFootprint b c) : AppendFootprint a c := by
  obtain ⟨ws, rs, hlen, hw, hr, hws, hrs⟩ := h
  obtain ⟨ws', rs', klen, kw, kr, kws, krs⟩ := k
  refine ⟨ws ++ ws', rs ++ rs', klen.trans hlen, ?_, ?_, ?_, ?_⟩
  · rw [kw, hw, List.append_assoc]
  · rw [kr, hr, List.append_assoc]
  · intro i hi
    rcases List.mem_append.mp hi with ha | hb
    · exact hws i ha
    · simpa only [hlen] using kws i hb
  · intro r hr
    exact (List.mem_append.mp hr).elim (hrs r) (krs r)

private theorem appendFootprint_store (buf : Buffer) (i : Int) (byte : Nat)
    (hi : 1 ≤ i ∧ i ≤ (buf.bytes.length : Int)) : AppendFootprint buf (store buf i byte) :=
  ⟨[i], [], List.length_set, rfl, (List.append_nil _).symm, by simpa, by simp⟩

private theorem appendFootprint_read (buf : Buffer) (i : Int) (size : Nat)
    (hi : 1 ≤ i ∧ i ≤ (size : Int)) : AppendFootprint buf (readTable buf i size) :=
  ⟨[], [(i, size)], rfl, (List.append_nil _).symm, rfl, by simp, by simpa⟩

private theorem AppendFootprint.safe {before after : Buffer}
    (h : AppendFootprint before after) : NewAccessesSafe before after := by
  obtain ⟨ws, rs, hl, hw, hr, hws, hrs⟩ := h
  unfold NewAccessesSafe
  rw [hw, hr, List.drop_append_length, List.drop_append_length, hl]
  exact ⟨hws, hrs⟩

private theorem appendLoop_footprint {t : IntTy} (fuel : Nat)
    (i pos : Int) (x : JInt t) (buf out : Buffer) (j : Int) (y : JInt t)
    (hlen : 0 ≤ i) (hp : 1 ≤ pos) (hspan : pos + i - 1 ≤ buf.bytes.length)
    (hmax : (buf.bytes.length : Int) ≤ 9223372036854775807)
    (hrun : appendLoop Subtype.val unsignedDivrem fuel i x buf pos = .ok (j, y, out)) :
    0 ≤ j ∧ j ≤ i ∧ AppendFootprint buf out := by
  induction fuel generalizing i x buf with
  | zero =>
    cases hrun
    exact ⟨hlen, Int.le_refl _, appendFootprint_refl _⟩
  | succ fuel ih =>
    rw [appendLoop] at hrun
    by_cases hs : i < 2
    · rw [if_pos hs] at hrun
      cases hrun
      exact ⟨hlen, Int.le_refl _, appendFootprint_refl _⟩
    · let q := JuliaLean.base.int.lit t (x.val.tdiv 100)
      let r := (x.val.tmod 100).toNat
      have hdiv : unsignedDivrem x 100 = .ok (q, r) := rfl
      simp only [hs, ite_false, hdiv, Bind.bind, Except.bind] at hrun
      cases hpair : decimalPair r with
      | error e => simp only [hpair, Except.bind, reduceCtorEq] at hrun
      | ok pair =>
        simp only [hpair, Except.bind] at hrun
        have hr : r < 100 := (Int.toNat_lt' (by decide)).mpr (Int.tmod_lt_of_pos _ (by decide))
        have hleft : wrapInt .i64 (pos + i - 2) = pos + i - 2 :=
          wrapInt_of_inRange _ _ (by change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807; omega)
        have hright : wrapInt .i64 (pos + i - 1) = pos + i - 1 :=
          wrapInt_of_inRange _ _ (by change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807; omega)
        rw [hleft, hright] at hrun
        let read := readTable buf (r + 1) 100
        let left := store read (pos + i - 2) (pair % 256)
        let next := store left (pos + i - 1) (pair / 256 % 256)
        have hl : left.bytes.length = buf.bytes.length := List.length_set
        have hn : next.bytes.length = buf.bytes.length := List.length_set.trans hl
        have h₁ : AppendFootprint buf read := appendFootprint_read _ _ _ (by omega)
        have h₂ : AppendFootprint read left := appendFootprint_store _ _ _ (by
          change 1 ≤ pos + i - 2 ∧ pos + i - 2 ≤ (buf.bytes.length : Int)
          omega)
        have h₃ : AppendFootprint left next := appendFootprint_store _ _ _ (by rw [hl]; omega)
        obtain ⟨hj, hj', h₄⟩ := ih (i - 2) q next (by omega) (by rw [hn]; omega)
          (by rw [hn]; exact hmax) hrun
        exact ⟨hj, by omega, h₁.trans (h₂.trans (h₃.trans h₄))⟩

private theorem appendC_footprint {t : IntTy} (x : JInt t) (len pos : JInt64)
    (buf out : Buffer) (next : JInt64)
    (hlen : 0 ≤ len.val) (hp : 1 ≤ pos.val)
    (hspan : pos.val + len.val - 1 ≤ buf.bytes.length)
    (hmax : (buf.bytes.length : Int) ≤ 9223372036854775807)
    (hrun : appendCDigits Subtype.val unsignedDivrem len x buf pos = .ok (out, next)) :
    AppendFootprint buf out := by
  unfold appendCDigits at hrun
  cases hloop : appendLoop Subtype.val unsignedDivrem (len.val.toNat / 2 + 1)
      len.val x buf pos.val with
  | error e => simp only [hloop, Bind.bind, Except.bind, reduceCtorEq] at hrun
  | ok result =>
    rcases result with ⟨i, y, b⟩
    obtain ⟨_, hi, h⟩ := appendLoop_footprint _ _ _ _ _ _ _ _ hlen hp hspan hmax hloop
    have hb : b.bytes.length = buf.bytes.length := by
      obtain ⟨_, _, hb, _⟩ := h
      exact hb
    simp only [hloop, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at hrun
    rw [← hrun.1]
    by_cases hone : i = 1
    · rw [if_pos hone]
      exact h.trans (appendFootprint_store _ _ _ (by rw [hb]; omega))
    · rw [if_neg hone]
      exact h

theorem appendC_storeBounds {t : IntTy} (x : JInt t) (len pos : JInt64)
    (buf out : Buffer) (next : JInt64)
    (hlen : 0 ≤ len.val) (hp : 1 ≤ pos.val)
    (hspan : pos.val + len.val - 1 ≤ buf.bytes.length)
    (hmax : (buf.bytes.length : Int) ≤ 9223372036854775807)
    (hrun : appendCDigits Subtype.val unsignedDivrem len x buf pos = .ok (out, next)) :
    NewAccessesSafe buf out :=
  (appendC_footprint x len pos buf out next hlen hp hspan hmax hrun).safe

private def appendZeroStep (s : Buffer × JInt64) (_ : Nat) : Buffer × JInt64 :=
  (store s.1 s.2.val 48, JuliaLean.base.int.add s.2 (JuliaLean.base.int.lit .i64 1))

private theorem appendZero_footprint (fuel : List Nat) (buf : Buffer) (pos : JInt64)
    (hp : 1 ≤ pos.val) (hspan : pos.val + (fuel.length : Int) - 1 ≤ buf.bytes.length)
    (hmax : (buf.bytes.length : Int) ≤ 9223372036854775807) :
    AppendFootprint buf (fuel.foldl appendZeroStep (buf, pos)).1 := by
  induction fuel generalizing buf pos with
  | nil => exact appendFootprint_refl buf
  | cons _ fuel ih =>
    let b := store buf pos.val 48
    let p := JuliaLean.base.int.add pos (JuliaLean.base.int.lit .i64 1)
    have hlen : b.bytes.length = buf.bytes.length := List.length_set
    have h := appendFootprint_store buf pos.val 48 ⟨hp, by simp only [List.length_cons] at hspan; omega⟩
    change AppendFootprint buf (fuel.foldl appendZeroStep (b, p)).1
    by_cases he : fuel = []
    · subst fuel
      exact h
    · have hnonempty := List.length_pos_iff.mpr he
      have hpos : p.val = pos.val + 1 := by
        change (JuliaLean.base.int.add_int pos (JuliaLean.base.int.lit .i64 1)).val = _
        rw [JuliaLean.Proofs.base.int.add_int_val, show (JuliaLean.base.int.lit .i64 1).val = 1 from rfl]
        apply wrapInt_of_inRange
        change (-9223372036854775808 : Int) ≤ _ ∧ _ ≤ 9223372036854775807
        simp only [List.length_cons] at hspan
        omega
      apply h.trans
      apply ih b p
      · omega
      · rw [hlen, hpos]
        simp only [List.length_cons] at hspan
        omega
      · rwa [hlen]

private theorem appendNine_footprint {t : IntTy} (x : JInt t) (pos : JInt64)
    (buf out : Buffer) (next : JInt64)
    (hp : 1 ≤ pos.val) (hspan : pos.val + 8 ≤ buf.bytes.length)
    (hmax : (buf.bytes.length : Int) ≤ 9223372036854775807)
    (hrun : appendNineDigits Subtype.val (appendCDigits Subtype.val unsignedDivrem) x buf pos =
      .ok (out, next)) : AppendFootprint buf out := by
  unfold appendNineDigits at hrun
  by_cases hz : x.val = 0
  · rw [if_pos hz] at hrun
    have h := appendZero_footprint (List.range 9) buf pos hp (by
      simp only [List.length_range, show ((9 : Nat) : Int) = 9 from rfl]
      omega) hmax
    change (let (b, p) := (List.range 9).foldl appendZeroStep (buf, pos)
      Except.ok (b, p)) = .ok (out, next) at hrun
    generalize (List.range 9).foldl appendZeroStep (buf, pos) = result at h hrun
    rcases result with ⟨b, p⟩
    have he := congrArg Prod.fst (Except.ok.inj hrun)
    change b = out at he
    exact he ▸ h
  · rw [if_neg hz] at hrun
    apply appendC_footprint _ _ _ _ _ _ (by decide) hp _ hmax hrun
    change pos.val + 9 - 1 ≤ buf.bytes.length
    omega

theorem appendNine_storeBounds {t : IntTy} (x : JInt t) (pos : JInt64)
    (buf out : Buffer) (next : JInt64)
    (hp : 1 ≤ pos.val) (hspan : pos.val + 8 ≤ buf.bytes.length)
    (hmax : (buf.bytes.length : Int) ≤ 9223372036854775807)
    (hrun : appendNineDigits Subtype.val (appendCDigits Subtype.val unsignedDivrem) x buf pos =
      .ok (out, next)) : NewAccessesSafe buf out :=
  (appendNine_footprint x pos buf out next hp hspan hmax hrun).safe

theorem appendFast_storeBounds {t : IntTy} (x : JInt t) (len pos : JInt64)
    (buf out : Buffer) (next : JInt64)
    (hlen : 0 ≤ len.val) (hp : 1 ≤ pos.val)
    (hspan : pos.val + len.val - 1 ≤ buf.bytes.length)
    (hmax : (buf.bytes.length : Int) ≤ 9223372036854775807)
    (hrun : appendCDigitsFast Subtype.val unsignedDivrem (JuliaLean.base.int.remT .u64)
      (appendCDigits Subtype.val unsignedDivrem)
      (appendNineDigits Subtype.val (appendCDigits Subtype.val unsignedDivrem))
      len x buf pos = .ok (out, next)) : NewAccessesSafe buf out := by
  let step := fun (s : Int × JInt t × Buffer) => do
    let (i, digits, buf) := s
    if i > 9 ∧ digits.val > IntTy.max .u64 then
      let (d, c) ← unsignedDivrem digits 1000000000
      let (buf, _) ← appendNineDigits Subtype.val (appendCDigits Subtype.val unsignedDivrem)
        (JuliaLean.base.int.lit .u32 c) buf (JuliaLean.base.int.lit .i64 (pos.val + i - 9))
      pure (i - 9, d, buf)
    else pure s
  let good := fun (s : Int × JInt t × Buffer) =>
    0 ≤ s.1 ∧ s.1 ≤ len.val ∧ AppendFootprint buf s.2.2
  have valid : ∀ s v, good s → step s = .ok v → good v := by
    rintro ⟨i, x, b⟩ v ⟨hi, hil, frame⟩ he
    dsimp only [step] at he
    split at he
    · rename_i guard
      let q := JuliaLean.base.int.lit t (x.val.tdiv 1000000000)
      let r := (x.val.tmod 1000000000).toNat
      have hdiv : unsignedDivrem x 1000000000 = .ok (q, r) := rfl
      let p := JuliaLean.base.int.lit .i64 (pos.val + i - 9)
      let a := JuliaLean.base.int.lit .u32 r
      have hbytes : b.bytes.length = buf.bytes.length := by
        obtain ⟨_, _, hh, _⟩ := frame
        exact hh
      have hp' : p.val = pos.val + i - 9 := by
        apply JuliaLean.Proofs.base.int.lit_of_fits
        change (-9223372036854775808 : Int) ≤ _ ∧ _ ≤ 9223372036854775807
        omega
      simp only [hdiv, Bind.bind, Except.bind] at he
      change (appendNineDigits Subtype.val (appendCDigits Subtype.val unsignedDivrem) a b p).bind _ = _ at he
      cases hcall : appendNineDigits Subtype.val (appendCDigits Subtype.val unsignedDivrem) a b p with
      | error e => simp only [hcall, Except.bind, reduceCtorEq] at he
      | ok result =>
        rcases result with ⟨b', p'⟩
        have h := appendNine_footprint a p b b' p' (by omega) (by rw [hp', hbytes]; omega)
          (by rwa [hbytes]) hcall
        simp only [hcall, Except.bind, Pure.pure, Except.pure] at he
        cases he
        exact ⟨by omega, by omega, frame.trans h⟩
    · cases he
      exact ⟨hi, hil, frame⟩
  unfold appendCDigitsFast at hrun
  change (repeatM (len.val.toNat / 9 + 1) step (len.val, x, buf)).bind _ = _ at hrun
  cases hre : repeatM (len.val.toNat / 9 + 1) step (len.val, x, buf) with
  | error e => simp only [hre, Except.bind, reduceCtorEq] at hrun
  | ok state =>
    have inv := repeatM_preserves good step valid _ _ _ ⟨hlen, Int.le_refl _, appendFootprint_refl _⟩ hre
    rcases state with ⟨i, y, b⟩
    obtain ⟨hi, hil, frame⟩ := inv
    have hl : b.bytes.length = buf.bytes.length := by
      obtain ⟨_, _, hh, _⟩ := frame
      exact hh
    let d := JuliaLean.base.int.lit .i64 i
    let u := JuliaLean.base.int.remT .u64 y
    have hd : d.val = i := by
      apply JuliaLean.Proofs.base.int.lit_of_fits
      exact ⟨Int.le_trans (by decide) hi, Int.le_trans hil len.property.2⟩
    simp only [hre, Except.bind] at hrun
    change (appendCDigits Subtype.val unsignedDivrem d u b pos).bind _ = _ at hrun
    cases ha : appendCDigits Subtype.val unsignedDivrem d u b pos with
    | error e => simp only [ha, Except.bind, reduceCtorEq] at hrun
    | ok result =>
      rcases result with ⟨b', p'⟩
      have h := appendC_footprint u d pos b b' p' (by rwa [hd]) hp (by rw [hd, hl]; omega)
        (by rwa [hl]) ha
      simp only [ha, Except.bind, Pure.pure, Except.pure] at hrun
      cases hrun
      exact (frame.trans h).safe

open approvedLayer3.Concrete (bigString bigBase bigBin bigOct bigDec bigHex) in
theorem formattingMemorySafe_of_baseBounds (digits : DefaultDecimalGeneric)
    (nativeBase : ∀ (t b : IntTy) (n : JInt t) (base : JInt b) (pad : JInt64)
      (neg : Bool) (out : Buffer),
      formatBase approvedLayer2.Concrete.digitCallees base n pad neg = .ok out → BufferSafe out)
    (bigBaseBounds : ∀ decimal (n base : Int) (pad : JInt64) (neg : Bool) (out : Buffer),
      BigIntRepresentable n → bigBase decimal base n pad neg = .ok out → BufferSafe out) :
    FormattingMemorySafeFull := by
  refine ⟨?_, ?_, fun _ => nativeBitstring_storeBounds, ?_, ?_, ?_, ?_,
    nativeBase, ?_, bigBaseBounds, ?_, fun _ => floatBitstring_storeBounds⟩
  · intro t b p n base pad out hrun
    let effective := JuliaLean.base.int.lit .i64 (min (max pad.val (IntTy.min .i64)) (IntTy.max .i64))
    let abs := unsignedAbs n
    let neg := decide (n.val < 0)
    obtain ⟨hbin, hoct, hhex⟩ := radixStoreBounds_native abs effective neg out
    unfold stringBits string_Integer at hrun
    dsimp only [splitSign_Integer] at hrun
    split at hrun
    · exact hbin hrun
    · split at hrun
      · exact hoct hrun
      · split at hrun
        · exact nativeDecimal_storeBounds digits _ abs effective neg out hrun
        · split at hrun
          · exact hhex hrun
          · split at hrun
            · exact nativeBase _ _ abs base effective neg out hrun
            · cases hc : JuliaLean.base.int.convert t.toSigned n with
              | error e => simp only [hc, Bind.bind, Except.bind, reduceCtorEq] at hrun
              | ok value =>
                simp only [hc, Bind.bind, Except.bind] at hrun
                exact nativeBase _ _ value base effective false out hrun
  · intro decimal n base pad out hn hrun
    let effective := JuliaLean.base.int.lit .i64 (min (max pad (IntTy.min .i64)) (IntTy.max .i64))
    let abs := bigOps.abs n
    let neg := decide (n < 0)
    have habs : BigIntRepresentable abs := by
      obtain ⟨limbs, hlimbs, hmag⟩ := hn
      exact ⟨limbs, hlimbs, by simpa only [abs, bigOps, Int.natAbs_natCast] using hmag⟩
    obtain ⟨hbin, hoct, hhex⟩ := radixStoreBounds_big abs effective neg out habs
    unfold bigString string_Integer at hrun
    dsimp only [splitSign_Integer, id] at hrun
    split at hrun
    · exact hbin hrun
    · split at hrun
      · exact hoct hrun
      · split at hrun
        · exact bigDecimal_storeBounds digits decimal abs effective neg out habs hrun
        · split at hrun
          · exact hhex hrun
          · split at hrun
            · exact bigBaseBounds decimal abs base effective neg out habs hrun
            · exact bigBaseBounds decimal n base effective false out hn hrun
  · intro t n len pos before after next _ hlen hp hs hm hrun
    exact appendC_storeBounds n len pos before after next hlen hp hs hm hrun
  · intro t n pos before after next _ hp hs hm hrun
    exact appendNine_storeBounds n pos before after next hp hs hm hrun
  · intro t n len pos before after next _ hlen hp hs hm hrun
    exact appendFast_storeBounds n len pos before after next hlen hp hs hm hrun
  · intro t n pad neg call out _ hm hrun
    obtain ⟨hbin, hoct, hhex⟩ := radixStoreBounds_native n pad neg out
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hbin hrun
    · exact hoct hrun
    · exact nativeDecimal_storeBounds digits t n pad neg out hrun
    · exact hhex hrun
  · intro decimal n pad neg call out hn _ hm hrun
    obtain ⟨hbin, hoct, hhex⟩ := radixStoreBounds_big n pad neg out hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hbin hrun
    · exact hoct hrun
    · exact bigDecimal_storeBounds digits decimal n pad neg out hn hrun
    · exact hhex hrun
  · intro bits x out _ hb
    exact primitiveBitstring_storeBounds x out hb

end JuliaLean.Proofs.base.intfuncs.holdRestated
