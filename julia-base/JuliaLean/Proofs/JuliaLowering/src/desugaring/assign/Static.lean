import JuliaLean.Proofs.JuliaLowering.src.desugaring.assign.Spec

/-!
Facts about the output of single functions, for trees of any size.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.desugaring.assign

open JuliaLean.JuliaLowering.desugar

/-! ### `begin` and `end` -/

mutual
/-- `begin` or `end` in `e` that belongs to the array around `e`: not inside the indices of
another `a[...]`, and not in the name of a keyword. -/
def openBeginend : Ex → Bool
  | .mk .ref (a :: _) => openBeginend a
  | .mk .ref [] => false
  | .mk .kw [_, x] => openBeginend x
  | .mk .kw _ => false
  | .mk (.ident .begin_) _ | .mk (.ident .end_) _ => true
  | .mk _ cs => openBeginendL cs
def openBeginendL : List Ex → Bool
  | [] => false
  | e :: es => openBeginend e || openBeginendL es
end

theorem openL_lengths (splats : List Ex) (h : openBeginendL splats = false) :
    openBeginendL (splats.map fun s => nd .call [lf (.fn .top .length), s]) = false := by
  induction splats with
  | nil => rfl
  | cons s ss ih =>
    simp only [openBeginendL, Bool.or_eq_false_iff] at h
    simp [openBeginendL, openBeginend, h.1, ih h.2]

mutual
theorem open_replace (arr : Ex) (n : Nat) (splats : List Ex) (last : Bool)
    (ha : openBeginend arr = false) (hs : openBeginendL splats = false) :
    ∀ e, openBeginend (replaceBeginend arr n splats last e) = false
  | .mk k cs => by
    unfold replaceBeginend
    dsimp only
    split
    · split
      · split <;> simp [openBeginend, openBeginendL, call, top, int, ha]
      · simp [openBeginend, openBeginendL, call, top, ha, openL_lengths splats hs]
    · split
      · split <;> simp [openBeginend, openBeginendL, call, top, int, ha]
      · simp [openBeginend, openBeginendL, call, top, ha, openL_lengths splats hs]
    · split
      · simpa [openBeginend] using open_replace arr n splats last ha hs _
      · simp [openBeginend]
    · split
      · simpa [openBeginend] using open_replace arr n splats last ha hs _
      · rename_i h
        unfold openBeginend
        split <;> simp_all
    · have := open_replaceL arr n splats last ha hs cs
      unfold openBeginend
      split <;> simp_all
theorem open_replaceL (arr : Ex) (n : Nat) (splats : List Ex) (last : Bool)
    (ha : openBeginend arr = false) (hs : openBeginendL splats = false) :
    ∀ es, openBeginendL (replaceBeginendL arr n splats last es) = false
  | [] => rfl
  | e :: es => by
    simp [replaceBeginendL, openBeginendL, open_replace arr n splats last ha hs e,
      open_replaceL arr n splats last ha hs es]
end

/-- After `replace_beginend`, no `begin` or `end` of this index is left. -/
def BeginEndReplaced : Prop :=
  ∀ (arr : Ex) (n : Nat) (splats : List Ex) (last : Bool) (e : Ex),
    openBeginend arr = false → openBeginendL splats = false →
    openBeginend (replaceBeginend arr n splats last e) = false

theorem beginEndReplaced : BeginEndReplaced := fun arr n splats last e ha hs =>
  open_replace arr n splats last ha hs e

/-! ### `hvcat` -/

/-- The sum of the row sizes in `(n1, ..., nk)`. -/
def sumSizes (sizes : List Ex) : Int :=
  (sizes.map fun | .mk (.int n) _ => n | _ => 0).sum

/-- The row sizes that `expand_vcat` gives to `hvcat` count the elements that follow them. -/
def HvcatSizes : Prop :=
  ∀ (elements : List Ex) (s s' : St) (o : Orig) (sizes flat : List Ex),
    expandVcat none elements s =
      .ok (nd .call (lf (.fn o .hvcat) :: nd .tuple sizes :: flat), s') →
    sumSizes sizes = flat.length

theorem sizes_sum (elements : List Ex) :
    sumSizes (elements.map fun e => int (if e.k == .row then e.cs.length else 1)) =
      (elements.flatMap fun e => if e.k == .row then e.cs else [e]).length := by
  induction elements with
  | nil => rfl
  | cons e es ih =>
    simp only [sumSizes, List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append,
      Int.natCast_add] at ih ⊢
    rw [ih]
    by_cases h : (e.k == .row) = true <;> simp [int, h]

theorem hvcatSizes : HvcatSizes := by
  intro elements s s' o sizes flat h
  simp only [expandVcat, checkNoParameters, checkNoAssignment, bind, StateT.bind, pure,
    Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, call, top,
        Ex.mk.injEq, List.cons.injEq, K.fn.injEq, Option.toList, List.nil_append] at h
       first
        | (obtain ⟨⟨-, ⟨-, h⟩, -⟩, -⟩ := h; cases h; done)
        | (obtain ⟨⟨-, -, ⟨-, h⟩, h'⟩, -⟩ := h; subst h h'; exact sizes_sum elements))

end JuliaLean.Proofs.JuliaLowering.src.desugaring.assign
