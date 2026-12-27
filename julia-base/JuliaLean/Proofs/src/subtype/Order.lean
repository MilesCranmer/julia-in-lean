import JuliaLean.Proofs.src.subtype.Post

/-!
The order that `jl_subtype` must compute on ground types, defined without the algorithm.

A ground type is built from `Union{}`, type names applied to ground parameters, fixed-length tuples,
and `Int` and `Symbol` parameters. It has no `Union`, `UnionAll`, type variable, `Vararg` or
`Type{...}`. All types of values whose parameters are ground are ground: `Int`, `Vector{Float64}`,
`Tuple{Int, Dict{Symbol, Int}}`, and so are their declared supertypes.
-/

namespace JuliaLean.Proofs.src.subtype

open JuliaLean.C

def tuple (ps : List Val) : Val := .datatype tupleName ps

/-- A ground type or parameter. Its type names are declared, and have as many parameters as declared. -/
inductive Ground (T : Types) : Val → Prop
  | bottom : Ground T .bottom
  | long (n : Int) : Ground T (.long n)
  | symbol (s : String) : Ground T (.symbol s)
  | data (name : String) (ps : List Val)
      (arity : name = tupleName ∨ ∃ tn, T.names.find? name = some tn ∧
        ps.length = (wrapperVars tn.wrapper).length)
      (params : ∀ p ∈ ps, Ground T p) : Ground T (.datatype name ps)

/-- `y` is a proper declared supertype of `x`: `sup` was applied one or more times. -/
inductive Above (sup : Val → Val) : Val → Val → Prop
  | one (x : Val) : Above sup x (sup x)
  | more {x y : Val} : Above sup (sup x) y → Above sup x y

/-- What a universe of declared types satisfies, with `sup` as the `supertype` function.

* `super`: `superOf` (`jl_get_super`) computes `sup` whenever it answers.
* `acyclic`: the type name of a type does not come back among its declared supertypes. Julia rejects
  such a declaration, because a supertype is declared before the type.
* `wrapper`: a type name without parameters, other than `Tuple`, is its own wrapper. -/
structure Declared (T : Types) (sup : Val → Val) : Prop where
  super : ∀ n m x, Ground T x → PostC (superOf n T (subOps m T) x) (· = sup x)
  ground : ∀ x, Ground T x → Ground T (sup x)
  data : ∀ x, x.isDatatype = true → (sup x).isDatatype = true
  top : sup anyType = anyType
  tuple : ∀ ps, sup (tuple ps) = anyType
  acyclic : ∀ x y, Ground T x → Above sup x y → y.name? = x.name? → x = anyType
  anyParams : ∀ ps, Ground T (.datatype "Core.Any" ps) → ps = []
  wrapper : ∀ name tn, T.names.find? name = some tn → name ≠ tupleName →
    tn.wrapper.isUnionall = false → tn.wrapper = .datatype name []

/-- The subtype order on ground types: `Union{}` is least, `Any` is greatest, tuples of the same
length are covariant, and any other type is below exactly itself and its declared supertypes. -/
inductive Sub (sup : Val → Val) : Val → Val → Prop
  | bot (y : Val) : Sub sup .bottom y
  | any (x : Val) : Sub sup x anyType
  | refl (x : Val) : Sub sup x x
  | tup (ps qs : List Val) (len : ps.length = qs.length)
      (elts : ∀ i (h : i < ps.length), Sub sup ps[i] (qs[i]'(len ▸ h))) :
      Sub sup (tuple ps) (tuple qs)
  | up (x y : Val) (hx : x.isDatatype = true) (h : Sub sup (sup x) y) : Sub sup x y

variable {T : Types} {sup : Val → Val}

theorem tuple_ne_any (ps : List Val) : tuple ps ≠ anyType := by
  intro h
  have : tupleName = "Core.Any" := by injection h
  exact absurd this (by decide)

theorem beqList_eq {ps : List Val} (ih : ∀ p ∈ ps, ∀ b, Val.beq p b = true → p = b) :
    ∀ qs, Val.beqList ps qs = true → ps = qs := by
  induction ps with
  | nil => intro qs h; cases qs <;> simp_all [Val.beqList]
  | cons p ps hi =>
    intro qs h
    cases qs with
    | nil => simp [Val.beqList] at h
    | cons q qs =>
      simp only [Val.beqList, Bool.and_eq_true] at h
      rw [ih p (by simp) q h.1, hi (fun p hp => ih p (by simp [hp])) qs h.2]

theorem Ground.beq_eq {a : Val} (ha : Ground T a) : ∀ b, Val.beq a b = true → a = b := by
  induction ha with
  | bottom => intro b h; cases b <;> simp_all [Val.beq]
  | long n => intro b h; cases b <;> simp_all [Val.beq]
  | symbol n => intro b h; cases b <;> simp_all [Val.beq]
  | data name ps ar hp ih =>
    intro b h
    cases b <;> simp only [Val.beq, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    rw [h.1, beqList_eq ih _ h.2]

mutual
theorem beq_self : ∀ a : Val, Val.beq a a = true
  | .datatype _ ps => by simp [Val.beq, beqList_self ps]
  | .union a b | .intersect a b | .typeapp a b => by simp [Val.beq, beq_self a, beq_self b]
  | .typeeq a | .typeegal a | .unionall _ _ _ _ a => by simp [Val.beq, beq_self a]
  | .typevar .. | .bottom | .long _ | .symbol _ | .mutableRef .. | .module _ => by simp [Val.beq]
  | .vararg t n => by simp [Val.beq, beqOpt_self t, beqOpt_self n]
  | .bits t _ => by simp [Val.beq, beq_self t]
  | .imm t xs => by simp [Val.beq, beq_self t, beqList_self xs]
theorem beqList_self : ∀ as : List Val, Val.beqList as as = true
  | [] => by simp [Val.beqList]
  | a :: as => by simp [Val.beqList, beq_self a, beqList_self as]
theorem beqOpt_self : ∀ a : Option Val, Val.beqOpt a a = true
  | none => by simp [Val.beqOpt]
  | some a => by simp [Val.beqOpt, beq_self a]
end

theorem Ground.beq_iff {a : Val} (ha : Ground T a) (b : Val) : (a == b) = true ↔ a = b :=
  ⟨ha.beq_eq b, fun h => h ▸ beq_self a⟩

theorem Sub.of_any {z : Val} (D : Declared T sup) (h : Sub sup anyType z) : z = anyType := by
  have : ∀ x, Sub sup x z → x = anyType → z = anyType := by
    intro x h
    induction h with
    | bot => intro hx; cases hx
    | any => exact fun _ => rfl
    | refl => exact id
    | tup ps qs => exact fun hx => absurd hx (tuple_ne_any ps)
    | up x y _ _ ih => intro hx; subst hx; exact ih h D.top
  exact this _ h rfl

theorem Sub.of_tuple {ps : List Val} {z : Val} (D : Declared T sup) (h : Sub sup (tuple ps) z) :
    z = anyType ∨ ∃ qs, z = tuple qs ∧ ∃ len : ps.length = qs.length,
      ∀ i (h : i < ps.length), Sub sup ps[i] (qs[i]'(len ▸ h)) := by
  generalize hx : tuple ps = x at h
  cases h with
  | bot => simp [tuple] at hx
  | any => exact .inl rfl
  | refl => exact .inr ⟨ps, hx.symm, rfl, fun i _ => .refl _⟩
  | tup ps' qs len elts =>
    have : ps = ps' := by injection hx
    subst this
    exact .inr ⟨qs, rfl, len, elts⟩
  | up x y _ h => subst hx; rw [D.tuple] at h; exact .inl (h.of_any D)

/-- The order is transitive. -/
theorem Sub.trans {x y z : Val} (D : Declared T sup) (h : Sub sup x y) (h' : Sub sup y z) :
    Sub sup x z := by
  induction h generalizing z with
  | bot => exact .bot _
  | any => rw [h'.of_any D]; exact .any _
  | refl => exact h'
  | tup ps qs len _ ih =>
    rcases h'.of_tuple D with rfl | ⟨rs, rfl, len', elts'⟩
    · exact .any _
    · exact .tup _ _ (len.trans len') fun i hi => ih i hi (elts' i (len ▸ hi))
  | up x y hx _ ih => exact .up _ _ hx (ih h')

theorem Sub.data {x y : Val} (D : Declared T sup) (h : Sub sup x y) (hx : x.isDatatype = true) :
    y.isDatatype = true := by
  induction h with
  | bot => cases hx
  | any => rfl
  | refl => exact hx
  | tup => rfl
  | up x y _ _ ih => exact ih (D.data x hx)

/-- Below a type that is not a tuple are only `Union{}`, the type itself and what declares it. -/
theorem Sub.nominal {x y : Val} (h : Sub sup x y) (hx : x ≠ .bottom)
    (hd : ∀ u, u.isDatatype = true → (sup u).isDatatype = true) (hy : ∀ qs, y ≠ tuple qs) :
    y = anyType ∨ x = y ∨ Above sup x y := by
  induction h with
  | bot => exact absurd rfl hx
  | any => exact .inl rfl
  | refl => exact .inr (.inl rfl)
  | tup ps qs => exact absurd rfl (hy qs)
  | up x y hx' _ ih =>
    have : sup x ≠ .bottom := by intro h; have := hd x hx'; rw [h] at this; cases this
    rcases ih this hy with h | h | h
    · exact .inl h
    · exact .inr (.inr (h ▸ .one x))
    · exact .inr (.inr (.more h))

theorem Above.trans {x y z : Val} (h : Above sup x y) (h' : Above sup y z) : Above sup x z := by
  induction h with
  | one => exact .more h'
  | more _ ih => exact .more (ih h')

theorem Above.of_tuple {ps : List Val} {y : Val} (D : Declared T sup) (h : Above sup (tuple ps) y) :
    y = anyType := by
  have any : ∀ {x y}, Above sup x y → x = anyType → y = anyType := by
    intro x y h
    induction h with
    | one => rintro rfl; exact D.top
    | more _ ih => rintro rfl; exact ih D.top
  generalize hx : tuple ps = x at h
  cases h with
  | one => subst hx; exact D.tuple ps
  | more h => subst hx; exact any h (D.tuple ps)

theorem Ground.eq_any {T : Types} {sup : Val → Val} (D : Declared T sup) {x : Val} (hx : Ground T x)
    (h : x.name? = some "Core.Any") : x = anyType := by
  cases hx <;> simp [Val.name?] at h
  subst h
  rename_i ps hp ar
  rw [D.anyParams ps (.data _ _ ar hp)]
  rfl

/-- Two types of one name that is not `Tuple` are related only if they are equal: parameters are
invariant. -/
theorem Sub.same_name {n : String} {ps qs : List Val} (D : Declared T sup)
    (gx : Ground T (.datatype n ps)) (hn : n ≠ tupleName)
    (h : Sub sup (.datatype n ps) (.datatype n qs)) : ps = qs := by
  have hy : ∀ rs, Val.datatype n qs ≠ tuple rs := by
    intro rs h; injection h with h _; exact hn h
  rcases h.nominal (by simp) D.data hy with h | h | h
  · have := gx.eq_any D (by injection h with h _; simp [Val.name?, h])
    rw [← h] at this; injection this
  · injection h
  · have hx := D.acyclic _ _ gx h rfl
    have := (Sub.up _ _ (by rfl) (.refl _) : Sub sup (.datatype n ps) (sup (.datatype n ps)))
    have any : ∀ {x y}, Above sup x y → x = anyType → y = anyType := by
      intro x y h
      induction h with
      | one => rintro rfl; exact D.top
      | more _ ih => rintro rfl; exact ih D.top
    have hy := any h hx
    rw [← hy] at hx; injection hx

/-- A value parameter is below only itself and `Any`. -/
theorem Sub.of_value {x y : Val} (h : Sub sup x y) (hx : x.isDatatype = false) (hb : x ≠ .bottom) :
    y = x ∨ y = anyType := by
  cases h with
  | bot => exact absurd rfl hb
  | any => exact .inr rfl
  | refl => exact .inl rfl
  | tup => cases hx
  | up _ _ hx' => rw [hx] at hx'; cases hx'

theorem Sub.to_bot {x : Val} (D : Declared T sup) (h : Sub sup x .bottom) : x = .bottom := by
  cases hd : x.isDatatype with
  | true => have := h.data D hd; cases this
  | false =>
    by_cases hb : x = .bottom
    · exact hb
    · rcases h.of_value hd hb with h | h
      · exact h.symm
      · cases h

/-- The order is antisymmetric, so mutual subtyping of ground types is `===`. -/
theorem Sub.antisymm {x y : Val} (D : Declared T sup) (gx : Ground T x) (gy : Ground T y)
    (h : Sub sup x y) (h' : Sub sup y x) : x = y := by
  induction gx generalizing y with
  | bottom => exact (h'.to_bot D).symm
  | long n =>
    rcases h.of_value rfl (by simp) with h | rfl
    · exact h.symm
    · exact h'.of_any D
  | symbol n =>
    rcases h.of_value rfl (by simp) with h | rfl
    · exact h.symm
    · exact h'.of_any D
  | data n ps ar hp ih =>
    by_cases hn : n = tupleName
    · subst hn
      rcases Sub.of_tuple D (ps := ps) h with rfl | ⟨qs, rfl, len, elts⟩
      · exact h'.of_any D
      · rcases Sub.of_tuple D h' with h | ⟨rs, h, len', elts'⟩
        · exact absurd h (tuple_ne_any ps)
        · have : ps = rs := by injection h
          subst this
          have : ps = qs := by
            refine List.ext_getElem len fun i hi hj => ?_
            cases gy with
            | data _ _ _ hq =>
              exact ih _ (List.getElem_mem hi) (hq _ (List.getElem_mem hj)) (elts i hi) (elts' i hj)
          rw [this]; rfl
    · by_cases hy : ∃ qs, y = tuple qs
      · obtain ⟨qs, rfl⟩ := hy
        rcases h'.of_tuple D with h1 | ⟨rs, h1, _⟩
        · rw [h1] at h; exact absurd (h.of_any D) (tuple_ne_any qs)
        · injection h1 with h1 _; exact absurd h1 hn
      · have hx : ∀ rs, Val.datatype n ps ≠ tuple rs := by
          intro rs h; injection h with h _; exact hn h
        rcases h.nominal (by simp) D.data (by intro qs hq; exact hy ⟨qs, hq⟩) with rfl | h1 | h1
        · exact h'.of_any D
        · exact h1
        · have hb : y ≠ .bottom := by rintro rfl; have := h.data D rfl; cases this
          rcases h'.nominal hb D.data hx with h2 | h2 | h2
          · rw [h2] at h ⊢; exact (h.of_any D).symm
          · exact h2.symm
          · have hx := D.acyclic _ _ (.data n ps ar hp) (h1.trans h2) rfl
            rw [hx] at h ⊢; exact (h.of_any D).symm

end JuliaLean.Proofs.src.subtype
