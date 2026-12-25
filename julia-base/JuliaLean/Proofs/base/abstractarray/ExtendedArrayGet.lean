import JuliaLean.base.abstractarray
import JuliaLean.base.array
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.abstractarray.ExtendedArrayGet

open JuliaLean JuliaLean.base.abstractarray JuliaLean.Reasonable

private inductive IntegerIndex (Other : Type) where
  | boolean (value : Bool)
  | fixed (ty : IntTy) (value : JInt ty)
  | other (value : Other)

private def toIndex (selected : Other → Result I64) : IntegerIndex Other → Result I64
  | .boolean b => .error (.julia (.argumentError s!"invalid index: {b} of type Bool"))
  | .fixed _ i => liftJulia (JuliaLean.ArrayOps.toIndexArray i)
  | .other i => selected i

/-- At a native unchecked read, the existing bounds result records that the
memory access has no valid value. A checked read rejects before flattening. -/
private def readLinear (a : JuliaLean.AbstractArraySpecs.Arr E) (checked : Bool) (i : I64) : Result E :=
  if checked && !JuliaLean.AbstractArraySpecs.checkboundsBool a [i] then .error (.julia .boundsError)
  else tupleGet a.data i

private def readNative (a : JuliaLean.AbstractArraySpecs.Arr E) (checked : Bool) : List I64 → Result E
  | [] => readLinear a checked (int 1)
  | [i] => readLinear a checked i
  | i :: j :: rest =>
    JuliaLean.base.array.getindexCartesian
      (fun a is => if checked && !JuliaLean.AbstractArraySpecs.checkboundsBool a is then
          .error (.julia .boundsError) else .ok ())
      (fun a is => .ok (JuliaLean.AbstractArraySpecs.sub2indRecurse a.axes (int 1) (int 1) is))
      (fun a i => readLinear a false i) a i j rest

private def get (selected : Other → Result I64) (a : JuliaLean.AbstractArraySpecs.Arr E)
    (checked : Bool) (i : IntegerIndex Other) (rest : List (IntegerIndex Other)) : Result E :=
  getindexIntegerArray (fun _ (j, js) => (j :: js).mapM (toIndex selected))
    (fun a js => readNative a checked js) a i rest

private def Get (reasonable : Bool) : Prop :=
  ∀ (E Other : Type) (selected : Other → Result I64) (a : JuliaLean.AbstractArraySpecs.Arr E)
    (checked : Bool) (i : IntegerIndex Other) (rest : List (IntegerIndex Other)),
    (reasonable = true → ReasonableArray (a.axes.map fun ax => (ax.lo.val, ax.hi.val)) a.data.length) →
    (∀ e, toIndex selected i = .error e → get selected a checked i rest = .error e) ∧
    (∀ js, (i :: rest).mapM (toIndex selected) = .ok js →
      checked = true → JuliaLean.AbstractArraySpecs.checkboundsBool a js = false → js ≠ [] →
      get selected a checked i rest = .error (.julia .boundsError))

def getProp : Prop := Get false
def getRprop : Prop := Get true

theorem getProven : getProp := by
  intro E Other selected a checked i rest _
  refine ⟨?_, ?_⟩
  · intro e h
    simp [get, getindexIntegerArray, List.mapM_cons, h, Bind.bind, Except.bind]
  · intro js h hchecked hbounds hne
    subst checked
    unfold get getindexIntegerArray
    simp only [h, Bind.bind, Except.bind]
    rcases js with _ | ⟨j, _ | ⟨k, tail⟩⟩
    · exact False.elim (hne rfl)
    · simp [readNative, readLinear, hbounds]
    · simp [readNative, JuliaLean.base.array.getindexCartesian, hbounds, Bind.bind, Except.bind]

theorem getRweaken : getProp → getRprop := by
  intro h E Other selected a checked i rest _
  exact h E Other selected a checked i rest (fun impossible => Bool.noConfusion impossible)

theorem getRproven : getRprop := getRweaken getProven

def entries : List Registry.Entry := [
  { id := "abstractarray-extended-1369", juliaFile := "base/abstractarray.jl"
    juliaFns := ["getindex(A::Array, i1::Integer, I::Integer...)"]
    statement := "Integer canonicalization precedes both the linear and Cartesian native reads. A failing first conversion propagates unchanged; checked out-of-bounds indices fail before a cell is read."
    source := "base/abstractarray.jl:1369; base/indices.jl:247-258,319-323; base/array.jl:974-978"
    status := .proven, prop := ``getProp, thm := some ``getProven
    rstatus := .proven, rprop := some ``getRprop, rweaken := some ``getRweaken, rthm := some ``getRproven }]

end JuliaLean.Proofs.base.abstractarray.ExtendedArrayGet
