import JuliaLean.CompilerChecks.LatticeProperties

namespace JuliaLean.CompilerChecks.SoundnessLattice

open JuliaLean.C JuliaLean.CompilerChecks JuliaLean.CompilerChecks.LatticeProperties

/-- The pinned source's recursive validity test.
`Compiler/src/abstractlattice.jl:281-283` at f755f49:
```julia
@nospecializeinfer is_valid_lattice(𝕃::AbstractLattice, @nospecialize(elem)) =
    is_valid_lattice_norec(𝕃, elem) && is_valid_lattice(widenlattice(𝕃), elem)
@nospecializeinfer is_valid_lattice(𝕃::JLTypeLattice, @nospecialize(elem)) = is_valid_lattice_norec(𝕃, elem)
```
`Lattice.isValid` in the supplied model instead uses disjunction. -/
def sourceIsValid (L : Lattice) (a : Abs) : Bool :=
  match L with
  | .jlType => L.isValidNorec a
  | .consts p | .partials p | .conditionals p | .interConditionals p |
    .mustAliases p | .interMustAliases p | .inference p =>
    L.isValidNorec a && sourceIsValid p a

/-- Each standard extension of the native type lattice still contains every native type.
The layer docstrings call them extensions adjoining extra elements
(`Compiler/src/abstractlattice.jl:15-96`). -/
def nativeTypesValid : Prop :=
  ∀ (L : Lattice) (t : Val), StdLattice L → t.isType = true →
    sourceIsValid L (.ty t) = true

theorem nativeTypesValid_refuted : ¬ nativeTypesValid := by
  intro h
  have hs : StdLattice (.consts .jlType) := by
    simp [StdLattice]
  have ht : anyType.isType = true := by decide
  have hf := h (.consts .jlType) anyType hs ht
  change false = true at hf
  cases hf

/-- The discrepancy affects every native type in every extension layer, rather than
only the witness used to refute completeness. -/
theorem native_types_rejected_in_extensions (L : Lattice) (t : Val)
    (h : L ≠ .jlType) : sourceIsValid L (.ty t) = false := by
  cases L <;> simp_all [sourceIsValid, Lattice.isValidNorec]

end JuliaLean.CompilerChecks.SoundnessLattice
