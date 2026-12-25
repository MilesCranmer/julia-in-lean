import JuliaLean.base.multidimensional
import JuliaLean.Registry.Types
import JuliaLean.Proofs.base.multidimensional.range_hash
import JuliaLean.Proofs.base.multidimensional.hash_consistency
import JuliaLean.Proofs.base.multidimensional.cartesian_iteration
import JuliaLean.Proofs.base.multidimensional.cartesian_shapes
import JuliaLean.Proofs.base.multidimensional.cartesian_refutations
import JuliaLean.Proofs.base.multidimensional.circcopy
import JuliaLean.Proofs.base.multidimensional.alias_overlap
import JuliaLean.Proofs.base.operators
import JuliaLean.Proofs.base.int
import JuliaLean.Proofs.base.reduce

/-!
# Properties of `base/multidimensional.jl`

Specifications refer to the source-mirrored definitions. Established range and tuple
lemmas are reused through explicit equivalence proofs, rather than keeping properties
about an old implementation.
-/
namespace JuliaLean.Proofs.base.multidimensional

open JuliaLean JuliaLean.base.multidimensional

deriving instance DecidableEq for Except

end JuliaLean.Proofs.base.multidimensional
