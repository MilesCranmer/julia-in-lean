import JuliaLean.Codegen.AllocOpt.Model
import JuliaLean.Codegen.AllocOpt.Properties
import JuliaLean.Codegen.Layout.Ext.Properties
import JuliaLean.Codegen.Layout.FieldAccess
import JuliaLean.CompilerChecks.ConcreteEval
import JuliaLean.CompilerChecks.LatticeProperties
import JuliaLean.CompilerChecks.SoundnessEffects.GateSemantics
import JuliaLean.CompilerChecks.SoundnessLattice.Validity
import JuliaLean.CompilerChecks.TfuncsExt.Memory
import JuliaLean.Interleave.ExtBase.Once
import JuliaLean.Interleave.ExtBase.Sync
import JuliaLean.Proofs.Bugs.AnnotationsMetaPrintf
import JuliaLean.Proofs.Bugs.ArrayAliasing
import JuliaLean.Proofs.Bugs.ArraysAndCollections
import JuliaLean.Proofs.Bugs.DatesAndRandom
import JuliaLean.Proofs.Bugs.DatesTestShow
import JuliaLean.Proofs.Bugs.EmptyMatrixBounds
import JuliaLean.Proofs.Bugs.Irrationals
import JuliaLean.Proofs.Bugs.LinalgEmptyInputs
import JuliaLean.Proofs.Bugs.ProfileMmapPkg
import JuliaLean.Proofs.Bugs.RangesAndDims
import JuliaLean.Proofs.Bugs.ReplAndMarkdown
import JuliaLean.Proofs.Bugs.SetsStatisticsLinalg
import JuliaLean.Proofs.Bugs.SparseAndMapslices
import JuliaLean.Proofs.Bugs.StringsAndParsing
import JuliaLean.Proofs.Bugs.StylingTarPrintf
import JuliaLean.Proofs.Bugs.TomlAndVersions
import JuliaLean.Proofs.Bugs.UnicodePathsReflection
import JuliaLean.Proofs.Search.dates.RoundingFixed
import JuliaLean.Proofs.Search.printf.Integer
import JuliaLean.Proofs.Search.printf.Text
import JuliaLean.Proofs.Search.ranges.CharRelations
import JuliaLean.Proofs.Search.ranges.StepContracts
import JuliaLean.Proofs.Search.rational.Conversion
import JuliaLean.Proofs.Search.roundints.Rounding
import JuliaLean.Proofs.base.abstractset.Bugs
import JuliaLean.Proofs.base.abstractset.Claims
import JuliaLean.Proofs.base.abstractset.SetLoops
import JuliaLean.Proofs.base.complex.gaps
import JuliaLean.Proofs.base.floatfuncs.gaps
import JuliaLean.Proofs.base.loading.ExtendedContracts
import JuliaLean.Proofs.base.twiceprecision.gaps.endpoints
import JuliaLean.Proofs.base.twiceprecision.gaps.linrange
import JuliaLean.Proofs.base.twiceprecision.gaps.lowendpoints
import JuliaLean.Proofs.base.twiceprecision.gaps.operations
import JuliaLean.Proofs.base.twiceprecision.gaps.operations.iteration
import JuliaLean.Proofs.base.twiceprecision.gaps.searchsorted
import JuliaLean.Proofs.base.twiceprecision.gaps.searchsorted_lin
import JuliaLean.Proofs.base.twiceprecision.gaps.smallcases
import JuliaLean.Rooting.Sites

/-!
Proofs cited by `bugs/*.yaml` that the registry does not list. No other module
imports this one; `scripts/audit.sh` builds it so that these files stay checked.
-/
