import TheoremA1Inverse
import ReconstructionNoncriticalProved
import ReconstructionEffective
import QuadraticDNBridge
import SurfaceMixedRecovery
import MixedGaugeConverse
import SurfaceBulkProperties
import CoordinatePiola
import FluxFrechet
import Topology.SurfaceCapNativeGenus
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Reference definitions shared with the proof

The `C^{k,α}` norms used in the statement of Theorem 1.4, declared here so that the proof modules
can import them under their final names.  Imports and context are those of `Reference.lean`.
-/

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TauCeti Bundle Function Matrix
open scoped Manifold ContDiff ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

/-- The `C^{k,α}` norm of a scalar function `f` on a set `S` of the coordinate plane, with
derivatives taken within `S`: the sum of the suprema over `S` of the derivatives of order
`0, …, k` and the `α`-Hölder seminorm of the derivative of order `k`. -/
def holderNormWithin (k : ℕ) (α : ℝ) (S : Set SurfacePlane) (f : SurfacePlane → ℝ) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range (k + 1), ⨆ x ∈ S, ‖iteratedFDerivWithin ℝ j f S x‖ₑ) +
    ⨆ x ∈ S, ⨆ y ∈ S,
      ‖iteratedFDerivWithin ℝ k f S x - iteratedFDerivWithin ℝ k f S y‖ₑ / edist x y ^ α

/-- The `C^{k,α}` norm of a function on `M` in the fixed finite atlas `c`: the maximum over the
charts of the `C^{k,α}` norm of its coordinate reading on the closed chart core. -/
def atlasHolderNorm {M ι : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    (c : ι → RelativelyCompactSurfaceChart M) (k : ℕ) (α : ℝ) (f : M → ℝ) : ℝ≥0∞ :=
  ⨆ i, holderNormWithin k α (c i).coordinateClosure (f ∘ (c i).coordinates.symm)

/-- The `C^{k,α}` distance in the fixed finite atlas `c` of two metrics given by their chart
coefficient matrices: the maximum over the charts of the sum over the four entries. -/
def atlasMetricHolderDist {M ι : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M) (k : ℕ) (α : ℝ)
    (G₁ G₂ : ι → SurfacePlane → Matrix (Fin 2) (Fin 2) ℝ) : ℝ≥0∞ :=
  ⨆ i, ∑ a : Fin 2, ∑ b : Fin 2,
    holderNormWithin k α (c i).coordinateClosure (fun q => G₁ i q a b - G₂ i q a b)

end PLaplaceGenus
