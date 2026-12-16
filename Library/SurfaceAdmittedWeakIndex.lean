import SurfaceAllPConnectedInteriorCriticalIndices
import SurfaceBoundaryIntrinsicCovector
import SurfaceCommonTraceNoncriticalConsumer
import SurfaceWindingIndexData

noncomputable section

open Filter Function Set MeasureTheory TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Topology Gradient Matrix.Norms.Elementwise

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]

local notation "a" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := ENNReal.ofReal p) a ENNReal.ofReal_ne_top
local notation "T" => surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option linter.defProp false in
/-- Boundary admissibility excludes the flat branch for the same weak
minimizer and supplies the interior regularity and strict index data. -/
def surfaceAdmittedWeakIndex
    (hinner : (⋃ j, (c j).innerSource) = univ)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι HS M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) (u : V)
    (hweak : let part := surfaceWeightedPartition c hc ho g σ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.val w.val = 0)
    (hA : ∀ j, ContDiffOn ℝ 3
      (fun q => weightedPChartMatrix p (σ ((c j).coordinates.symm q)) (g.coeff j q)) (c j).domain)
    (κ : M → E) (hκ : ContMDiff HS (𝓡 2) ∞ κ)
    (o : Manifold.Orientation HS M (Fin 2))
    (hκo : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o standardDevelopingOrientation κ x)
    (hRef : ∀ j q, q ∈ (c j).domain → 0 < (fderiv ℝ (κ ∘ (c j).coordinates.symm) q).det)
    (F : M → ℝ) (hF : ContMDiff HS IR 1 F)
    (hRead : ∀ i, (W1p.value (u.val i) : E → ℝ) =ᵐ[volume.restrict ((c i).domain : Set E)]
      F ∘ (c i).coordinates.symm)
    (hNonempty : ((HS).boundary M).Nonempty)
    (hAdmitted : ∀ x ∈ (HS).boundary M, mfderiv HS IR F x ≠ 0) :=
  let hImm (x : M) := (hκo x).isInvertible_mfderiv.injective
  let y := hNonempty.choose
  let hy := hNonempty.choose_spec
  let interiorSeed := exists_interior_developingCovector_ne_zero κ hκ hImm F hF (hAdmitted y hy)
  let hx₀ := interiorSeed.choose_spec.1
  let hNC := interiorSeed.choose_spec.2
  let analytic := surfaceWeakPChart_globalC1_offCritical_and_negative_indices hc ho hp
    hinner g σ hσ hσpos ρ hρ u hweak hA F hF hRead hx₀ hNC
  let charts := analytic.2.choose
  exists_surfaceWindingIndexData c hc hinner κ hκ o hκo hRef F hF analytic.1
    hAdmitted charts analytic.2.choose_spec

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceAdmittedWeakIndex
