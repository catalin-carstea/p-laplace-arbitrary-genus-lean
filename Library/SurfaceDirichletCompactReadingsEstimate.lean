import SurfaceDirichletCompactReadings
import SurfaceDirichletLinearizedKernel
import SchauderCompactEstimate

noncomputable section

set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Matrix TauCeti TopologicalSpace
open scoped NNReal Manifold ContDiff Matrix Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [CompactSpace M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)

local notation "E" => ChartPlane
local notation "H" => ChartPlane →L[ℝ] ChartPlane →L[ℝ] ℝ

local instance : SeminormedAddCommGroup H :=
  (ContinuousLinearMap.toNormedAddCommGroup : NormedAddCommGroup H).toSeminormedAddCommGroup

local instance {X : Type*} [TopologicalSpace X] :
    NormedAddCommGroup (BoundedContinuousFunction X H) :=
  @BoundedContinuousFunction.instNormedAddCommGroup X H _ ContinuousLinearMap.toNormedAddCommGroup

local instance : NormedSpace ℝ H := ContinuousLinearMap.toNormedSpace

local instance {X : Type*} [TopologicalSpace X] :
    NormedSpace ℝ (BoundedContinuousFunction X H) := BoundedContinuousFunction.instNormedSpace

variable {α : ℝ≥0} {reference g : SurfaceMetricInCharts c} {σ : M → ℝ}
  (coeff : SurfaceResidualCoefficients c α reference g σ)
  (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)

local notation "J" => SurfaceJets α c
local notation "D₀" => SurfaceDirichletJets α c

local instance : NormedAddCommGroup D₀ :=
  normedAddCommGroup_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

local instance : NormedSpace ℝ D₀ :=
  normedSpace_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

include coeff hσ hσpos in
/-- A supplied a priori estimate for the actual linearized Dirichlet
residual loses its lower-order term. The term measured by the compact
projection is the maximum of all continuous jet sup norms. -/
theorem exists_norm_le_surfaceDirichletResidual_of_readingsSchauderEstimate
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {p : ℝ} (hp : 1 < p) (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (D : D₀ →L[ℝ] SurfaceHolder c α)
    (hD : ∀ w i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
      (D w).val i x = normalizedChartResidual c reference
        (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀
          (surfaceDirichletJetsToSurfaceJets c w) hnc) i x)
    (hα : 0 < α) {C : ℝ} (hC : 0 ≤ C)
    (hest : ∀ w, ‖w‖ ≤ C * (‖D w‖ + ‖surfaceDirichletContinuousReadingsL (α := α) c w‖)) :
    ∃ A > 0, ∀ w, ‖w‖ ≤ A * ‖D w‖ := by
  let : CompleteSpace D₀ := completeSpace_compatibleChartJets (F := ℝ) α
    (fun i => (c i).coordinateClosure)
    (fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})
    (fun i q => (c i).coordinates.symm q)
  have hinj : Injective D := surfaceDirichletResidual_linearized_injective
    c hc horient coeff hσ hσpos hcover root hroot ρ hρ hp z₀ hnc D hD
  let R : D₀ →L[ℝ] SurfaceDirichletContinuousReadings c := surfaceDirichletContinuousReadingsL c
  have hR : IsCompactOperator R := isCompactOperator_surfaceDirichletContinuousReadingsL c hc hα
  let : NormedSpace ℝ (SurfaceDirichletContinuousReadings c) := Pi.normedSpace
  refine exists_norm_le_of_injective_compact_estimate (X := D₀) (Y := SurfaceHolder c α)
    (Z := SurfaceDirichletContinuousReadings c) D R hinj hR hC ?_
  intro x
  exact hest x

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.exists_norm_le_surfaceDirichletResidual_of_readingsSchauderEstimate
