import SurfaceResidualDerivative

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 90000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Matrix TauCeti TopologicalSpace
open scoped NNReal ContDiff Manifold Matrix BigOperators Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)

local notation "E" => ChartPlane
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "a" => toSobolevChartFamily c hc horient

variable {α : ℝ≥0} {reference g : SurfaceMetricInCharts c} {σ : M → ℝ}
  (coeff : SurfaceResidualCoefficients c α reference g σ)
  (hα : α ≤ 1)

local notation "J" => SurfaceJets α c

variable [Fintype ι]


local instance : NormedAddCommGroup (SurfaceDirichletJets α c) :=
  normedAddCommGroup_surfaceChartJets c (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

local instance : NormedSpace ℝ (SurfaceDirichletJets α c) :=
  normedSpace_surfaceChartJets c (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

include hc horient coeff hα in
/-- Analytic residual and its conductivity derivative on the class with prescribed
boundary value determined by the reference jet. -/
abbrev exists_surfaceDirichletJetsResidual_linearized
    (hcover : (⋃ i, (c i).innerSource) = univ)
    {p : ℝ} (hp : 1 < p) (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0) :=
  exists_analyticAt_surfaceJetAffineResidual_linearized c hc horient coeff hα
    (surfaceDirichletJetsToSurfaceJets c) hcover hp z₀ hnc

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceDirichletJetsResidual_linearized
