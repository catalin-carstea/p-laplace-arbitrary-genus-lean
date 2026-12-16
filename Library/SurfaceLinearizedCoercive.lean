import SurfaceDirichletOverlapEstimate
import SurfaceLinearizedGlobalEstimate

noncomputable section

set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function TauCeti
open scoped NNReal ContDiff Manifold Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0}

local notation "D₀" => SurfaceDirichletJets α c
local notation "E" => ChartPlane

local instance : NormedAddCommGroup D₀ :=
  normedAddCommGroup_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})
local instance : NormedSpace ℝ D₀ :=
  normedSpace_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

include hc in
theorem surfaceSchauderOverlapControl (hα : α ≤ 1) :
    SurfaceSchauderOverlapControl (α := α) c := by
  intro i j
  obtain ⟨K, hK, h⟩ := exists_surfaceDirichlet_overlapEstimate c hc hα i j
  refine ⟨K, hK, fun w x y hd hx hy => ?_⟩
  have hchange (q : E) : (c i).coordinateChange (c j) q = schauderOverlapImage c i j q := rfl
  have hxy := h w x y hx hy hd
  dsimp only at hxy ⊢
  rw [hchange x, hchange y] at hxy
  simpa only [surfaceJetSecond, domainRead_of_mem _ _ x.property,
    domainRead_of_mem _ _ y.property, surfaceDirichletJetsToSurfaceJets_apply_reading,
    HolderSpace.toBoundedContinuousFunction_apply] using hxy

include hc horient in
/-- The actual homogeneous linearized Dirichlet operator at a noncritical
surface jet has a global Schauder estimate without a lower-order remainder. -/
theorem exists_surfaceLinearizedDirichlet_coercive
    [CompactSpace M] [PreconnectedSpace M]
    {reference g : SurfaceMetricInCharts c} {σ : M → ℝ}
    (coeff : SurfaceResidualCoefficients c α reference g σ)
    (hα : 0 < α) (hα₁ : α < 1) {p : ℝ} (hp : 1 < p)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x) (z₀ : SurfaceJets α c)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (L : D₀ →L[ℝ] SurfaceHolder c α)
    (hL : ∀ w i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
      (L w).val i x = normalizedChartResidual c reference
        (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀
          ((surfaceDirichletJetsToSurfaceJets c) w) hnc) i x)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    ∃ C > 0, ∀ w, ‖w‖ ≤ C * ‖L w‖ :=
  exists_surfaceLinearizedDirichlet_coercive_of_overlap c hc horient coeff hα hα₁ hp hσ hσpos
    z₀ hnc L hL (surfaceSchauderOverlapControl c hc hα₁.le) hcover root hroot ρ hρ

#print axioms exists_surfaceLinearizedDirichlet_coercive

end PLaplaceGenus.DirichletHolder
