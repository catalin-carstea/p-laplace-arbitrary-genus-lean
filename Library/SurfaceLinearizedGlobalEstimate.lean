import SurfaceLinearizedGlobalAbsorption
import SurfaceInnerChartLebesgueNumber
import SurfaceDirichletCompactReadingsEstimate

noncomputable section

set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Matrix TauCeti Metric
open scoped NNReal ContDiff Manifold Matrix BigOperators Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source x).det)

local notation "E" => ChartPlane
local notation "H" => E →L[ℝ] E →L[ℝ] ℝ

variable {α : ℝ≥0} {reference g : SurfaceMetricInCharts c} {σ : M → ℝ}
  (coeff : SurfaceResidualCoefficients c α reference g σ)

local notation "J" => SurfaceJets α c
local notation "D₀" => SurfaceDirichletJets α c
local notation "w̃" w => surfaceDirichletJetsToSurfaceJets c w

local instance : SeminormedAddCommGroup H :=
  (ContinuousLinearMap.toNormedAddCommGroup : NormedAddCommGroup H).toSeminormedAddCommGroup
local instance {X : Type*} [TopologicalSpace X] :
    NormedAddCommGroup (BoundedContinuousFunction X H) :=
  @BoundedContinuousFunction.instNormedAddCommGroup X H _ ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedAddCommGroup D₀ :=
  normedAddCommGroup_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})
local instance : NormedSpace ℝ D₀ :=
  normedSpace_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

omit [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- Take one near-pair radius over all compact atlas cores. -/
theorem surfaceSchauderShortPairCover_of_innerSource_cover
    (hcover : (⋃ j, (c j).innerSource) = univ) : SurfaceSchauderShortPairCover c := by
  classical
  intro t ht
  choose d hd hpair using fun i => exists_short_pair_shared_innerSource c hcover t ht i
  let S : Finset ℝ := insert 1 (Finset.univ.image d)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let δ := Finset.min' S hS
  have hδ : 0 < δ := by
    rcases Finset.mem_insert.mp (Finset.min'_mem S hS) with h | h
    · rw [show δ = 1 from h]
      exact zero_lt_one
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      change 0 < S.min' hS
      rw [← hi]
      exact hd i
  refine ⟨δ, hδ, ?_⟩
  intro i x y hxy
  have hδi : δ ≤ d i := Finset.min'_le S _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  exact hpair i x y (hxy.trans hδi)

include coeff in
/-- The global noncritical Dirichlet residual controls the full Hölder jet norm
when exact quantitative covariance on closed overlaps is available. -/
theorem exists_surfaceLinearizedDirichlet_coercive_of_overlap
    [CompactSpace M] [PreconnectedSpace M]
    (hα : 0 < α) (hα1 : α < 1) {p : ℝ} (hp : 1 < p)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x) (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (L : D₀ →L[ℝ] SurfaceHolder c α)
    (hL : ∀ w i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
      (L w).val i x = normalizedChartResidual c reference
        (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀ (w̃ w) hnc) i x)
    (hO : SurfaceSchauderOverlapControl (α := α) c)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    ∃ C > 0, ∀ w, ‖w‖ ≤ C * ‖L w‖ := by
  have hpair : SurfaceSchauderShortPairCover c :=
    surfaceSchauderShortPairCover_of_innerSource_cover c hcover
  have hass : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : D₀, ‖w‖ ≤
      C * (‖L w‖ + ‖surfaceDirichletContinuousReadingsL (α := α) c w‖) :=
    exists_surfaceLinearized_schauderEstimate_of_overlap
      c hc horient (α := α) (reference := reference) (g := g) (σ := σ) coeff
      hα hα1 (p := p) hp hσpos z₀ hnc L hL hO hpair
  obtain ⟨C, hC, hest⟩ := hass
  exact exists_norm_le_surfaceDirichletResidual_of_readingsSchauderEstimate
    c hc horient (α := α) (reference := reference) (g := g) (σ := σ) coeff
    hσ hσpos hcover root hroot ρ hρ (p := p) hp z₀ hnc L hL hα (C := C) hC hest

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceLinearizedDirichlet_coercive_of_overlap
