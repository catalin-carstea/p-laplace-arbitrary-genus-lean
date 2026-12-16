import SurfaceResidualGerm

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

private theorem pullbackAnalyticGerm
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : Y → Z → Prop) (Q : Y → Prop) {x₀ : X} {y₀ : Y} {f : X → Y}
    (ha : AnalyticAt ℝ f x₀) (he : f x₀ = y₀)
    (h : ∃ G : Y → Z, AnalyticAt ℝ G y₀ ∧ (∀ᶠ y in 𝓝 y₀, P y (G y)) ∧
      ∀ᶠ y in 𝓝 y₀, Q y) :
    ∃ F : X → Z, AnalyticAt ℝ F x₀ ∧ (∀ᶠ x in 𝓝 x₀, P (f x) (F x)) ∧
      ∀ᶠ x in 𝓝 x₀, Q (f x) := by
  obtain ⟨G, hGa, hP, hQ⟩ := h
  have hft : Tendsto f (𝓝 x₀) (𝓝 y₀) := he ▸ ha.continuousAt
  have hGa' : AnalyticAt ℝ G (f x₀) := he.symm ▸ hGa
  exact ⟨G ∘ f, hGa'.comp ha, hft.eventually hP, hft.eventually hQ⟩

set_option maxHeartbeats 1700000 in
include hc horient coeff hα in
/-- The nonlinear residual pulled back along an affine family of compatible jets. -/
theorem exists_surfaceJetAffine_nonlinearResidual_analytic
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : W →L[ℝ] J)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    {p : ℝ} (hp : 1 < p) (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0) :
    ∃ F : W → SurfaceHolder c α, AnalyticAt ℝ F 0 ∧
      (∀ᶠ w in 𝓝 (0 : W),
        ∀ i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
        (F w).val i x = normalizedChartResidual c reference
          (weightedSurfaceChartFlux c p g σ (surfaceJetCovector c (z₀ + L w))) i x) ∧
      ∃ m : ι → ℝ, (∀ i, 0 < m i) ∧
        ∀ᶠ w in 𝓝 (0 : W), ∀ i (x : (c i).coordinateClosure),
          m i / 2 < lengthSq (g.coeff i x) (surfaceJetCovector c (z₀ + L w) i x) := by
  obtain ⟨F, hFa, hF, m, hm, hpos⟩ :=
    exists_surfaceJets_nonlinearResidual_analytic c hc horient coeff hα hcover hp z₀ hnc
  let P (z : J) (f : SurfaceHolder c α) : Prop :=
    ∀ i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
      f.val i x = normalizedChartResidual c reference
        (weightedSurfaceChartFlux c p g σ (surfaceJetCovector c z)) i x
  let Q (z : J) : Prop :=
    ∀ i (x : (c i).coordinateClosure),
      m i / 2 < lengthSq (g.coeff i x) (surfaceJetCovector c z i x)
  let lifted (w : W) := z₀ + L w
  have hla : AnalyticAt ℝ lifted 0 := analyticAt_const.add (L.analyticAt 0)
  have hl₀ : lifted 0 = z₀ := by simp [lifted]
  obtain ⟨G, hGa, hGP, hGQ⟩ := pullbackAnalyticGerm P Q hla hl₀ ⟨F, hFa, hF, hpos⟩
  exact ⟨G, hGa, hGP, m, hm, hGQ⟩

end PLaplaceGenus.DirichletHolder


#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceJetAffine_nonlinearResidual_analytic
