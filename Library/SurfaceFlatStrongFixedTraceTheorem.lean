import SurfaceFlatMetricCoefficient
import SurfaceFlatImmersionRank
import SurfaceMetricUniformStrongBranch
import SurfaceMetricSmoothReferenceOperator

noncomputable section

set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Metric MeasureTheory Matrix TauCeti
open scoped NNReal ENNReal ContDiff Manifold Topology BigOperators

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [CompactSpace M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0}

local notation "MetricParam" => surfaceMetricCoefficientSpace c α
local notation "J" => SurfaceJets α c
local notation "D" => SurfaceDirichletJets α c
local notation "Y" => SurfaceHolder c α
local notation "a" => toSobolevChartFamily c hc horient
local notation "U" => SobolevChartFamily.compatibleSubmodule a
local notation "T" => surfaceBoundaryTraceL c hc horient

/-- The compact-exponent perturbation theorem with the affine trace from a
flat developing immersion, using the actual homogeneous Dirichlet operator. -/
theorem exists_surfaceFlatFixedTrace_strongBranch
    (hα : 0 < α) (hα₁ : α < 1) (hcover : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (κ : M → ChartPlane) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ChartPlane) ∞ κ)
    (G₀ : Mat₂) (hG₀ : G₀.PosDef) (b : Covector) (hb : b ≠ 0)
    (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ChartPlane) κ x))
    {I : Set ℝ} (hI : IsCompact I) (hI₁ : I ⊆ Ioi 1) :
    let g₀ := surfaceMetricInCharts_of_injectiveMfderiv c hc horient κ hκ hImm G₀ hG₀
    let ℓ (x : M) := innerSL ℝ (WithLp.toLp 2 b) (κ x)
    ∃ (A₀ : MetricParam) (hA₀ : ∀ i (x : (c i).coordinateClosure),
      (metricCoefficientAtL c α i x A₀.val).PosDef) (z₀ : J) (ε K : ℝ), 0 < ε ∧ 0 < K ∧
      (∀ i (x : (c i).coordinateClosure), metricCoefficientAtL c α i x A₀.val = g₀.coeff i x) ∧
      (∀ i (x : (c i).coordinateClosure), surfaceJetChartValue c z₀ i x = ℓ ((c i).coordinates.symm x)) ∧
      ∀ p ∈ I, ∀ A ∈ ball A₀ ε, ∃ z : J, ‖z - z₀‖ ≤ K * dist A A₀ ∧
        SurfaceMetricStrongFixedTrace c (surfaceMetricOfCoefficientJets c α A₀ hA₀)
          z₀ (lengthSq G₀ b) p A z := by
  intro g₀ ℓ
  have hRank (i : ι) (q : (c i).coordinateClosure) : (surfaceDevelopingJacobian κ (c i) q).det ≠ 0 :=
    surfaceDevelopingJacobian_det_ne_zero_of_injective_mfderiv κ hκ hImm (c i) (hc i) q.2
  have hdet (i : ι) (q : ChartPlane) (hq : q ∈ (c i).domain) :
      (euclideanJacobian (fderiv ℝ (κ ∘ (c i).coordinates.symm) q)).det ≠ 0 := by
    rw [← surfaceDevelopingJacobian_eq_fderiv κ hκ (c i) (hc i) hq]
    exact hRank i ⟨q, (c i).domain_subset_coordinateClosure (hc i) hq⟩
  have hg₀ (i : ι) (q : ChartPlane) (hq : q ∈ (c i).domain) :
      let P := euclideanJacobian (fderiv ℝ (κ ∘ (c i).coordinates.symm) q)
      g₀.coeff i q = Pᵀ * G₀ * P :=
    surfaceMetricInCharts_of_flatImmersion_coeff c hc horient κ hκ G₀ hG₀ hRank i q hq
  obtain ⟨A₀, hA₀read⟩ := exists_surfaceFlatMetricCoefficientJets c hc hα₁.le κ hκ G₀ g₀ hg₀
  have hA₀ (i : ι) (x : (c i).coordinateClosure) : (metricCoefficientAtL c α i x A₀.val).PosDef :=
    hA₀read i x ▸ g₀.posDef i x x.property
  let r := surfaceMetricOfCoefficientJets c α A₀ hA₀
  have hr₀ (i : ι) (x : (c i).coordinateClosure) : r.coeff i x = g₀.coeff i x := hA₀read i x
  have hrg (i : ι) (x : ChartPlane) (hx : x ∈ (c i).domain) :
      let P := euclideanJacobian (fderiv ℝ (κ ∘ (c i).coordinates.symm) x)
      r.coeff i x = Pᵀ * G₀ * P := by
    rw [hr₀ i ⟨x, (c i).domain_subset_coordinateClosure (hc i) hx⟩]
    exact hg₀ i x hx
  have hrS := contDiffOn_flatImmersionMetric_core_infty c hc κ hκ G₀ r hrg
  obtain ⟨z₀, hRead, hLenNC, hZero⟩ :=
    exists_surfaceAffineVoltage_flatJet_unoriented c hc hα₁.le κ hκ G₀ hG₀ b hb r hdet hrg
  have hs : 0 < lengthSq G₀ b := hG₀.inv.dotProduct_mulVec_pos hb
  have hℓ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ℓ :=
    (innerSL ℝ (WithLp.toLp 2 b)).contDiff.contMDiff.comp hκ
  have hnc (i : ι) (x : (c i).coordinateClosure) : surfaceJetCovector c z₀ i x ≠ 0 :=
    (hLenNC i x).2
  have hOnto (p : ℝ) (hp : p ∈ I) :=
    exists_surfaceMetricSmoothReference_dirichletOperator c hc horient hα hα₁ hcover
      root hroot ρ hρ A₀ hA₀ (hI₁ hp) z₀ hnc hℓ hRead hrS
  obtain ⟨ε, K, hε, hK, hbranch⟩ :=
    exists_surfaceUniformMetricStrongFixedTrace_of_surjective c hc horient hα₁.le hcover root hroot ρ hρ
      A₀ hA₀ z₀ (lengthSq G₀ b) hs hnc (fun i x => (hLenNC i x).1) hZero hI hI₁ hOnto
  refine ⟨A₀, hA₀, z₀, ε, K + 1, hε, by linarith, hA₀read, hRead, ?_⟩
  intro p hp A hA
  obtain ⟨z, hz, hDist⟩ := hbranch p hp A hA
  exact ⟨z, hDist.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg), hz⟩

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceFlatFixedTrace_strongBranch
