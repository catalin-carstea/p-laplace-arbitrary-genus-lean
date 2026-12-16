import SurfaceLinearBoundaryResponse
import SurfaceLinearizedMetric
import SurfaceMinimizerCovectorResponse

noncomputable section

open Set Filter MeasureTheory Matrix TopologicalSpace TauCeti
open scoped Manifold ENNReal ContDiff BigOperators

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem one_lt_twoE : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem two_finite : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

local notation "a" => toSobolevChartFamily c hc ho
local notation "V₂" => SobolevChartFamily.compatibleSubmodule (p := 2) a two_finite
local notation "T₂" => surfaceBoundaryTraceL c hc ho one_lt_twoE two_finite
local notation "X₂" => BoundaryTraceSpace (p := 2) c hc

set_option backward.isDefEq.respectTransparency false in
/-- A globally noncritical C¹ representative gives the actual covectors
for the linearized conductivity, including at the physical boundary. -/
def NoncriticalCovectors.ofC1Representative (F : M → ℝ)
    (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 F)
    (hnc : ∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F x ≠ 0) : NoncriticalCovectors c where
  value i := surfaceChartCovector F (c i)
  continuousOn i := surfaceChartCovector_continuousOn_c1 F hF (c i) (hc i)
  ne_zero i q hq := surfaceChartCovector_ne_zero_at (c i) (hc i) F hq (hnc _)
  change_coordinates i j q hq := by
    have hdet : 0 < (((a).transition i j).jacobianMatrix q).det := by
      rw [((a).transition i j).jacobianMatrix_det]
      exact ((a).transition i j).jacobianLower_pos.trans_le (((a).transition i j).jacobian_bound q hq)
    exact surfaceChartCovector_covariant F (c i) (c j) (hc i) (hc j) hq hdet.ne'

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
/-- The diagonal of the canonical linear DN map is the attained minimum
of the actual conductivity energy on the quadratic trace fiber. -/
theorem exists_surfaceDensity_DN_quadraticMinimum [CompactSpace M] [PreconnectedSpace M]
    (C : SurfaceConductivityDensity c) (g : SurfaceMetricInCharts c)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let Q (w : V₂) := surfaceDensityFlux hc ho C ρ w.1 w.1
    ∃ (H : X₂ →L[ℝ] V₂) (Λ : X₂ →L[ℝ] X₂ →L[ℝ] ℝ),
      (∀ k, T₂ (H k) = k) ∧
      (∀ k w, Λ k (T₂ w) = surfaceDensityFlux hc ho C ρ (H k).1 w.1) ∧
      (∀ k l, Λ k l = Λ l k) ∧ Continuous Q ∧
      (∀ k, IsLeast (Q '' {w | T₂ w = k}) (Λ k k)) := by
  intro Q
  obtain ⟨H, Λ, hH, hΛ, hsym, _⟩ :=
    exists_surfaceDensity_linearBoundaryResponse hc ho C g hinner root hroot ρ hρ
  obtain ⟨σ, hσ, hσpos, hσcoord⟩ := exists_surfaceDensityWeight hc ho C ρ hρ
  obtain ⟨B, hB⟩ := exists_surfaceDensityBilinear hc ho C g hσ hσpos hσcoord ρ hρ
  let B₂ : V₂ →L[ℝ] V₂ →L[ℝ] ℝ := B.bilinearComp (V₂).subtypeL (V₂).subtypeL
  have hB₂ (v w : V₂) : B₂ v w = surfaceDensityFlux hc ho C ρ v.1 w.1 := hB v.1 w.1
  have hQ (w : V₂) : Q w = B₂ w w := (hB₂ w w).symm
  have hQc : Continuous Q := by
    simp only [funext hQ]
    exact B₂.continuous.clm_apply continuous_id
  have hQnonneg (w : V₂) : 0 ≤ Q w := by
    unfold Q surfaceDensityFlux
    apply Finset.sum_nonneg
    intro i _
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c i).domain.isOpen.measurableSet]
      with q hq
    exact mul_nonneg (ρ.nonneg i _) ((C.posDef i q
      ((c i).domain_subset_coordinateClosure (hc i) hq)).posSemidef.dotProduct_mulVec_nonneg _)
  refine ⟨H, Λ, hH, hΛ, hsym, hQc, fun k => ?_⟩
  have hval : Q (H k) = Λ k k := by
    change surfaceDensityFlux hc ho C ρ (H k).1 (H k).1 = Λ k k
    rw [← hΛ, hH]
  refine ⟨⟨H k, hH k, hval⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have h0 : T₂ (w - H k) = 0 := by
    rw [map_sub, hH, show T₂ w = k from hw, sub_self]
  have hz : B₂ (H k) (w - H k) = 0 := by rw [hB₂, ← hΛ, h0, map_zero]
  have hs : B₂ (w - H k) (H k) = 0 := by
    rw [hB₂, surfaceDensityFlux_symm hc ho, ← hB₂, hz]
  have hwQ : Q w = Q (H k) + Q (w - H k) := by
    have he : H k + (w - H k) = w := by abel
    have h := hQ (H k + (w - H k))
    simp only [map_add, add_apply, hz, hs, add_zero, zero_add, ← hQ] at h
    rw [he] at h
    exact h
  rw [← hval, hwQ]
  exact le_add_of_nonneg_right (hQnonneg _)

end PLaplaceGenus

#print axioms PLaplaceGenus.NoncriticalCovectors.ofC1Representative
#print axioms PLaplaceGenus.exists_surfaceDensity_DN_quadraticMinimum
