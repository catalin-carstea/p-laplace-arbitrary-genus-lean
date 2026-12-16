import SurfaceChartLocalCovector

open Filter Function Set MeasureTheory TopologicalSpace Matrix TauCeti Metric
open scoped Manifold ContDiff ENNReal Topology Gradient InnerProductSpace

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

section

attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop

section

variable [CompactSpace M] [PreconnectedSpace M]

include hc horient hp in
set_option maxHeartbeats 5600000 in
set_option synthInstance.maxHeartbeats 220000 in
/-- A local C¹ representative of each actual Sobolev value suffices
for the sign homotopy. The common tangential derivative is recovered
from equality of the actual surface traces. -/
theorem surfaceBoundaryNoncritical_homotopy_of_symmetricResponses_of_local_c1_values
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g₀ g₁ : SurfaceMetricInCharts c) (σ₀ σ₁ : M → ℝ)
    (hσ₀ : Continuous σ₀) (hσ₁ : Continuous σ₁)
    (hσ₀P : ∀ x, 0 < σ₀ x) (hσ₁P : ∀ x, 0 < σ₁ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u₀ u₁ : V) (hbase : T u₀ = T u₁)
    (hbaseSmooth : T u₀ ∈ smoothSurfaceTraceSubmodule c hc horient hpTop hp)
    (hweak₀ : let part := surfaceWeightedPartition c hc horient g₀ σ₀ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u₀.val w.val = 0)
    (hweak₁ : let part := surfaceWeightedPartition c hc horient g₁ σ₁ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u₁.val w.val = 0)
    (hS : let E₀ := surfaceReducedEnergy hp hpTop c hc horient g₀ σ₀ ρ hρ
      let E₁ := surfaceReducedEnergy hp hpTop c hc horient g₁ σ₁ ρ hρ
      ∀ k ∈ smoothSurfaceTraceSubmodule c hc horient hpTop hp, ∃ Q : ℝ,
        Tendsto (symmetricSecondQuotient E₀ (T u₀) k) (𝓝[≠] 0) (𝓝 Q) ∧
        Tendsto (symmetricSecondQuotient E₁ (T u₀) k) (𝓝[≠] 0) (𝓝 Q))
    (j : ι) (r : SurfaceBoundaryRectangle (c j))
    {W O K : Set NormalPlane} (hW : IsOpen W) (hO : IsOpen O)
    (hK : IsCompact K) (hOK : O ⊆ K) (hKW : K ⊆ W)
    (hOinner : O ⊆ ball (chartToNormalPlane (c j).center.val) ((c j).radius / 2))
    (hRect : chartProductCoordinates ⁻¹' r.closedPositive ⊆ chartToNormalPlane ⁻¹' O)
    {f₀ f₁ : NormalPlane → ℝ} (hf₀ : ContDiffOn ℝ 1 f₀ W) (hf₁ : ContDiffOn ℝ 1 f₁ W)
    (hval₀ : ∀ᵐ q ∂volume.restrict ((c j).domain : Set ChartPlane), chartToNormalPlane q ∈ O →
      W1p.value (u₀.val j) q = f₀ (chartToNormalPlane q))
    (hval₁ : ∀ᵐ q ∂volume.restrict ((c j).domain : Set ChartPlane), chartToNormalPlane q ∈ O →
      W1p.value (u₁.val j) q = f₁ (chartToNormalPlane q))
    (hNC : ∀ y ∈ r.face, WithLp.ofLp (∇ (f₀ ∘ chartToNormalPlane) (chartProductCoordinates.symm (0,y))) ≠ 0) :
    ∀ y ∈ r.face, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • WithLp.ofLp (∇ (f₀ ∘ chartToNormalPlane) (chartProductCoordinates.symm (0,y))) +
        t • WithLp.ofLp (∇ (f₁ ∘ chartToNormalPlane) (chartProductCoordinates.symm (0,y))) ≠ 0 := by
  let v₀ : ChartPlane → Covector := fun q => WithLp.ofLp (∇ (f₀ ∘ chartToNormalPlane) q)
  let v₁ : ChartPlane → Covector := fun q => WithLp.ofLp (∇ (f₁ ∘ chartToNormalPlane) q)
  have hOW := hOK.trans hKW
  obtain ⟨b, hb⟩ := exists_common_boundary_tangential_derivative_of_local_surface_trace hc horient hp hpTop
    u₀ u₁ hbase j hW hO hK hOK hKW hOinner hf₀ hf₁ hval₀ hval₁
  have hFace (y : ℝ) (hy : y ∈ r.face) : WithLp.toLp 2 (0,y) ∈ O := by
    have hy' : (0,y) ∈ r.closedPositive := ⟨⟨le_rfl, r.R_pos.le⟩, Ioo_subset_Icc_self hy⟩
    have hq : chartProductCoordinates.symm (0,y) ∈ chartProductCoordinates ⁻¹' r.closedPositive := by
      simpa only [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hy'
    have hqO := hRect hq
    change chartToNormalPlane (chartProductCoordinates.symm (0,y)) ∈ O at hqO
    rwa [SurfaceBoundaryRectangle.chartProductCoordinates_symm_boundary, chartToNormalPlane_boundary] at hqO
  have hT {f : NormalPlane → ℝ} (hf : ContDiffOn ℝ 1 f W) (y : ℝ) (hy : y ∈ r.face) :
      WithLp.ofLp (∇ (f ∘ chartToNormalPlane) (chartProductCoordinates.symm (0,y))) 1 =
        fderiv ℝ f (WithLp.toLp 2 (0,y)) (WithLp.toLp 2 (0,1)) :=
    normal_chart_covector_tangent_eq ((hf.differentiableOn one_ne_zero).differentiableAt
      (hW.mem_nhds (hOW (hFace y hy))))
  have hG₀ := (c j).ae_chartCovector_eq_of_local_contDiffOn (u₀.val j) hO hOW hf₀ hval₀
  have hG₁ := (c j).ae_chartCovector_eq_of_local_contDiffOn (u₁.val j) hO hOW hf₁ hval₁
  refine surfaceBoundaryNoncritical_homotopy_of_symmetricResponses_local hc horient hp hpTop
    hinner root hroot g₀ g₁ σ₀ σ₁ hσ₀ hσ₁ hσ₀P hσ₁P ρ hρ u₀ u₁
    hbase hbaseSmooth hweak₀ hweak₁ hS j r v₀ v₁ ?_ ?_ ?_ ?_ b ?_ ?_ hNC
  · filter_upwards [hG₀] with q hq hqr
    exact hq (hRect hqr)
  · filter_upwards [hG₁] with q hq hqr
    exact hq (hRect hqr)
  · exact (continuousOn_local_normal_chart_covector hW hf₀).mono (hRect.trans (preimage_mono hOW))
  · exact (continuousOn_local_normal_chart_covector hW hf₁).mono (hRect.trans (preimage_mono hOW))
  · intro y hy
    change HasDerivAt b (WithLp.ofLp (∇ (f₀ ∘ chartToNormalPlane)
      (chartProductCoordinates.symm (0,y))) 1) y
    rw [hT hf₀ y hy]
    exact (hb y (hFace y hy)).1
  · intro y hy
    change HasDerivAt b (WithLp.ofLp (∇ (f₁ ∘ chartToNormalPlane)
      (chartProductCoordinates.symm (0,y))) 1) y
    rw [hT hf₁ y hy]
    exact (hb y (hFace y hy)).2

end

end

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceBoundaryNoncritical_homotopy_of_symmetricResponses_of_local_c1_values
