import SurfaceDevelopingVolume

noncomputable section

open Filter Function Set MeasureTheory Matrix
open scoped ContDiff Manifold Matrix ENNReal Topology BigOperators

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "HS" => (𝓡∂ 2)
local notation "IE" => (𝓘(ℝ, E))

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold HS ∞ M]

/-- The global area comparison uses the same partition and its chart
pushforwards on both sides. Domination of the bare chart densities on their
integration domains is enough. -/
theorem surfaceDevelopingAreaMeasure_le_smul_of_density_le [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (ρ : SmoothPartitionOfUnity ι HS M univ)
    (κ Φ : M → E)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i q, q ∈ (c i).domain →
      surfaceDevelopingAreaDensity Φ (c i) q ≤ C * surfaceDevelopingAreaDensity κ (c i) q) :
    surfaceDevelopingAreaMeasure c Φ ρ ≤
      ENNReal.ofReal C • surfaceDevelopingAreaMeasure c κ ρ := by
  classical
  have hcomp (i : ι) :
      surfaceDevelopingChartMeasure c Φ ρ i ≤
        ENNReal.ofReal C • surfaceDevelopingChartMeasure c κ ρ i := by
    unfold surfaceDevelopingChartMeasure
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) (c i).domain.isOpen.measurableSet]
      with q hq
    simp only [surfaceDevelopingChartDensity, piecewise_eq_of_mem _ _ _ hq,
      Pi.smul_apply, smul_eq_mul, surfaceDevelopingChartWeight]
    rw [← ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h i q hq) (ρ.nonneg i _)
  have hmap (i : ι) :
      Measure.map (c i).coordinates.symm (surfaceDevelopingChartMeasure c Φ ρ i) ≤
        ENNReal.ofReal C • Measure.map (c i).coordinates.symm
          (surfaceDevelopingChartMeasure c κ ρ i) := by
    apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.map_apply_of_aemeasurable
      (aemeasurable_surfaceDevelopingChart_inverse c hc ρ (κ := Φ) i) hs,
      FunLike.coe_smul, Pi.smul_apply, Measure.map_apply_of_aemeasurable
        (aemeasurable_surfaceDevelopingChart_inverse c hc ρ (κ := κ) i) hs]
    exact hcomp i _
  rw [surfaceDevelopingAreaMeasure, surfaceDevelopingAreaMeasure, Finset.smul_sum]
  exact Finset.sum_le_sum fun i _ => hmap i

omit [MeasurableSpace M] [BorelSpace M] in
/-- The exact absolute determinant factor on a chart where the adapted
map reads a local composition with the given developing map. -/
theorem surfaceDevelopingAreaDensity_eq_mul_of_local_comp
    (κ Φ : M → E) (hκ : ContMDiff HS IE ∞ κ) (hΦ : ContMDiff HS IE ∞ Φ)
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) {q : E} (hq : q ∈ c.domain)
    (F : E → E) (hF : DifferentiableAt ℝ F ((κ ∘ c.coordinates.symm) q))
    (hRead : Φ ∘ c.coordinates.symm =ᶠ[𝓝 q] F ∘ (κ ∘ c.coordinates.symm)) :
    surfaceDevelopingAreaDensity Φ c q =
      |(fderiv ℝ F ((κ ∘ c.coordinates.symm) q)).det| *
        surfaceDevelopingAreaDensity κ c q := by
  have hK := DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff
    (fun _ : Unit => c) (fun _ => hc) hκ ()
  have hk : DifferentiableAt ℝ (κ ∘ c.coordinates.symm) q :=
    ((hK.mono (c.domain_subset_coordinateClosure hc) q hq).contDiffAt
      (c.domain.isOpen.mem_nhds hq)).differentiableAt (by simp)
  rw [surfaceDevelopingAreaDensity, surfaceDevelopingAreaDensity,
    surfaceDevelopingJacobian_eq_fderiv Φ hΦ c hc hq,
    surfaceDevelopingJacobian_eq_fderiv κ hκ c hc hq,
    hRead.fderiv_eq, fderiv_comp q hF hk]
  simp only [euclideanJacobian, LinearMap.det_toMatrix, ContinuousLinearMap.det]
  change |LinearMap.det ((fderiv ℝ F ((κ ∘ c.coordinates.symm) q)).toLinearMap ∘ₗ
    (fderiv ℝ (κ ∘ c.coordinates.symm) q).toLinearMap)| = _
  rw [LinearMap.det_comp, abs_mul]

/-- Uniform upper and positive lower local determinant bounds compare
both global developing areas, with area constants equal to the upper
bound and the reciprocal of the lower bound. -/
theorem surfaceDevelopingAreaMeasure_compare_of_local_comp [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (ρ : SmoothPartitionOfUnity ι HS M univ)
    (κ Φ : M → E) (hκ : ContMDiff HS IE ∞ κ) (hΦ : ContMDiff HS IE ∞ Φ)
    {L U : ℝ} (hL : 0 < L) (hU : 0 ≤ U)
    (hLocal : ∀ i q, q ∈ (c i).domain → ∃ F : E → E,
      DifferentiableAt ℝ F ((κ ∘ (c i).coordinates.symm) q) ∧
      (Φ ∘ (c i).coordinates.symm =ᶠ[𝓝 q] F ∘ (κ ∘ (c i).coordinates.symm)) ∧
      L ≤ |(fderiv ℝ F ((κ ∘ (c i).coordinates.symm) q)).det| ∧
      |(fderiv ℝ F ((κ ∘ (c i).coordinates.symm) q)).det| ≤ U) :
    surfaceDevelopingAreaMeasure c Φ ρ ≤ ENNReal.ofReal U • surfaceDevelopingAreaMeasure c κ ρ ∧
    surfaceDevelopingAreaMeasure c κ ρ ≤ ENNReal.ofReal L⁻¹ • surfaceDevelopingAreaMeasure c Φ ρ := by
  have hArea (i : ι) (q : E) (hq : q ∈ (c i).domain) :
      L * surfaceDevelopingAreaDensity κ (c i) q ≤ surfaceDevelopingAreaDensity Φ (c i) q ∧
      surfaceDevelopingAreaDensity Φ (c i) q ≤ U * surfaceDevelopingAreaDensity κ (c i) q := by
    obtain ⟨F, hF, hRead, h₁, h₂⟩ := hLocal i q hq
    rw [surfaceDevelopingAreaDensity_eq_mul_of_local_comp κ Φ hκ hΦ (c i) (hc i) hq F hF hRead]
    exact ⟨mul_le_mul_of_nonneg_right h₁ (abs_nonneg _),
      mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)⟩
  refine ⟨surfaceDevelopingAreaMeasure_le_smul_of_density_le c hc ρ κ Φ hU
    (fun i q hq => (hArea i q hq).2),
    surfaceDevelopingAreaMeasure_le_smul_of_density_le c hc ρ Φ κ (inv_nonneg.mpr hL.le) ?_⟩
  intro i q hq
  calc
    _ = L⁻¹ * (L * surfaceDevelopingAreaDensity κ (c i) q) := by
      rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hArea i q hq).1 (inv_nonneg.mpr hL.le)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.surfaceDevelopingAreaMeasure_le_smul_of_density_le
#print axioms PLaplaceGenus.Wolff.surfaceDevelopingAreaDensity_eq_mul_of_local_comp

#print axioms PLaplaceGenus.Wolff.surfaceDevelopingAreaMeasure_compare_of_local_comp
