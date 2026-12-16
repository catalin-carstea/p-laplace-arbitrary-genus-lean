import SurfaceHalfPlanePrimalTransport

open Set Filter MeasureTheory TopologicalSpace Matrix TauCeti
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := (2 : ℝ≥0∞)) a (by simp)

include hc horient in
set_option maxHeartbeats 3300000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The full unpartitioned energy of a chart is integrable and bounded
above by the compatible section's surface density energy. -/
theorem surfaceDensityFlux_chart_energy_le
    (C : SurfaceConductivityDensity c) (g : SurfaceMetricInCharts c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (w : V) (j : ι) :
    let F (i : ι) (x : ChartPlane) :=
      let v := WithLp.ofLp (W1p.gradient (w.val i) x)
      v ⬝ᵥ C.coeff i x *ᵥ v
    Integrable (F j) ((a).chartMeasure j) ∧
    (∫ x, F j x ∂(a).chartMeasure j) ≤ surfaceDensityFlux hc horient C ρ w.val w.val := by
  intro F
  obtain ⟨σ, hσC, hσP, hσcoord⟩ := exists_surfaceDensityWeight hc horient C ρ hρ
  let g' := C.realizingMetric hc horient g
  let part := surfaceWeightedPartition c hc horient g' σ ρ hρ
  let E (i : ι) := SobolevChartFamily.chartEnergyDensity (part.metric i) (w.val i)
  have heq (i : ι) : (fun q => part.original i q * E i q) =ᵐ[(a).chartMeasure i]
      fun q => F i q / 2 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c i).domain.isOpen.measurableSet]
      with q hq
    let v := WithLp.ofLp (W1p.gradient (w.val i) q)
    have hq' := (c i).domain_subset_coordinateClosure (hc i) hq
    change σ ((c i).coordinates.symm q) * (energyDensity (2 : ℝ≥0∞).toReal (g'.coeff i q) v /
      (2 : ℝ≥0∞).toReal) = (v ⬝ᵥ C.coeff i q *ᵥ v) / 2
    rw [← mul_div_assoc, hσcoord i q hq, ← fluxPair_self_eq_energyDensity
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (g'.posDef i q hq') v]
    norm_num only [ENNReal.toReal_ofNat]
    exact congrArg (fun x : ℝ => x / 2) (weighted_fluxPair_two_linearDensityMetric
      (g.posDef i q hq') (C.posDef i q hq') v v)
  have hweighted (i : ι) :
      (fun q => part.weighted i q * E i q) =ᵐ[(a).chartMeasure i]
        fun q => ρ i ((c i).coordinates.symm q) * (F i q / 2) := by
    filter_upwards [heq i] with x hx
    change (ρ i ((c i).coordinates.symm x) * part.original i x) * E i x = _
    rw [mul_assoc, hx]
  have hIF (i : ι) : Integrable (F i) ((a).chartMeasure i) := by
    have hs := integrable_surface_metricFlux_unpartitioned hc horient (p := 2) (by norm_num) (by simp)
      g' σ hσC (fun x => (hσP x).le) w.val w.val i
    apply hs.congr
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c i).domain.isOpen.measurableSet]
      with q hq
    have hq' := (c i).domain_subset_coordinateClosure (hc i) hq
    rw [hσcoord i q hq]
    norm_num only [ENNReal.toReal_ofNat]
    exact weighted_fluxPair_two_linearDensityMetric (g.posDef i q hq') (C.posDef i q hq') _ _
  have hI (i : ι) : Integrable (fun q => part.weighted i q * E i q) ((a).chartMeasure i) := by
    apply Integrable.congr _ (hweighted i).symm
    let ψ := fun q => ρ i ((c i).coordinates.symm q)
    have hψ : ContinuousOn ψ (c i).coordinateClosure :=
      (ρ i).property.continuous.comp_continuousOn (c i).continuousOn_coordinateClosure_inverse
    have hψm : AEStronglyMeasurable ψ ((a).chartMeasure i) :=
      (hψ.mono ((c i).domain_subset_coordinateClosure (hc i))).aestronglyMeasurable
        (c i).domain.isOpen.measurableSet
    exact ((hIF i).div_const 2).bdd_mul hψm (Eventually.of_forall fun q => by
      change ‖ρ i ((c i).coordinates.symm q)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg i _)]
      exact ρ.le_one i _)
  have hnonneg (i : ι) : ∀ᵐ q ∂(a).chartMeasure i, 0 ≤ part.weighted i q * E i q := by
    filter_upwards [hweighted i,
      ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c i).domain.isOpen.measurableSet]
      with q hq hq'
    rw [hq]
    exact mul_nonneg (ρ.nonneg i _) (div_nonneg
      ((C.posDef i q ((c i).domain_subset_coordinateClosure (hc i) hq')).posSemidef.dotProduct_mulVec_nonneg _)
      (by norm_num))
  have hle := ((a).chart_energy_le_sum_weighted (by simp : (2 : ℝ≥0∞) ≠ ⊤) part w.val w.property hI hnonneg j).2
  have hleft : (∫ q, part.original j q * E j q ∂(a).chartMeasure j) =
      (∫ q, F j q ∂(a).chartMeasure j) / 2 :=
    (integral_congr_ae (heq j)).trans (integral_div _ _)
  have hright : (∑ i, ∫ q, part.weighted i q * E i q ∂(a).chartMeasure i) =
      surfaceDensityFlux hc horient C ρ w.val w.val / 2 := by
    unfold surfaceDensityFlux
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_div]
    refine (integral_congr_ae (hweighted i)).trans (integral_congr_ae (Eventually.of_forall fun q => ?_))
    exact (mul_div_assoc _ _ _).symm
  change (∫ q, part.original j q * E j q ∂(a).chartMeasure j) ≤
    (∑ i, ∫ q, part.weighted i q * E i q ∂(a).chartMeasure i) at hle
  rw [hleft, hright] at hle
  exact ⟨hIF j, by linarith⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDensityFlux_chart_energy_le
