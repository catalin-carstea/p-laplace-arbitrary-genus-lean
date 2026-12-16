import SurfaceEnergyData
import AtlasVariation
import MetricSupport.EnergyVariation

open MeasureTheory TauCeti TopologicalSpace Matrix Set
open scoped ENNReal Manifold ContDiff BigOperators

namespace PLaplaceGenus
namespace SobolevChartFamily

variable {ι : Type*} (atlas : SobolevChartFamily ι)
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

set_option maxHeartbeats 1000000 in
/-- The weighted flux integral can be evaluated in either coordinate system of
an overlap using the full chart gradients. -/
theorem compatible_metricFlux_overlap (hp_top : p ≠ ⊤) (hp : 1 < p.toReal)
    (u w : atlas.compatibleSubmodule hp_top)
    (i j : ι) (G G' : ChartPlane → Mat₂) (σ σ' : ChartPlane → ℝ)
    (hGpos : ∀ᵐ x ∂volume.restrict (atlas.overlapSource i j : Set ChartPlane),
      (G x).PosDef)
    (hG : ∀ᵐ x ∂volume.restrict (atlas.overlapSource i j : Set ChartPlane),
      G' ((atlas.transition i j).toFun x) =
        ((atlas.transition i j).jacobianMatrix x)⁻¹ᵀ * G x *
          ((atlas.transition i j).jacobianMatrix x)⁻¹)
    (hσ : ∀ᵐ x ∂volume.restrict (atlas.overlapSource i j : Set ChartPlane),
      σ' ((atlas.transition i j).toFun x) = σ x) :
    (∫ y in (atlas.overlapTarget i j : Set ChartPlane), σ' y * fluxPair p.toReal (G' y)
      (WithLp.ofLp (W1p.gradient (u.val j) y)) (WithLp.ofLp (W1p.gradient (w.val j) y))) =
    ∫ x in (atlas.overlapSource i j : Set ChartPlane), σ x * fluxPair p.toReal (G x)
      (WithLp.ofLp (W1p.gradient (u.val i) x)) (WithLp.ofLp (W1p.gradient (w.val i) x)) := by
  have hu := (atlas.mem_compatibleSubmodule hp_top u.val).1 u.property i j
  have hw := (atlas.mem_compatibleSubmodule hp_top w.val).1 w.property i j
  have h := (atlas.transition i j).flux_overlap hp_top hp
    (W1p.restrictL (atlas.target_le i j) (u.val j))
    (W1p.restrictL (atlas.target_le i j) (w.val j)) G G' σ σ' hGpos hG hσ
  rw [← hu, ← hw] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards [W1p.gradient_restrictL_ae (atlas.target_le i j) (u.val j),
      W1p.gradient_restrictL_ae (atlas.target_le i j) (w.val j)] with y huy hwy
    rw [huy, hwy]
  · apply integral_congr_ae
    filter_upwards [W1p.gradient_restrictL_ae (atlas.source_le i j) (u.val i),
      W1p.gradient_restrictL_ae (atlas.source_le i j) (w.val i)] with x hux hwx
    rw [hux, hwx]

end SobolevChartFamily
end PLaplaceGenus

#print axioms PLaplaceGenus.SobolevChartFamily.compatible_metricFlux_overlap

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)

set_option maxHeartbeats 1650000 in
private theorem split_surface_metricFlux
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (ρ θ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hθ : θ.IsSubordinate (fun i => (c i).source))
    (u w : (toSobolevChartFamily c hc horient).Sections (p := p)) :
    let a := toSobolevChartFamily c hc horient
    let F (i : ι) (q : ChartPlane) := fluxPair p.toReal (g.coeff i q)
      (WithLp.ofLp (W1p.gradient (u i) q)) (WithLp.ofLp (W1p.gradient (w i) q))
    let weight (i : ι) (q : ChartPlane) := ρ i ((c i).coordinates.symm q) * σ ((c i).coordinates.symm q)
    (∀ i, Integrable (fun q => weight i q * F i q) (a.chartMeasure i)) →
    a.metricFluxIntegral g.coeff weight u w =
      ∑ i, ∑ j, ∫ q in (a.overlapSource i j : Set ChartPlane),
        (θ j ((c i).coordinates.symm q) * weight i q) * F i q := by
  intro a F weight hint
  unfold SobolevChartFamily.metricFluxIntegral
  apply Finset.sum_congr rfl
  intro i _
  let χ (j : ι) (q : ChartPlane) := θ j ((c i).coordinates.symm q) * weight i q
  have hsum : ∀ᵐ q ∂a.chartMeasure i,
      ∑ j, (a.overlapSource i j : Set ChartPlane).indicator (χ j) q = weight i q := by
    filter_upwards [ae_restrict_mem (c i).domain.isOpen.measurableSet] with q hq
    exact surfaceChart_partition_sum (M := M) (ι := ι) c hc θ hθ (fun x => ρ i x * σ x) i hq
  have hχInt (j : ι) :
      IntegrableOn (fun q => χ j q * F i q) (a.overlapSource i j : Set ChartPlane) := by
    have hθc : ContinuousOn (fun q => θ j ((c i).coordinates.symm q)) (c i).coordinateClosure :=
      (θ j).property.continuous.comp_continuousOn (c i).continuousOn_coordinateClosure_inverse
    have hsub : (a.overlapSource i j : Set ChartPlane) ⊆ (c i).coordinateClosure :=
      fun _ hq => (c i).domain_subset_coordinateClosure (hc i) (a.source_le i j hq)
    have hθm : AEStronglyMeasurable (fun q => θ j ((c i).coordinates.symm q))
        (volume.restrict (a.overlapSource i j : Set ChartPlane)) :=
      (hθc.mono hsub).aestronglyMeasurable (a.overlapSource i j).isOpen.measurableSet
    have hbound : ∀ᵐ q ∂volume.restrict (a.overlapSource i j : Set ChartPlane),
        ‖θ j ((c i).coordinates.symm q)‖ ≤ (1 : ℝ) :=
      Filter.Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (θ.nonneg j _)]
        exact θ.le_one j _
    have hI := (hint i).mono_measure (Measure.restrict_mono_set volume (a.source_le i j))
    simpa only [IntegrableOn, χ, mul_assoc] using hI.bdd_mul hθm hbound
  exact (integral_finite_partition volume (a.domain i : Set ChartPlane)
    (fun j => (a.overlapSource i j : Set ChartPlane)) χ (F i) (weight i)
    (fun j => (a.overlapSource i j).isOpen.measurableSet) (fun j => a.source_le i j) hsum hχInt).2

set_option maxHeartbeats 2300000 in
/-- For compatible sections, two subordinate partitions yield the same
integrated metric flux whenever the weighted chart fluxes are integrable. -/
theorem surface_metricFlux_partition_independent (hpTop : p ≠ ⊤) (hpR : 1 < p.toReal)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (ρ θ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (hθ : θ.IsSubordinate (fun i => (c i).source))
    (u w : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) :
    let a := toSobolevChartFamily c hc horient
    let F (i : ι) (q : ChartPlane) := fluxPair p.toReal (g.coeff i q)
      (WithLp.ofLp (W1p.gradient (u.1 i) q)) (WithLp.ofLp (W1p.gradient (w.1 i) q))
    let wr (i : ι) (q : ChartPlane) := ρ i ((c i).coordinates.symm q) * σ ((c i).coordinates.symm q)
    let wt (i : ι) (q : ChartPlane) := θ i ((c i).coordinates.symm q) * σ ((c i).coordinates.symm q)
    (∀ i, Integrable (fun q => wr i q * F i q) (a.chartMeasure i)) →
    (∀ i, Integrable (fun q => wt i q * F i q) (a.chartMeasure i)) →
    a.metricFluxIntegral g.coeff wr u.1 w.1 = a.metricFluxIntegral g.coeff wt u.1 w.1 := by
  intro a F wr wt hIr hIt
  have hleft := split_surface_metricFlux c hc horient g σ ρ θ hθ u.1 w.1 hIr
  have hright := split_surface_metricFlux c hc horient g σ θ ρ hρ u.1 w.1 hIt
  rw [hleft, hright, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  let s (q : ChartPlane) := θ j ((c i).coordinates.symm q) * wr i q
  let t (q : ChartPlane) := ρ i ((c j).coordinates.symm q) * wt j q
  have hpos : ∀ᵐ q ∂volume.restrict (a.overlapSource i j : Set ChartPlane), (g.coeff i q).PosDef := by
    filter_upwards [ae_restrict_mem (a.overlapSource i j).isOpen.measurableSet] with q hq
    exact g.posDef i q ((c i).domain_subset_coordinateClosure (hc i) (a.source_le i j hq))
  have hcov : ∀ᵐ q ∂volume.restrict (a.overlapSource i j : Set ChartPlane),
      g.coeff j ((a.transition i j).toFun q) =
        ((a.transition i j).jacobianMatrix q)⁻¹ᵀ * g.coeff i q * ((a.transition i j).jacobianMatrix q)⁻¹ := by
    filter_upwards [ae_restrict_mem (a.overlapSource i j).isOpen.measurableSet] with q hq
    exact g.change_coordinates i j q hq
  have hwt : ∀ᵐ q ∂volume.restrict (a.overlapSource i j : Set ChartPlane),
      t ((a.transition i j).toFun q) = s q := by
    filter_upwards [ae_restrict_mem (a.overlapSource i j).isOpen.measurableSet] with q hq
    change ρ i ((c j).coordinates.symm ((c i).coordinateChange (c j) q)) *
      (θ j ((c j).coordinates.symm ((c i).coordinateChange (c j) q)) *
        σ ((c j).coordinates.symm ((c i).coordinateChange (c j) q))) =
      θ j ((c i).coordinates.symm q) * (ρ i ((c i).coordinates.symm q) * σ ((c i).coordinates.symm q))
    rw [symm_coordinateChange_eq hq]
    ring
  exact (a.compatible_metricFlux_overlap hpTop hpR u w i j (g.coeff i) (g.coeff j) s t hpos hcov hwt).symm

set_option maxHeartbeats 2000000 in
/-- The weighted Dirichlet energy is independent of the subordinate
partition whenever the diagonal metric flux densities are integrable. -/
theorem surface_energy_partition_independent (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (ρ θ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (hθ : θ.IsSubordinate (fun i => (c i).source))
    (u : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) :
    let a := toSobolevChartFamily c hc horient
    let F (i : ι) (q : ChartPlane) := fluxPair p.toReal (g.coeff i q)
      (WithLp.ofLp (W1p.gradient (u.1 i) q)) (WithLp.ofLp (W1p.gradient (u.1 i) q))
    let weight (φ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (i : ι) (q : ChartPlane) :=
      φ i ((c i).coordinates.symm q) * σ ((c i).coordinates.symm q)
    let E (φ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) :=
      ∑ i, ∫ q in (a.domain i : Set ChartPlane),
        weight φ i q * SobolevChartFamily.chartEnergyDensity (g.coeff i) (u.1 i) q
    (∀ i, Integrable (fun q => weight ρ i q * F i q) (a.chartMeasure i)) →
    (∀ i, Integrable (fun q => weight θ i q * F i q) (a.chartMeasure i)) →
    E ρ = E θ := by
  intro a F weight E hIr hIt
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hpTop
  have hpR : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hpTop hp
  have heq (φ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) :
      E φ = a.metricFluxIntegral g.coeff (weight φ) u.1 u.1 / p.toReal := by
    unfold SobolevChartFamily.metricFluxIntegral
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (a.domain i).isOpen.measurableSet] with q hq
    have hg := g.posDef i q ((c i).domain_subset_coordinateClosure (hc i) hq)
    change weight φ i q * SobolevChartFamily.chartEnergyDensity (g.coeff i) (u.1 i) q =
      weight φ i q * F i q / p.toReal
    rw [show F i q = energyDensity p.toReal (g.coeff i q)
      (WithLp.ofLp (W1p.gradient (u.1 i) q)) from fluxPair_self_eq_energyDensity hp0 hg _]
    exact (mul_div_assoc _ _ _).symm
  rw [heq ρ, heq θ, surface_metricFlux_partition_independent c hc horient hpTop hpR g σ
    ρ θ hρ hθ u u hIr hIt]

set_option maxHeartbeats 1000000 in
/-- The weighted flux density of arbitrary Sobolev sections is integrable in
each chart for a continuous, nonnegative surface weight. -/
theorem integrable_surface_metricFlux (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσnonneg : ∀ x, 0 ≤ σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u w : (toSobolevChartFamily c hc horient).Sections (p := p)) (i : ι) :
    let a := toSobolevChartFamily c hc horient
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    Integrable (fun q => part.weighted i q * fluxPair p.toReal (part.metric i q)
      (WithLp.ofLp (W1p.gradient (u i) q)) (WithLp.ofLp (W1p.gradient (w i) q))) (a.chartMeasure i) := by
  intro a part
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hpTop
  obtain ⟨fields, hG, hw, hF⟩ :=
    exists_surfaceGradientFields_ae c hc horient p.toReal hp0 g σ hσ hσnonneg ρ hρ
  exact a.integrable_metricFlux hp hpTop fields part.metric part.weighted hG hw hF u w i

set_option maxHeartbeats 1000000 in
/-- For a continuous, nonnegative surface weight, compatible sections give
the same integrated metric flux in any subordinate partition. -/
theorem surface_metricFlux_partition_independent_of_continuous (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσnonneg : ∀ x, 0 ≤ σ x)
    (ρ θ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (hθ : θ.IsSubordinate (fun i => (c i).source))
    (u w : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) :
    let a := toSobolevChartFamily c hc horient
    let partρ := surfaceWeightedPartition c hc horient g σ ρ hρ
    let partθ := surfaceWeightedPartition c hc horient g σ θ hθ
    a.metricFluxIntegral partρ.metric partρ.weighted u.1 w.1 =
      a.metricFluxIntegral partθ.metric partθ.weighted u.1 w.1 := by
  intro a partρ partθ
  have hpR : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hpTop hp
  exact surface_metricFlux_partition_independent c hc horient hpTop hpR g σ ρ θ hρ hθ u w
    (integrable_surface_metricFlux c hc horient hp hpTop g σ hσ hσnonneg ρ hρ u.1 w.1)
    (integrable_surface_metricFlux c hc horient hp hpTop g σ hσ hσnonneg θ hθ u.1 w.1)

set_option maxHeartbeats 1000000 in
/-- For a continuous, nonnegative surface weight, the weighted Dirichlet
energy of a compatible section is independent of the subordinate partition. -/
theorem surface_energy_partition_independent_of_continuous (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσnonneg : ∀ x, 0 ≤ σ x)
    (ρ θ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (hθ : θ.IsSubordinate (fun i => (c i).source))
    (u : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) :
    let a := toSobolevChartFamily c hc horient
    let E (part : a.WeightedPartition) := ∑ i, ∫ q in (a.domain i : Set ChartPlane),
      part.weighted i q * SobolevChartFamily.chartEnergyDensity (part.metric i) (u.1 i) q
    E (surfaceWeightedPartition c hc horient g σ ρ hρ) =
      E (surfaceWeightedPartition c hc horient g σ θ hθ) := by
  intro a E
  exact surface_energy_partition_independent c hc horient hp hpTop g σ ρ θ hρ hθ u
    (integrable_surface_metricFlux c hc horient hp hpTop g σ hσ hσnonneg ρ hρ u.1 u.1)
    (integrable_surface_metricFlux c hc horient hp hpTop g σ hσ hσnonneg θ hθ u.1 u.1)

end PLaplaceGenus

#print axioms PLaplaceGenus.surface_metricFlux_partition_independent

#print axioms PLaplaceGenus.surface_energy_partition_independent

#print axioms PLaplaceGenus.integrable_surface_metricFlux
#print axioms PLaplaceGenus.surface_metricFlux_partition_independent_of_continuous
#print axioms PLaplaceGenus.surface_energy_partition_independent_of_continuous
