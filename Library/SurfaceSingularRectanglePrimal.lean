import SurfaceSingularRectangleData

open Filter Function Set MeasureTheory TopologicalSpace Matrix TauCeti Metric
open scoped Manifold ContDiff ENNReal Topology Gradient BigOperators

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
private abbrev Plane := ℝ × ℝ

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "Vp" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "V₂" => SobolevChartFamily.compatibleSubmodule (p := 2) a two_ne_top

include hc horient in
set_option maxHeartbeats 4600000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- A C¹ rectangle trial supported in a noncritical collar is an actual
admissible variation of the singular graph energy. Its full singular
surface conductivity cost equals the unpartitioned rectangle cost. -/
theorem exists_surfaceConductivityRectangleC1Trial_energy (hp : 1 < p.toReal) (hne₂ : p.toReal ≠ 2)
    (u : Vp) {U : Set M} (v : SurfaceNoncriticalPatch hc horient hpTop u U)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (j : ι) (r : SurfaceBoundaryRectangle (c j))
    (hU : MapsTo ((c j).coordinates.symm ∘ chartProductCoordinates.symm) r.closedPositive U)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ) (hφs : tsupport φ ⊆ r.ambient) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let Q := (a).singularChartDensity hpTop part u
    let f := surfaceRectangleTest (c := c) j φ
    let A := v.coeff g σ j
    ∃ z : V₂,
      (∀ i, W1p.value (z.val i) =ᵐ[(a).chartMeasure i] f ∘ (c i).coordinates.symm) ∧
      (∀ i, ∀ᵐ x ∂(a).chartMeasure i, W1p.gradient (u.val i) x = 0 → W1p.gradient (z.val i) x = 0) ∧
      (∀ i, Integrable (Q z i) ((a).chartMeasure i)) ∧
      (∑ i, ∫ x, Q z i x ∂(a).chartMeasure i) =
        ∫ q, rectangleTrialCovector φ q ⬝ᵥ A (chartProductCoordinates.symm q) *ᵥ rectangleTrialCovector φ q
          ∂halfPlaneMeasure := by
  intro part Q f A
  let d := c j
  let e := chartProductCoordinates
  let ψ := φ ∘ e
  obtain ⟨hf, hs⟩ := surfaceRectangleTest_c1_support_patch hc j r hU φ hφ hφs
  obtain ⟨z, hz, _⟩ := existsUnique_contMDiffOneAtlasSection c hc horient (p := 2) two_ne_top hf
  obtain ⟨hvanish, hI⟩ := contMDiffOneAtlasSection_subquadratic_admissible_of_support
    c hc horient hpTop hf (hs.trans inter_subset_right) v.value v.continuousOn v.ne_zero u v.gradient_ae
    z hz g σ hσ ρ hρ
  refine ⟨z, hz, hvanish, hI, ?_⟩
  have hw (i : ι) : ∀ᵐ q ∂(a).chartMeasure i, 0 ≤ part.weighted i q :=
    Eventually.of_forall fun q => mul_nonneg (ρ.nonneg i _) (hσpos _).le
  have hG (i : ι) : ∀ᵐ q ∂(a).chartMeasure i, (part.metric i q).PosDef := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ChartPlane))
      (c i).domain.isOpen.measurableSet] with q hq
    exact g.posDef i q ((c i).domain_subset_coordinateClosure (hc i) hq)
  have hss := contMDiffOneAtlasSection_gradient_supported_in_chart hc horient two_ne_top j hf
      (hs.trans inter_subset_left) z hz
  let F := (a).rawConductivityCost hpTop part.metric u z
  have hQE : (∫ q, part.original j q * F j q ∂(a).chartMeasure j) =
      ∑ i, ∫ x, Q z i x ∂(a).chartMeasure i :=
    ((a).chartConductivityCost_le_energy hpTop hp hne₂ part u z hw hG hI j).2.2 hss
  have hVal (q : ChartPlane) (hq : q ∈ d.domain) : f (d.coordinates.symm q) = ψ q := by
    change q ∈ (d.domain : Set ChartPlane) at hq
    rw [← d.coordinates_image_source_interior (hc j)] at hq
    obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hq
    have hxs : x ∈ d.coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using d.source_subset hx
    rw [d.coordinates.left_inv hxs]
    exact indicator_of_mem hx _
  have hderiv (q : ChartPlane) (hq : q ∈ d.domain) :
      surfaceChartDifferential f d q = fderiv ℝ ψ q := by
    have heq : f ∘ d.coordinates.symm =ᶠ[𝓝 q] ψ := by
      filter_upwards [d.domain.isOpen.mem_nhds hq] with y hy
      exact hVal y hy
    rw [← d.fderiv_c1_coordinateWeight_eq_surfaceChartDifferential (hc j) hf hq, heq.fderiv_eq]
  let S : Set ChartPlane := e ⁻¹' r.interior
  have hS : S ⊆ ((a).domain j : Set ChartPlane) := r.preimage_interior_subset
  have hφz (q : Plane) (hqH : q ∈ positiveHalfPlane) (hqI : q ∉ r.interior) :
      rectangleTrialCovector φ q = 0 := by
    have hqS : q ∉ tsupport φ := fun h => hqI (by rw [r.interior_eq]; exact ⟨hφs h, hqH⟩)
    simp [rectangleTrialCovector, fderiv_of_notMem_tsupport ℝ hqS]
  let G := fun q : Plane => rectangleTrialCovector φ q ⬝ᵥ A (e.symm q) *ᵥ rectangleTrialCovector φ q
  have heq : (fun q => part.original j q * F j q) =ᵐ[(a).chartMeasure j] G ∘ e := by
    filter_upwards [gradient_contMDiffOneAtlasSection_ae c hc horient two_ne_top hf z hz j,
      v.gradient_ae j, ae_restrict_mem (μ := (volume : Measure ChartPlane)) d.domain.isOpen.measurableSet]
      with q hqz hqu hqd
    have hzread : WithLp.ofLp (W1p.gradient (z.val j) q) = rectangleTrialCovector φ (e q) := by
      rw [hqz]
      change (fun i => surfaceChartDifferential f d q (EuclideanSpace.basisFun (Fin 2) ℝ i)) = _
      rw [hderiv q hqd, rectangleTrialCovector_read (hφ.differentiable one_ne_zero)]
    change σ (d.coordinates.symm q) * (WithLp.ofLp (W1p.gradient (z.val j) q) ⬝ᵥ
      conductivity p.toReal (g.coeff j q) (WithLp.ofLp (W1p.gradient (u.val j) q)) *ᵥ
        WithLp.ofLp (W1p.gradient (z.val j) q)) = G (e q)
    rw [hzread]
    by_cases hqI : e q ∈ r.interior
    · have hh : e q ∈ r.closedPositive :=
        ⟨Ioo_subset_Icc_self hqI.1, Ioo_subset_Icc_self hqI.2⟩
      have hUq := hU hh
      change d.coordinates.symm (e.symm (e q)) ∈ U at hUq
      rw [ContinuousLinearEquiv.symm_apply_apply] at hUq
      rw [hqu hUq]
      dsimp only [G, A, SurfaceNoncriticalPatch.coeff]
      rw [ContinuousLinearEquiv.symm_apply_apply, smul_mulVec, dotProduct_smul, smul_eq_mul]
    · have hzero := hφz (e q) hqd.2 hqI
      simp [G, hzero]
  have hzero : ∀ᵐ q ∂(a).chartMeasure j, q ∉ S → (G ∘ e) q = 0 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ChartPlane)) d.domain.isOpen.measurableSet]
      with q hqd hqS
    simp [G, hφz (e q) hqd.2 hqS]
  have hmp : MeasurePreserving (e : ChartPlane → Plane) (volume.restrict S) (volume.restrict r.interior) :=
    measurePreserving_chartProductCoordinates.restrict_preimage (measurableSet_Ioo.prod measurableSet_Ioo)
  have hHm : halfPlaneMeasure = (volume : Measure Plane).restrict positiveHalfPlane := by
    rw [halfPlaneMeasure, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
    congr 1
    ext q
    simp [positiveHalfPlane]
  have hGI : (∫ q in r.interior, G q) = ∫ q, G q ∂halfPlaneMeasure := by
    have hz : ∀ᵐ q ∂halfPlaneMeasure, q ∉ r.interior → G q = 0 := by
      rw [hHm]
      filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane))
        (measurableSet_lt measurable_const measurable_fst : MeasurableSet positiveHalfPlane)] with q hq hI
      simp [G, hφz q hq hI]
    have h := setIntegral_eq_integral_of_ae_compl_eq_zero hz
    rw [hHm, Measure.restrict_restrict_of_subset (by rw [r.interior_eq]; exact inter_subset_right)] at h
    rw [hHm]
    exact h
  calc
    _ = ∫ q, part.original j q * F j q ∂(a).chartMeasure j := hQE.symm
    _ = ∫ q, (G ∘ e) q ∂(a).chartMeasure j := integral_congr_ae heq
    _ = ∫ q in S, (G ∘ e) q ∂(a).chartMeasure j :=
      (setIntegral_eq_integral_of_ae_compl_eq_zero hzero).symm
    _ = ∫ q in S, (G ∘ e) q := by rw [SobolevChartFamily.chartMeasure, Measure.restrict_restrict_of_subset hS]
    _ = ∫ q in r.interior, G q := hmp.integral_comp e.toHomeomorph.measurableEmbedding G
    _ = _ := hGI

include hc horient in
set_option maxHeartbeats 1400000 in
theorem exists_surfaceSingularRectangleC1Trial_energy (hp : 1 < p.toReal) (hp₂ : p.toReal < 2)
    (u : Vp) {U : Set M} (v : SurfaceNoncriticalPatch hc horient hpTop u U)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (j : ι) (r : SurfaceBoundaryRectangle (c j))
    (hU : MapsTo ((c j).coordinates.symm ∘ chartProductCoordinates.symm) r.closedPositive U)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ) (hφs : tsupport φ ⊆ r.ambient) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let Q := (a).singularChartDensity hpTop part u
    let f := surfaceRectangleTest (c := c) j φ
    let A := v.coeff g σ j
    ∃ z : V₂,
      (∀ i, W1p.value (z.val i) =ᵐ[(a).chartMeasure i] f ∘ (c i).coordinates.symm) ∧
      (∀ i, ∀ᵐ x ∂(a).chartMeasure i, W1p.gradient (u.val i) x = 0 → W1p.gradient (z.val i) x = 0) ∧
      (∀ i, Integrable (Q z i) ((a).chartMeasure i)) ∧
      (∑ i, ∫ x, Q z i x ∂(a).chartMeasure i) =
        ∫ q, rectangleTrialCovector φ q ⬝ᵥ A (chartProductCoordinates.symm q) *ᵥ rectangleTrialCovector φ q
          ∂halfPlaneMeasure :=
  exists_surfaceConductivityRectangleC1Trial_energy hc horient hpTop hp (ne_of_lt hp₂)
    u v g σ hσ hσpos ρ hρ j r hU φ hφ hφs

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceSingularRectangleC1Trial_energy
