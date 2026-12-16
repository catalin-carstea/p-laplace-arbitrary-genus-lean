import SurfaceDevelopingAreaChart

noncomputable section

set_option maxHeartbeats 5100000
set_option synthInstance.maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Filter Set Function MeasureTheory
open scoped ContDiff Manifold ENNReal Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

namespace RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (C : RelativelyCompactSurfaceChart M) (hC : C.chart ∈ atlas (EuclideanHalfSpace 2) M)

local notation "W" => (C.source ∩ (𝓡∂ 2).interior M : Set M)

omit [T2Space M] in
include hC in
private theorem coordinate_chart_domain_inv (q : E) (hq : q ∈ C.domain) :
    C.coordinates.symm q ∈ W ∧ C.coordinates (C.coordinates.symm q) = q := by
  change q ∈ (C.domain : Set E) at hq
  rw [← C.coordinates_image_source_interior hC] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  have hx' : x ∈ C.coordinates.source := by
    simpa only [OpenPartialHomeomorph.extend_source] using C.source_subset hx.1
  rw [C.coordinates.left_inv hx']
  exact ⟨hx, rfl⟩

/-- The interiors of a physical chart and its Euclidean model are
homeomorphic through the actual chart readings. -/
def coordinateInteriorHomeomorph : (C.domain : Set E) ≃ₜ ↥W where
  toFun q := ⟨C.coordinates.symm q, (C.coordinate_chart_domain_inv hC q q.property).1⟩
  invFun x := ⟨C.coordinates x, by
    rw [← C.coordinates_image_source_interior hC]
    exact mem_image_of_mem _ x.property⟩
  left_inv q := Subtype.ext (C.coordinate_chart_domain_inv hC q q.property).2
  right_inv x := by
    apply Subtype.ext
    have hx : x.val ∈ C.coordinates.source := by
      simpa only [OpenPartialHomeomorph.extend_source] using C.source_subset x.property.1
    exact C.coordinates.left_inv hx
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_domRestrict.mp
      (C.continuousOn_coordinateClosure_inverse.mono (C.domain_subset_coordinateClosure hC))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuousOn_iff_continuous_domRestrict.mp
    apply (C.chart.continuousOn_extend (I := 𝓡∂ 2)).mono
    intro x hx
    simpa only [OpenPartialHomeomorph.extend_source] using C.source_subset hx.1

variable [MeasurableSpace M] [BorelSpace M]

include hC in
/-- Within its open domain, the inverse chart is a measurable embedding
into the original sheet of the manifold. -/
theorem measurableEmbedding_coordinateInteriorInverse :
    MeasurableEmbedding (fun q : (C.domain : Set E) => C.coordinates.symm q) := by
  let H := C.coordinateInteriorHomeomorph hC
  have hW : IsOpen W := C.isOpen_source.inter ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))
  have hEmb : MeasurableEmbedding (Subtype.val : ↥W → M) := .subtype_coe hW.measurableSet
  exact hEmb.comp H.measurableEmbedding

include hC in
/-- A measurable set in the Euclidean interior of a chart has a
measurable image on that chart's physical sheet. -/
theorem measurableSet_coordinateInverse_image {Ω : Set E} (hΩ : MeasurableSet Ω)
    (hΩD : Ω ⊆ C.domain) : MeasurableSet (C.coordinates.symm '' Ω) := by
  have heq : C.coordinates.symm '' Ω =
      (fun q : (C.domain : Set E) => C.coordinates.symm q) ''
        ((Subtype.val : ↥(C.domain : Set E) → E) ⁻¹' Ω) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hΩD hq⟩, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, rfl⟩
  rw [heq]
  exact (C.measurableEmbedding_coordinateInteriorInverse hC).measurableSet_image.mpr
    (measurable_subtype_coe hΩ)

end RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
  (hρ : ρ.IsSubordinate (fun i => (c i).source))

def surfaceDevelopingBareChartDensity (j : ι) : E → ℝ≥0∞ := by
  classical
  exact ((c j).domain : Set E).piecewise (fun q => ENNReal.ofReal (surfaceDevelopingAreaDensity κ (c j) q)) 0

omit [Fintype ι] [MeasurableSpace M] [BorelSpace M] in
include hc hκ in
theorem measurable_surfaceDevelopingBareChartDensity (j : ι) :
    Measurable (surfaceDevelopingBareChartDensity c κ j) := by
  classical
  unfold surfaceDevelopingBareChartDensity
  have hC : ContinuousOn (surfaceDevelopingAreaDensity κ (c j)) (c j).coordinateClosure :=
    continuous_abs.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn
      (continuousOn_surfaceDevelopingJacobian κ hκ (c j) (hc j)))
  exact ContinuousOn.measurable_piecewise
    (ENNReal.continuous_ofReal.comp_continuousOn (hC.mono ((c j).domain_subset_coordinateClosure (hc j))))
    continuousOn_const (c j).domain.isOpen.measurableSet

include hc horient hκ hImm hρ in
/-- Restricting the adapted area to one physical chart patch gives the
pushforward of the Euclidean area weighted by its actual chart density. -/
theorem surfaceDevelopingAreaMeasure_restrict_chartImage
    (j : ι) {Ω : Set E} (hΩ : MeasurableSet Ω) (hΩD : Ω ⊆ (c j).domain) :
    (surfaceDevelopingAreaMeasure c κ ρ).restrict ((c j).coordinates.symm '' Ω) =
      Measure.map (c j).coordinates.symm
        (((volume : Measure E).restrict Ω).withDensity (surfaceDevelopingBareChartDensity c κ j)) := by
  classical
  let C := c j
  let J := surfaceDevelopingAreaDensity κ C
  let W := C.coordinates.symm '' Ω
  let dArea := surfaceDevelopingAreaMeasure c κ ρ
  let η := (volume : Measure E).restrict Ω
  let dChart := η.withDensity (surfaceDevelopingBareChartDensity c κ j)
  have hW : MeasurableSet W := C.measurableSet_coordinateInverse_image (hc j) hΩ hΩD
  have hI (q : E) (hq : q ∈ C.domain) :
      C.coordinates.symm q ∈ C.source ∧ C.coordinates (C.coordinates.symm q) = q :=
    let t := C.coordinate_chart_domain_inv (hc j) q hq
    ⟨t.1.1, t.2⟩
  have hWsrc : W ⊆ C.source := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hI q (hΩD hq)).1
  have hJ : ContinuousOn J C.coordinateClosure :=
    continuous_abs.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn
      (continuousOn_surfaceDevelopingJacobian κ hκ C (hc j)))
  have hJint : Integrable J η :=
    (hJ.integrableOn_compact C.isCompact_coordinateClosure).mono_set
      (hΩD.trans (C.domain_subset_coordinateClosure (hc j)))
  have hDense : dChart = η.withDensity (fun q => ENNReal.ofReal (J q)) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) hΩ] with q hq
    exact piecewise_eq_of_mem _ _ _ (hΩD hq)
  let _ : IsFiniteMeasure dChart := hDense.symm ▸ isFiniteMeasure_withDensity_ofReal hJint.2
  let _ : IsFiniteMeasure dArea := isFiniteMeasure_surfaceDevelopingAreaMeasure c hc hκ ρ
  have hMap : AEMeasurable C.coordinates.symm dChart :=
    ((C.continuousOn_coordinateClosure_inverse.mono
      (hΩD.trans (C.domain_subset_coordinateClosure (hc j)))).aemeasurable hΩ).mono_ac
      (withDensity_absolutelyContinuous _ _)
  let _ := Measure.isFiniteMeasure_map dChart C.coordinates.symm
  apply Measure.ext
  intro S hS
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have heq₁ : (dArea.restrict W).real S =
      ∫ x, (S ∩ W).indicator (1 : M → ℝ) x ∂dArea := by
    rw [integral_indicator_one (hS.inter hW)]
    exact congrArg ENNReal.toReal (Measure.restrict_apply hS)
  have heq₂ : (Measure.map C.coordinates.symm dChart).real S =
      ∫ q, S.indicator (1 : M → ℝ) (C.coordinates.symm q) ∂dChart := by
    have hM : Measurable (S.indicator (1 : M → ℝ)) := measurable_const.indicator hS
    have hEq := integral_map hMap hM.aestronglyMeasurable
    exact (integral_indicator_one (μ := Measure.map C.coordinates.symm dChart) hS).symm.trans hEq
  change (dArea.restrict W).real S = (Measure.map C.coordinates.symm dChart).real S
  rw [heq₁, heq₂]
  let χ : M → ℝ := (S ∩ W).indicator (1 : M → ℝ)
  have hχI : Integrable χ dArea := (integrable_const _).indicator (hS.inter hW)
  have hχsupp : support χ ⊆ C.source :=
    (support_indicator_subset (s := S ∩ W) (f := (1 : M → ℝ))).trans
      (inter_subset_right.trans hWsrc)
  rw [integral_surfaceDevelopingAreaMeasure_single_chart c hc horient κ hκ hImm ρ hρ hχI j hχsupp,
    show dChart = ((volume : Measure E).restrict Ω).withDensity
      (surfaceDevelopingBareChartDensity c κ j) from rfl,
    integral_withDensity_eq_integral_toReal_smul (measurable_surfaceDevelopingBareChartDensity c hc κ hκ j)
      (Eventually.of_forall fun q => by
        by_cases hq : q ∈ ((c j).domain : Set E) <;>
          simp [surfaceDevelopingBareChartDensity, Set.piecewise, hq])]
  let g (q : E) := J q * χ (C.coordinates.symm q)
  have hz : ∀ᵐ q ∂((volume : Measure E).restrict C.domain), q ∉ Ω → g q = 0 := by
    filter_upwards [ae_restrict_mem ((c j).domain).isOpen.measurableSet] with q hq hqΩ
    have hnW : C.coordinates.symm q ∉ W := by
      rintro ⟨y, hy, hyq⟩
      have he : y = q := (hI y (hΩD hy)).2.symm.trans ((congrArg C.coordinates hyq).trans (hI q hq).2)
      exact hqΩ (he ▸ hy)
    change J q * (S ∩ W).indicator (1 : M → ℝ) (C.coordinates.symm q) = 0
    have hn : C.coordinates.symm q ∉ S ∩ W := fun h => hnW h.2
    rw [indicator_of_notMem hn, mul_zero]
  change (∫ q in (C.domain : Set E), g q) = _
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hz, Measure.restrict_restrict_of_subset hΩD]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) hΩ] with q hq
  have hqW : C.coordinates.symm q ∈ W := mem_image_of_mem _ hq
  have hn : 0 ≤ J q := abs_nonneg _
  have hDen : (surfaceDevelopingBareChartDensity c κ j q).toReal = J q := by
    rw [surfaceDevelopingBareChartDensity, piecewise_eq_of_mem _ _ _ (hΩD hq),
      ENNReal.toReal_ofReal hn]
  rw [hDen, smul_eq_mul]
  change J q * (S ∩ W).indicator (1 : M → ℝ) (C.coordinates.symm q) =
    J q * S.indicator (1 : M → ℝ) (C.coordinates.symm q)
  by_cases hqS : C.coordinates.symm q ∈ S
  · have hqSW : C.coordinates.symm q ∈ S ∩ W := ⟨hqS, hqW⟩
    rw [indicator_of_mem hqSW, indicator_of_mem hqS]
  · have hqSW : C.coordinates.symm q ∉ S ∩ W := fun h => hqS h.1
    rw [indicator_of_notMem hqSW, indicator_of_notMem hqS]

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDevelopingAreaMeasure_restrict_chartImage
