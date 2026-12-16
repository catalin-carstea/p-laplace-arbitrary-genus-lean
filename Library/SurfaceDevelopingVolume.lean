import SurfaceDevelopingDualSkew

noncomputable section

set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set MeasureTheory Matrix
open scoped NNReal ENNReal ContDiff Manifold Topology BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)

def surfaceDevelopingChartWeight (κ : M → E) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (i : ι) (q : E) : ℝ :=
  ρ i ((c i).coordinates.symm q) * surfaceDevelopingAreaDensity κ (c i) q

def surfaceDevelopingChartDensity (κ : M → E) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (i : ι) : E → ℝ≥0∞ := by
  classical
  exact ((c i).domain : Set E).piecewise (fun q => ENNReal.ofReal (surfaceDevelopingChartWeight c κ ρ i q)) 0

def surfaceDevelopingChartMeasure (κ : M → E) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (i : ι) : Measure E :=
  ((volume : Measure E).restrict (c i).domain).withDensity (surfaceDevelopingChartDensity c κ ρ i)

/-- The actual adapted area measure is assembled by pushing each weighted
chart measure to the original surface, so coinciding developing coordinates
on different sheets never identify surface points. -/
def surfaceDevelopingAreaMeasure [Fintype ι]
    (κ : M → E) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) : Measure M :=
  ∑ i, Measure.map (c i).coordinates.symm (surfaceDevelopingChartMeasure c κ ρ i)

variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
variable {κ : M → E} (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)

omit [MeasurableSpace M] [BorelSpace M] in
include hc hκ in
theorem continuousOn_surfaceDevelopingChartWeight (i : ι) :
    ContinuousOn (surfaceDevelopingChartWeight c κ ρ i) (c i).coordinateClosure :=
  ((ContMDiffMap.contMDiff (ρ i)).continuous.comp_continuousOn
    (c i).continuousOn_coordinateClosure_inverse).mul
      (continuous_abs.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn
        (continuousOn_surfaceDevelopingJacobian κ hκ (c i) (hc i))))

omit [MeasurableSpace M] [BorelSpace M] in
include hc hκ in
theorem measurable_surfaceDevelopingChartDensity (i : ι) :
    Measurable (surfaceDevelopingChartDensity c κ ρ i) := by
  classical
  unfold surfaceDevelopingChartDensity
  exact ContinuousOn.measurable_piecewise
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((continuousOn_surfaceDevelopingChartWeight c hc hκ ρ i).mono ((c i).domain_subset_coordinateClosure (hc i))))
    continuousOn_const (c i).domain.isOpen.measurableSet

include hc in
theorem aemeasurable_surfaceDevelopingChart_inverse (i : ι) :
    AEMeasurable (c i).coordinates.symm (surfaceDevelopingChartMeasure c κ ρ i) := by
  have hC := (c i).continuousOn_coordinateClosure_inverse.mono ((c i).domain_subset_coordinateClosure (hc i))
  exact (hC.aemeasurable (c i).domain.isOpen.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)

omit [MeasurableSpace M] [BorelSpace M] in
include hc hκ in
theorem isFiniteMeasure_surfaceDevelopingChartMeasure (i : ι) :
    IsFiniteMeasure (surfaceDevelopingChartMeasure c κ ρ i) := by
  classical
  let D : Set E := (c i).domain
  let μ := (volume : Measure E).restrict D
  have hW := continuousOn_surfaceDevelopingChartWeight c hc hκ ρ i
  have hsub : D ⊆ (c i).coordinateClosure := (c i).domain_subset_coordinateClosure (hc i)
  have hK := (c i).isCompact_coordinateClosure
  have hfi : Integrable (surfaceDevelopingChartWeight c κ ρ i) μ :=
    hW.integrableOn_of_subset_isCompact hK (c i).domain.isOpen.measurableSet hsub
      ((measure_mono hsub).trans_lt hK.measure_lt_top).ne
  have he : surfaceDevelopingChartMeasure c κ ρ i =
      μ.withDensity (fun q => ENNReal.ofReal (surfaceDevelopingChartWeight c κ ρ i q)) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) (c i).domain.isOpen.measurableSet]
      with q hq
    exact piecewise_eq_of_mem _ _ _ hq
  exact he ▸ isFiniteMeasure_withDensity_ofReal hfi.2

omit [BorelSpace M] in
include hc hκ in
theorem isFiniteMeasure_surfaceDevelopingAreaMeasure [Fintype ι] :
    IsFiniteMeasure (surfaceDevelopingAreaMeasure c κ ρ) := by
  classical
  have hμ (i : ι) : IsFiniteMeasure
      (Measure.map (c i).coordinates.symm (surfaceDevelopingChartMeasure c κ ρ i)) := by
    let _ := isFiniteMeasure_surfaceDevelopingChartMeasure c hc hκ ρ i
    exact Measure.isFiniteMeasure_map _ _
  refine ⟨?_⟩
  rw [surfaceDevelopingAreaMeasure]
  simp only [sum_apply]
  exact ENNReal.sum_lt_top.2 fun i _ => (hμ i).measure_univ_lt_top

include hc hκ in
theorem integral_surfaceDevelopingAreaMeasure [CompactSpace M] [Fintype ι]
    {u : M → ℝ} (hu : Continuous u) :
    (∫ x, u x ∂surfaceDevelopingAreaMeasure c κ ρ) =
      ∑ i, ∫ q in ((c i).domain : Set E),
        surfaceDevelopingChartWeight c κ ρ i q * u ((c i).coordinates.symm q) := by
  classical
  unfold surfaceDevelopingAreaMeasure
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_map (aemeasurable_surfaceDevelopingChart_inverse c hc ρ i)
      hu.aestronglyMeasurable, surfaceDevelopingChartMeasure,
      integral_withDensity_eq_integral_toReal_smul (measurable_surfaceDevelopingChartDensity c hc hκ ρ i)
        (Eventually.of_forall (fun q => by
          by_cases hq : q ∈ ((c i).domain : Set E) <;>
            simp [surfaceDevelopingChartDensity, Set.piecewise, hq]))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) (c i).domain.isOpen.measurableSet]
      with q hq
    have hw : 0 ≤ surfaceDevelopingChartWeight c κ ρ i q := mul_nonneg (ρ.nonneg i _) (abs_nonneg _)
    rw [surfaceDevelopingChartDensity, piecewise_eq_of_mem _ _ _ hq, ENNReal.toReal_ofReal hw, smul_eq_mul]
  · intro i _
    let _ := isFiniteMeasure_surfaceDevelopingChartMeasure c hc hκ ρ i
    let _ := Measure.isFiniteMeasure_map (surfaceDevelopingChartMeasure c κ ρ i) (c i).coordinates.symm
    exact hu.integrable_of_hasCompactSupport (by exact isClosed_tsupport u |>.isCompact)

include hc hκ in
/-- Adapted area is positive on every open set meeting the surface interior. -/
theorem surfaceDevelopingAreaMeasure_pos_of_open_interior [Fintype ι]
    (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {U : Set M} (hU : IsOpen U) (hUit : (U ∩ (𝓡∂ 2).interior M).Nonempty) :
    0 < surfaceDevelopingAreaMeasure c κ ρ U := by
  classical
  obtain ⟨x, hxU, hxI⟩ := hUit
  obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ x)
  have hxS : x ∈ (c i).source := hρ i (subset_tsupport _ hi.ne')
  have hSrc : x ∈ (c i).coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hxS
  let q := (c i).coordinates x
  have hq : q ∈ ((c i).domain : Set E) := by
    rw [← (c i).coordinates_image_source_interior (hc i)]
    exact ⟨x, ⟨hxS, hxI⟩, rfl⟩
  have hwq : 0 < surfaceDevelopingChartWeight c κ ρ i q := by
    unfold surfaceDevelopingChartWeight surfaceDevelopingAreaDensity
    rw [(c i).coordinates.left_inv hSrc]
    exact mul_pos hi (abs_pos.mpr (surfaceDevelopingJacobian_det_ne_zero_of_injective_mfderiv
      κ hκ hImm (c i) (hc i) ((c i).domain_subset_coordinateClosure (hc i) hq)))
  let D : Set E := (c i).domain
  let W₁ := D ∩ (c i).coordinates.symm ⁻¹' U
  let W₂ := D ∩ surfaceDevelopingChartWeight c κ ρ i ⁻¹' Ioi 0
  let W := W₁ ∩ W₂
  have hSub : D ⊆ (c i).coordinateClosure := (c i).domain_subset_coordinateClosure (hc i)
  have hW₁ : IsOpen W₁ :=
    ((c i).continuousOn_coordinateClosure_inverse.mono hSub).isOpen_inter_preimage (c i).domain.isOpen hU
  have hW₂ : IsOpen W₂ :=
    ((continuousOn_surfaceDevelopingChartWeight c hc hκ ρ i).mono hSub).isOpen_inter_preimage
      (c i).domain.isOpen isOpen_Ioi
  have hW := hW₁.inter hW₂
  have hqU : q ∈ (c i).coordinates.symm ⁻¹' U := by
    change (c i).coordinates.symm ((c i).coordinates x) ∈ U
    rwa [(c i).coordinates.left_inv hSrc]
  have hqW : q ∈ W := ⟨⟨hq, hqU⟩, hq, hwq⟩
  have hWD : W ⊆ D := fun _ hy => hy.1.1
  have hWs : W ⊆ support (surfaceDevelopingChartDensity c κ ρ i) := by
    intro y hy
    change surfaceDevelopingChartDensity c κ ρ i y ≠ 0
    rw [surfaceDevelopingChartDensity, piecewise_eq_of_mem _ _ _ (hWD hy)]
    exact (ENNReal.ofReal_pos.mpr hy.2.2).ne'
  have hμW : 0 < surfaceDevelopingChartMeasure c κ ρ i W := by
    rw [surfaceDevelopingChartMeasure, withDensity_apply _ hW.measurableSet,
      lintegral_pos_iff_support (measurable_surfaceDevelopingChartDensity c hc hκ ρ i)]
    refine (hW.measure_pos (volume : Measure E) ⟨q, hqW⟩).trans_le ?_
    have hEq : ((volume : Measure E).restrict D).restrict W W = volume W := by
      rw [Measure.restrict_apply_self, Measure.restrict_apply hW.measurableSet, inter_eq_left.2 hWD]
    exact hEq ▸ measure_mono hWs
  have hMap : 0 < Measure.map (c i).coordinates.symm (surfaceDevelopingChartMeasure c κ ρ i) U := by
    rw [Measure.map_apply_of_aemeasurable (aemeasurable_surfaceDevelopingChart_inverse c hc ρ i) hU.measurableSet]
    exact hμW.trans_le (measure_mono (fun _ hy => hy.1.2))
  unfold surfaceDevelopingAreaMeasure
  simp only [sum_apply]
  let mass (j : ι) := Measure.map (c j).coordinates.symm (surfaceDevelopingChartMeasure c κ ρ j) U
  have hmass : mass i ≤ ∑ j, mass j :=
    Finset.single_le_sum (f := mass) (fun _ _ => bot_le) (Finset.mem_univ i)
  exact hMap.trans_le hmass

end PLaplaceGenus

#print axioms PLaplaceGenus.integral_surfaceDevelopingAreaMeasure
#print axioms PLaplaceGenus.surfaceDevelopingAreaMeasure_pos_of_open_interior
