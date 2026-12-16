import GaussianLocalizationSurfaceDisk
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Fiber disks: change of variables against the bulk measure

For a disk map `φ : ℂ → M` (injective on an open set `B`, values in `M°`) and, for each surface
chart `k`, a map `G k : ℂ → ℂ` agreeing with `chartComplexIso ∘ xₖ ∘ φ` where `φ ∈ sourceₖ`, with
real derivative `G' k w`, the bulk measure `μ = ∑ₖ (xₖ⁻¹)_* (ρₖ √det gₖ dq|domainₖ)` pulled back
along `φ` has the density

  `J w = ∑ₖ ρₖ(φ w) √det gₖ(xₖ(φ w)) |det G'ₖ(w)|`

(`ρ` subordinate to the chart sources).

* `pushDensity_image_inter` : the per-chart identity on measurable sets.
* `bulkMeasure_image_inter` : the identity for `μ`.
* `setIntegral_image_bulkMeasure` : `∫_{φ(B)} h dμ = ∫_B J • h ∘ φ` for **every** `h`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

/-- The chart density of the pulled-back bulk measure. -/
def fiberChartJac (g : SurfaceMetricInCharts c) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (φ : ℂ → M) (G' : ι → ℂ → ℂ →L[ℝ] ℂ) (k : ι) (w : ℂ) : ℝ :=
  ρ k (φ w) * refDensity g k ((c k).coordinates (φ w)) * |(G' k w).det|

/-- The density of the pulled-back bulk measure. -/
def fiberJac (g : SurfaceMetricInCharts c) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (φ : ℂ → M) (G' : ι → ℂ → ℂ →L[ℝ] ℂ) (w : ℂ) : ℝ :=
  ∑ k, fiberChartJac g ρ φ G' k w

theorem fiberChartJac_nonneg (g : SurfaceMetricInCharts c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (φ : ℂ → M) (G' : ι → ℂ → ℂ →L[ℝ] ℂ)
    (k : ι) (w : ℂ) : 0 ≤ fiberChartJac g ρ φ G' k w :=
  mul_nonneg (mul_nonneg (ρ.nonneg k _) (Real.sqrt_nonneg _)) (abs_nonneg _)

theorem fiberJac_nonneg (g : SurfaceMetricInCharts c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (φ : ℂ → M) (G' : ι → ℂ → ℂ →L[ℝ] ℂ)
    (w : ℂ) : 0 ≤ fiberJac g ρ φ G' w :=
  Finset.sum_nonneg fun k _ => fiberChartJac_nonneg g ρ φ G' k w

theorem coordinates_left_inv' (d : RelativelyCompactSurfaceChart M) {x : M} (hx : x ∈ d.source) :
    d.coordinates.symm (d.coordinates x) = x :=
  d.coordinates.left_inv (by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using d.source_subset hx)

/-- The chart preimage of `φ(B) ∩ A`, read in `ℂ`, is the image of the corresponding parameter
set under `G k`. -/
theorem preimage_chartComplexIso_symm_eq (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {φ : ℂ → M} {B : Set ℂ} (hint : MapsTo φ B ((𝓡∂ 2).interior M)) {G : ι → ℂ → ℂ}
    (hG : ∀ k, ∀ w ∈ B, φ w ∈ (c k).source → G k w = chartComplexIso ((c k).coordinates (φ w)))
    (k : ι) {A : Set M} :
    chartComplexIso.symm ⁻¹' ((c k).coordinates.symm ⁻¹' (φ '' B ∩ A) ∩
      ((c k).domain : Set ChartPlane)) = G k '' ((B ∩ φ ⁻¹' A) ∩ φ ⁻¹' (c k).source) := by
  ext z
  constructor
  · rintro ⟨⟨⟨w, hwB, hwz⟩, hzA⟩, hzD⟩
    have hzD' : chartComplexIso.symm z ∈ (c k).coordinates '' ((c k).source ∩ (𝓡∂ 2).interior M) := by
      rw [(c k).coordinates_image_source_interior (hc k)]; exact hzD
    obtain ⟨m, hm, hmz⟩ := hzD'
    have hmm : (c k).coordinates.symm (chartComplexIso.symm z) = m := by
      rw [← hmz]; exact coordinates_left_inv' (c k) hm.1
    rw [hmm] at hwz hzA
    subst hwz
    refine ⟨w, ⟨⟨hwB, hzA⟩, hm.1⟩, ?_⟩
    rw [hG k w hwB hm.1, hmz, LinearIsometryEquiv.apply_symm_apply]
  · rintro ⟨w, ⟨⟨hwB, hwA⟩, hws⟩, hwz⟩
    have hz : chartComplexIso.symm z = (c k).coordinates (φ w) := by
      rw [← hwz, hG k w hwB hws, LinearIsometryEquiv.symm_apply_apply]
    have hx : (c k).coordinates.symm (chartComplexIso.symm z) = φ w := by
      rw [hz, coordinates_left_inv' (c k) hws]
    have hD : chartComplexIso.symm z ∈ ((c k).domain : Set ChartPlane) := by
      rw [hz]; exact sr_coordinates_mem_domain (hc k) hws (hint hwB)
    have h1 : (c k).coordinates.symm (chartComplexIso.symm z) ∈ φ '' B ∩ A := by
      rw [hx]; exact ⟨mem_image_of_mem φ hwB, hwA⟩
    exact ⟨h1, hD⟩

variable [MeasurableSpace M] [BorelSpace M]

/-- **Per-chart change of variables.** -/
theorem pushDensity_image_inter (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (g : SurfaceMetricInCharts c) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate fun i => (c i).source)
    {φ : ℂ → M} (hφm : Measurable φ) {B : Set ℂ} (hB : MeasurableSet B) (hinj : InjOn φ B)
    (hint : MapsTo φ B ((𝓡∂ 2).interior M)) (hU : MeasurableSet (φ '' B))
    {G : ι → ℂ → ℂ} {G' : ι → ℂ → ℂ →L[ℝ] ℂ}
    (hG : ∀ k, ∀ w ∈ B, φ w ∈ (c k).source → G k w = chartComplexIso ((c k).coordinates (φ w)))
    (hG' : ∀ k, ∀ w ∈ B, φ w ∈ (c k).source → HasFDerivAt (G k) (G' k w) w)
    (k : ι) {A : Set M} (hA : MeasurableSet A) :
    pushDensityMeasure volume ((c k).domain : Set ChartPlane) (c k).coordinates.symm
        (bulkChartDensity g ρ k) (φ '' B ∩ A) =
      ∫⁻ w in B ∩ φ ⁻¹' A, ENNReal.ofReal (fiberChartJac g ρ φ G' k w) := by
  set Dom : Set ChartPlane := ((c k).domain : Set ChartPlane)
  have hDom : MeasurableSet Dom := (c k).domain.isOpen.measurableSet
  have hsymm : ContinuousOn (c k).coordinates.symm Dom :=
    (c k).continuousOn_coordinateClosure_inverse.mono
      ((c k).domain_subset_coordinateClosure (hc k))
  have hsrc : MeasurableSet (φ ⁻¹' (c k).source) := hφm (c k).isOpen_source.measurableSet
  set S := (B ∩ φ ⁻¹' A) ∩ φ ⁻¹' (c k).source
  have hS : MeasurableSet S := (hB.inter (hφm hA)).inter hsrc
  -- step 1: unfold the push-forward
  unfold pushDensityMeasure
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_pushDensity hDom hsymm _) (hU.inter hA),
    withDensity_apply', Measure.restrict_restrict' hDom]
  -- step 2: transport to `ℂ`
  set E := (c k).coordinates.symm ⁻¹' (φ '' B ∩ A) ∩ Dom
  have hmp : MeasurePreserving chartComplexIso.symm (volume : Measure ℂ) (volume : Measure ChartPlane) :=
    chartComplexIso.symm.measurePreserving
  have hemb : MeasurableEmbedding (chartComplexIso.symm : ℂ → ChartPlane) :=
    chartComplexIso.symm.toHomeomorph.measurableEmbedding
  rw [← hmp.setLIntegral_comp_preimage_emb hemb]
  -- step 3: the preimage is the image of `S` under `G k`
  have himg : chartComplexIso.symm ⁻¹' E = G k '' S :=
    preimage_chartComplexIso_symm_eq hc hint hG k
  rw [himg]
  -- step 4: the Jacobian formula
  have hinjG : InjOn (G k) S := by
    intro w hw w' hw' hww
    rw [hG k w hw.1.1 hw.2, hG k w' hw'.1.1 hw'.2] at hww
    have h1 := congrArg (fun z => (c k).coordinates.symm (chartComplexIso.symm z)) hww
    simp only [LinearIsometryEquiv.symm_apply_apply, coordinates_left_inv' (c k) hw.2,
      coordinates_left_inv' (c k) hw'.2] at h1
    exact hinj hw.1.1 hw'.1.1 h1
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun w hw => (hG' k w hw.1.1 hw.2).hasFDerivWithinAt) hinjG]
  -- step 5: identify the integrand and extend by zero
  have hon : ∀ w ∈ S, ENNReal.ofReal |(G' k w).det| *
      ENNReal.ofReal (bulkChartDensity g ρ k (chartComplexIso.symm (G k w))) =
      ENNReal.ofReal (fiberChartJac g ρ φ G' k w) := by
    intro w hw
    rw [hG k w hw.1.1 hw.2, LinearIsometryEquiv.symm_apply_apply, ← ENNReal.ofReal_mul
      (abs_nonneg _)]
    congr 1
    simp only [bulkChartDensity, fiberChartJac, coordinates_left_inv' (c k) hw.2]
    ring
  rw [setLIntegral_congr_fun hS hon]
  have hoff : ∀ w ∈ (B ∩ φ ⁻¹' A) \ φ ⁻¹' (c k).source,
      ENNReal.ofReal (fiberChartJac g ρ φ G' k w) = 0 := by
    intro w hw
    have : ρ k (φ w) = 0 := image_eq_zero_of_notMem_tsupport fun h => hw.2 (hρ k h)
    simp [fiberChartJac, this]
  rw [← lintegral_inter_add_sdiff _ (B ∩ φ ⁻¹' A) hsrc,
    setLIntegral_congr_fun ((hB.inter (hφm hA)).diff hsrc) hoff, lintegral_zero, add_zero]

/-- **Change of variables for the bulk measure** on measurable sets. -/
theorem bulkMeasure_image_inter (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (g : SurfaceMetricInCharts c) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate fun i => (c i).source)
    {φ : ℂ → M} (hφm : Measurable φ) {B : Set ℂ} (hB : MeasurableSet B) (hinj : InjOn φ B)
    (hint : MapsTo φ B ((𝓡∂ 2).interior M)) (hU : MeasurableSet (φ '' B))
    {G : ι → ℂ → ℂ} {G' : ι → ℂ → ℂ →L[ℝ] ℂ}
    (hG : ∀ k, ∀ w ∈ B, φ w ∈ (c k).source → G k w = chartComplexIso ((c k).coordinates (φ w)))
    (hG' : ∀ k, ∀ w ∈ B, φ w ∈ (c k).source → HasFDerivAt (G k) (G' k w) w)
    (hJm : ∀ k, AEMeasurable (fiberChartJac g ρ φ G' k) (volume.restrict B))
    {A : Set M} (hA : MeasurableSet A) :
    bulkMeasure g ρ (φ '' B ∩ A) =
      ∫⁻ w in B ∩ φ ⁻¹' A, ENNReal.ofReal (fiberJac g ρ φ G' w) := by
  rw [bulkMeasure, FunLike.coe_sum, Finset.sum_apply]
  simp_rw [pushDensity_image_inter hc g ρ hρ hφm hB hinj hint hU hG hG' _ hA]
  rw [← lintegral_finsetSum']
  · refine lintegral_congr fun w => ?_
    rw [fiberJac, ENNReal.ofReal_sum_of_nonneg fun k _ => fiberChartJac_nonneg g ρ φ G' k w]
  · intro k _
    exact ((hJm k).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).ennreal_ofReal

/-- **Change of variables for the bulk measure**, for every integrand. `B` is open, `φ` is
continuous and injective on `B` and maps open subsets of `B` to open sets. -/
theorem setIntegral_image_bulkMeasure (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (g : SurfaceMetricInCharts c) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate fun i => (c i).source)
    {φ : ℂ → M} (hφm : Measurable φ) {B : Set ℂ} (hBo : IsOpen B) (hφc : ContinuousOn φ B)
    (hinj : InjOn φ B) (hopen : ∀ V ⊆ B, IsOpen V → IsOpen (φ '' V))
    (hint : MapsTo φ B ((𝓡∂ 2).interior M))
    {G : ι → ℂ → ℂ} {G' : ι → ℂ → ℂ →L[ℝ] ℂ}
    (hG : ∀ k, ∀ w ∈ B, φ w ∈ (c k).source → G k w = chartComplexIso ((c k).coordinates (φ w)))
    (hG' : ∀ k, ∀ w ∈ B, φ w ∈ (c k).source → HasFDerivAt (G k) (G' k w) w)
    (hJm : ∀ k, AEMeasurable (fiberChartJac g ρ φ G' k) (volume.restrict B))
    (h : M → ℂ) :
    ∫ z in φ '' B, h z ∂(bulkMeasure g ρ) = ∫ w in B, fiberJac g ρ φ G' w • h (φ w) := by
  have hB := hBo.measurableSet
  have hU : MeasurableSet (φ '' B) := (hopen B subset_rfl hBo).measurableSet
  set J := fiberJac g ρ φ G'
  have hJm' : AEMeasurable (fun w => ENNReal.ofReal (J w)) (volume.restrict B) := by
    have : AEMeasurable J (volume.restrict B) := by
      have := Finset.aemeasurable_sum (s := Finset.univ) (fun k _ => hJm k)
      convert this using 1
      ext w; simp [J, fiberJac]
    exact this.ennreal_ofReal
  set ν := (volume.restrict B).withDensity fun w => ENNReal.ofReal (J w)
  -- the measure identity
  have hmeas : (bulkMeasure g ρ).restrict (φ '' B) = ν.map φ := by
    ext A hA
    rw [Measure.restrict_apply hA, Measure.map_apply hφm hA, withDensity_apply _ (hφm hA),
      Measure.restrict_restrict (hφm hA), inter_comm A, inter_comm (φ ⁻¹' A),
      bulkMeasure_image_inter hc g ρ hρ hφm hB hinj hint hU hG hG' hJm hA]
  -- the restricted map is a measurable embedding
  set e : B → M := fun w => φ w
  have he : Topology.IsOpenEmbedding e := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hφc.domRestrict) (fun a b hab => Subtype.ext (hinj a.2 b.2 hab)) ?_
    intro V hV
    have hV' : IsOpen ((↑) '' V : Set ℂ) := hBo.isOpenMap_subtype_val V hV
    have := hopen _ (Subtype.coe_image_subset B V) hV'
    rwa [image_image] at this
  have hνB : ν.restrict B = ν := by
    rw [restrict_withDensity hB, Measure.restrict_restrict hB, inter_self]
  have hνmap : ν.map φ = (Measure.comap (↑) ν).map e := by
    rw [show e = φ ∘ ((↑) : B → ℂ) from rfl, ← Measure.map_map hφm measurable_subtype_coe,
      map_comap_subtype_coe hB, hνB]
  rw [hmeas, hνmap, he.measurableEmbedding.integral_map, integral_subtype_comap hB
    (fun w => h (φ w)), hνB, integral_withDensity_eq_integral_toReal_smul₀ hJm'
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [ENNReal.toReal_ofReal (fiberJac_nonneg g ρ φ G' w), J]

end PLaplaceGenus

#print axioms PLaplaceGenus.pushDensity_image_inter
#print axioms PLaplaceGenus.bulkMeasure_image_inter
#print axioms PLaplaceGenus.setIntegral_image_bulkMeasure
