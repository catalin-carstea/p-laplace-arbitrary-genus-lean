import SurfaceDevelopingChartLp
import Mathlib.Tactic.GCongr

noncomputable section

set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false

open Filter Set Function MeasureTheory
open scoped ContDiff Manifold ENNReal Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
  (hρ : ρ.IsSubordinate (fun i => (c i).source))

omit [Fintype ι] [MeasurableSpace M] [BorelSpace M] in
include hc hκ in
/-- A uniform upper bound on the adapted density of the closed chart core. -/
theorem exists_surfaceDevelopingAreaDensity_ceiling (j : ι) :
    ∃ m : ℝ, 0 < m ∧ ∀ q ∈ (c j).coordinateClosure, surfaceDevelopingAreaDensity κ (c j) q ≤ m := by
  let J := surfaceDevelopingAreaDensity κ (c j)
  have hJ : ContinuousOn J (c j).coordinateClosure :=
    continuous_abs.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn
      (continuousOn_surfaceDevelopingJacobian κ hκ (c j) (hc j)))
  by_cases he : ((c j).coordinateClosure).Nonempty
  · obtain ⟨q, _, hmax⟩ := (c j).isCompact_coordinateClosure.exists_isMaxOn he hJ
    exact ⟨max 1 (J q), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun x hx => (hmax hx).trans (le_max_right _ _)⟩
  · exact ⟨1, zero_lt_one, fun x hx => (he ⟨x, hx⟩).elim⟩

include hc horient hκ hImm hρ in
/-- The physical patch measure, read in its own coordinate directions, is
exactly the corresponding Euclidean measure with the adapted density. -/
theorem surfaceDevelopingAreaMeasure_map_coordinates
    (j : ι) {Ω : Set E} (hΩ : MeasurableSet Ω) (hΩD : Ω ⊆ (c j).domain) :
    Measure.map (c j).coordinates ((surfaceDevelopingAreaMeasure c κ ρ).restrict
      ((c j).coordinates.symm '' Ω)) =
      ((volume : Measure E).restrict Ω).withDensity (surfaceDevelopingBareChartDensity c κ j) := by
  let C := c j
  let ν := (volume : Measure E).restrict Ω
  let w := surfaceDevelopingBareChartDensity c κ j
  let W := C.coordinates.symm '' Ω
  let μ := surfaceDevelopingAreaMeasure c κ ρ
  have hμ : μ.restrict W = Measure.map C.coordinates.symm (ν.withDensity w) :=
    surfaceDevelopingAreaMeasure_restrict_chartImage c hc horient κ hκ hImm ρ hρ j hΩ hΩD
  have hW : MeasurableSet W := C.measurableSet_coordinateInverse_image (hc j) hΩ hΩD
  have hWsrc : W ⊆ C.coordinates.source := by
    rintro _ ⟨x, hx, rfl⟩
    have h := ((C.coordinateInteriorHomeomorph (hc j))
      (⟨x, hΩD hx⟩ : (C.domain : Set E))).prop.1
    change C.coordinates.symm x ∈ C.source at h
    simpa only [OpenPartialHomeomorph.extend_source] using C.source_subset h
  have hInv : AEMeasurable C.coordinates.symm (ν.withDensity w) :=
    ((C.continuousOn_coordinateClosure_inverse.mono
      (hΩD.trans (C.domain_subset_coordinateClosure (hc j)))).aemeasurable hΩ).mono_ac
        (withDensity_absolutelyContinuous _ _)
  have hC : AEMeasurable C.coordinates (μ.restrict W) :=
    ((C.chart.continuousOn_extend (I := 𝓡∂ 2)).mono hWsrc).aemeasurable hW
  have hC' : AEMeasurable C.coordinates (Measure.map C.coordinates.symm (ν.withDensity w)) :=
    hμ ▸ hC
  have hId : C.coordinates ∘ C.coordinates.symm =ᵐ[ν.withDensity w] (id : E → E) := by
    apply (withDensity_absolutelyContinuous ν w).ae_le
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) hΩ] with q hq
    exact congrArg Subtype.val
      ((C.coordinateInteriorHomeomorph (hc j)).left_inv (⟨q, hΩD hq⟩ : (C.domain : Set E)))
  change Measure.map C.coordinates (μ.restrict W) = ν.withDensity w
  rw [hμ, hC'.map_map_of_aemeasurable hInv, Measure.map_congr hId, Measure.map_id]

include hc horient hκ hImm hρ in
/-- A Euclidean forcing on an interior chart writes to the physical patch
with the Lᵖ bound from the upper density. -/
theorem surfaceDeveloping_memLp_chartWrite
    (j : ι) {Ω : Set E} (hΩ : MeasurableSet Ω) (hΩD : Ω ⊆ (c j).domain)
    {p : ℝ≥0∞} {f : E → ℝ} (hf : MemLp f p ((volume : Measure E).restrict Ω))
    {m : ℝ} (hmCeil : ∀ q ∈ Ω, surfaceDevelopingAreaDensity κ (c j) q ≤ m) :
    let U := (c j).coordinates.symm '' Ω
    let μ := (surfaceDevelopingAreaMeasure c κ ρ).restrict U
    MemLp (f ∘ (c j).coordinates) p μ ∧
      eLpNorm (f ∘ (c j).coordinates) p μ ≤
        (ENNReal.ofReal m) ^ ((1 / p).toReal) * eLpNorm f p ((volume : Measure E).restrict Ω) := by
  intro U μ
  let ν := (volume : Measure E).restrict Ω
  let w := surfaceDevelopingBareChartDensity c κ j
  have hMap : Measure.map (c j).coordinates μ = ν.withDensity w :=
    surfaceDevelopingAreaMeasure_map_coordinates c hc horient κ hκ hImm ρ hρ j hΩ hΩD
  have hceil : ∀ᵐ q ∂ν, w q ≤ (ENNReal.ofReal m) := by
    classical
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) hΩ] with q hq
    dsimp only [w, surfaceDevelopingBareChartDensity]
    rw [piecewise_eq_of_mem _ _ _ (hΩD hq)]
    exact ENNReal.ofReal_le_ofReal (hmCeil q hq)
  have hBound : Measure.map (c j).coordinates μ ≤ (ENNReal.ofReal m) • ν := by
    rw [hMap, ← withDensity_const]
    exact withDensity_mono hceil
  have hU : MeasurableSet U := (c j).measurableSet_coordinateInverse_image (hc j) hΩ hΩD
  have hsrc : U ⊆ (c j).coordinates.source := by
    rintro _ ⟨x, hx, rfl⟩
    have h := (((c j).coordinateInteriorHomeomorph (hc j))
      (⟨x, hΩD hx⟩ : ((c j).domain : Set E))).prop.1
    change (c j).coordinates.symm x ∈ (c j).source at h
    simpa only [OpenPartialHomeomorph.extend_source] using (c j).source_subset h
  have hcoord : AEMeasurable (c j).coordinates μ :=
    (((c j).chart.continuousOn_extend (I := 𝓡∂ 2)).mono hsrc).aemeasurable hU
  have hf' := hf.of_measure_le_smul ENNReal.ofReal_ne_top hBound
  refine ⟨hf'.comp_of_map hcoord, ?_⟩
  rw [← eLpNorm_map_measure hf'.aestronglyMeasurable hcoord]
  exact eLpNorm_le_of_measure_le_smul hBound

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceDevelopingAreaDensity_ceiling
#print axioms PLaplaceGenus.surfaceDevelopingAreaMeasure_map_coordinates
#print axioms PLaplaceGenus.surfaceDeveloping_memLp_chartWrite
