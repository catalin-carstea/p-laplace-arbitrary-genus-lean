import SurfaceDevelopingChartWrite

noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Manifold ENNReal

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

include hc horient hκ hImm hρ in
/-- The chart identity of a local forcing term gives its partition
identity in physical adapted area. -/
theorem ae_surfaceForcing_write_eq_partition_mul
    (j : ι) {B B₁ : Set E} {D₁ : Set M} (hD₁ : MeasurableSet D₁)
    (hB₁ : MeasurableSet B₁) (hB : B ⊆ (c j).domain) (hsub : B₁ ⊆ B)
    (hImage : (c j).coordinates.symm '' B₁ = (c j).coordinates.symm '' B ∩ D₁)
    {χ f : M → ℝ} {u : E → ℝ}
    (hχ : ∀ x ∉ (c j).coordinates.symm '' B, χ x = 0)
    (hu : u =ᵐ[(volume : Measure E).restrict B₁]
      (fun q => χ ((c j).coordinates.symm q) * f ((c j).coordinates.symm q))) :
    ((c j).coordinates.symm '' B).indicator (u ∘ (c j).coordinates)
      =ᵐ[(surfaceDevelopingAreaMeasure c κ ρ).restrict D₁] (fun x => χ x * f x) := by
  let C := c j
  let I := C.coordinates.symm '' B₁
  let W := C.coordinates.symm '' B
  let ν := (volume : Measure E).restrict B₁
  let w := surfaceDevelopingBareChartDensity c κ j
  let μ := surfaceDevelopingAreaMeasure c κ ρ
  have hDom := hsub.trans hB
  have hI : MeasurableSet I := C.measurableSet_coordinateInverse_image (hc j) hB₁ hDom
  have hMap : Measure.map C.coordinates (μ.restrict I) = ν.withDensity w :=
    surfaceDevelopingAreaMeasure_map_coordinates c hc horient κ hκ hImm ρ hρ j hB₁ hDom
  have hSrc : I ⊆ C.coordinates.source := by
    rintro _ ⟨q, hq, rfl⟩
    have hx := ((C.coordinateInteriorHomeomorph (hc j)) ⟨q, hDom hq⟩).property
    change C.coordinates.symm q ∈ C.source ∩ (𝓡∂ 2).interior M at hx
    simpa only [OpenPartialHomeomorph.extend_source] using C.source_subset hx.1
  have hCoord : AEMeasurable C.coordinates (μ.restrict I) :=
    ((C.chart.continuousOn_extend (I := 𝓡∂ 2)).mono hSrc).aemeasurable hI
  have hTransport : u =ᵐ[Measure.map C.coordinates (μ.restrict I)]
      (fun q => χ (C.coordinates.symm q) * f (C.coordinates.symm q)) := by
    rw [hMap]
    exact (withDensity_absolutelyContinuous ν w).ae_le hu
  have hLocal : u ∘ C.coordinates =ᵐ[μ.restrict I] (fun x => χ x * f x) := by
    filter_upwards [ae_of_ae_map hCoord hTransport, ae_restrict_mem hI] with x hx hxI
    change u (C.coordinates x) =
      χ (C.coordinates.symm (C.coordinates x)) * f (C.coordinates.symm (C.coordinates x)) at hx
    rwa [C.coordinates.left_inv (hSrc hxI)] at hx
  have hLocal' := (ae_restrict_iff' hI).mp (show
    ∀ᵐ x ∂μ.restrict I, u (C.coordinates x) = χ x * f x from hLocal)
  apply (ae_restrict_iff' hD₁).mpr
  filter_upwards [hLocal'] with x hx hxD
  by_cases hxW : x ∈ W
  · rw [indicator_of_mem hxW]
    apply hx
    have hImage' : I = W ∩ D₁ := hImage
    rw [hImage']
    exact ⟨hxW, hxD⟩
  · rw [indicator_of_notMem hxW, hχ x hxW, zero_mul]

end PLaplaceGenus

#print axioms PLaplaceGenus.ae_surfaceForcing_write_eq_partition_mul
