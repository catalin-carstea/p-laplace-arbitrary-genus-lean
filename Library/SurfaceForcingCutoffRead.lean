import SurfaceDevelopingChartMeasure
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import WolffSmoothZeroExtension

noncomputable section

open Set Function MeasureTheory
open scoped ContDiff Manifold

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart Wolff
local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)

include hc in
/-- A smooth physical partition term compactly supported inside a chart
window has a globally smooth compactly supported reading. -/
theorem exists_surfaceForcing_chart_cutoff (j : ι)
    {B : Set E} (hB : IsOpen B) (hBd : B ⊆ (c j).domain)
    {τ : M → ℝ} (hτ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ τ) (hτc : HasCompactSupport τ)
    (hτB : tsupport τ ⊆ (c j).coordinates.symm '' B) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ B ∧
      EqOn χ (τ ∘ (c j).coordinates.symm) B := by
  let C := c j
  let K := C.coordinates '' tsupport τ
  have hId (q : E) (h : q ∈ B) : C.coordinates (C.coordinates.symm q) = q :=
    congrArg Subtype.val ((C.coordinateInteriorHomeomorph (hc j)).left_inv
      (⟨q, hBd h⟩ : (C.domain : Set E)))
  have hτsrc : tsupport τ ⊆ C.coordinates.source := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := hτB hx
    have hx := ((C.coordinateInteriorHomeomorph (hc j)) ⟨q, hBd hq⟩).property
    change C.coordinates.symm q ∈ C.source ∩ (𝓡∂ 2).interior M at hx
    simpa only [OpenPartialHomeomorph.extend_source] using C.source_subset hx.1
  have hK : IsCompact K :=
    hτc.image_of_continuousOn ((C.chart.continuousOn_extend (I := 𝓡∂ 2)).mono hτsrc)
  have hKB : K ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hτB hx
    rwa [hId q hq]
  have hRead : ContDiffOn ℝ ∞ (τ ∘ C.coordinates.symm) B := by
    have hTarget : B ⊆ C.coordinates.target := by
      intro q hq
      have hx := ((C.coordinateInteriorHomeomorph (hc j)) ⟨q, hBd hq⟩).property
      change C.coordinates.symm q ∈ C.source ∩ (𝓡∂ 2).interior M at hx
      have hxSrc : C.coordinates.symm q ∈ C.coordinates.source := by
        simpa only [OpenPartialHomeomorph.extend_source] using C.source_subset hx.1
      rw [← hId q hq]
      exact C.coordinates.map_source hxSrc
    refine ContDiffOn.mono ?_ hTarget
    intro q hq
    have hsrc : C.coordinates.symm q ∈ C.chart.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using C.coordinates.map_target hq
    have h := (contMDiffWithinAt_iff_source_of_mem_maximalAtlas (s := univ)
      (IsManifold.subset_maximalAtlas (hc j)) hsrc).1
        (hτ (C.coordinates.symm q)).contMDiffWithinAt
    rw [contMDiffWithinAt_iff_contDiffWithinAt] at h
    simp only [preimage_univ, univ_inter] at h
    change ContDiffWithinAt ℝ ∞ (τ ∘ C.coordinates.symm) (range (𝓡∂ 2))
      (C.coordinates (C.coordinates.symm q)) at h
    rw [C.coordinates.right_inv hq] at h
    exact h.mono (C.chart.extend_target_subset_range (I := 𝓡∂ 2))
  have hzero (q : E) (hq : q ∈ B) (hKq : q ∉ K) : (τ ∘ C.coordinates.symm) q = 0 := by
    have hx : C.coordinates.symm q ∉ tsupport τ :=
      fun h => hKq ⟨C.coordinates.symm q, h, hId q hq⟩
    exact (show τ (C.coordinates.symm q) = 0 from image_eq_zero_of_notMem_tsupport hx)
  obtain ⟨hs, hSupp⟩ := contDiff_indicator_of_closed_support hB hK.isClosed hKB hRead hzero
  refine ⟨B.indicator (τ ∘ C.coordinates.symm), hs, ?_, hSupp.trans hKB, ?_⟩
  · exact hK.of_isClosed_subset (isClosed_tsupport _) hSupp
  · intro q hq
    exact indicator_of_mem hq _

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceForcing_chart_cutoff
