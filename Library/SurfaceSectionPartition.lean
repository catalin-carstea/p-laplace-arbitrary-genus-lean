import SurfaceSupportedSection
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Manifold BigOperators

namespace PLaplaceGenus

namespace RelativelyCompactSurfaceChart

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- A subordinate partition decomposes a compatible Sobolev section into
supported chart sections, lifted boundedly back to the whole atlas. -/
theorem exists_supportedAtlasSection_partition
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let a := toSobolevChartFamily c hc horient
    ∃ G : ∀ j, W1p volume (c j).domain p →L[ℝ] a.compatibleSubmodule hpTop,
      (∀ j u i, W1p.value ((G j u).1 i) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
        fun q => ρ j ((c i).coordinates.symm q) *
          W1p.value u ((c j).coordinates ((c i).coordinates.symm q))) ∧
      ∀ u : a.compatibleSubmodule hpTop, (∑ j, G j (u.1 j)) = u := by
  intro a
  choose G hG using fun j =>
    exists_supportedAtlasSectionL c hc horient hpTop j ((ρ j).contMDiff) (hρ j)
  refine ⟨G, hG, fun u => ?_⟩
  apply Subtype.ext
  funext i
  let ν : Measure ChartPlane := volume.restrict ((c i).domain : Set ChartPlane)
  let B : a.compatibleSubmodule hpTop →L[ℝ] Lp ℝ p ν :=
    W1p.valueL.comp ((ContinuousLinearMap.proj i).comp (a.compatibleSubmodule hpTop).subtypeL)
  apply W1p.ext_value
  change B (∑ j, G j (u.1 j)) = B u
  rw [map_sum]
  apply Lp.ext
  have hlocal (j : ι) : ∀ᵐ q ∂ν,
      B (G j (u.1 j)) q = ρ j ((c i).coordinates.symm q) * B u q := by
    have hcomp := (ae_restrict_iff' (a.overlapSource i j).isOpen.measurableSet).1
      (a.value_overlap_of_compatible hpTop u.1 u.2 i j)
    filter_upwards [hG j (u.1 j) i, ae_restrict_of_ae (s := ((c i).domain : Set ChartPlane)) hcomp,
      ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c i).domain.isOpen.measurableSet]
      with q hqi hqj hqd
    change W1p.value ((G j (u.1 j)).1 i) q = _
    rw [hqi]
    by_cases hqzero : ρ j ((c i).coordinates.symm q) = 0
    · rw [hqzero, zero_mul, zero_mul]
    · have hxJ := hρ j (subset_tsupport _ hqzero)
      have hx := hqd
      change q ∈ ((c i).domain : Set ChartPlane) at hx
      rw [← (c i).coordinates_image_source_interior (hc i)] at hx
      obtain ⟨x, hx, rfl⟩ := hx
      have hxC : x ∈ (c i).coordinates.source := by
        simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hx.1
      have hqiJ : (c i).coordinates x ∈ a.overlapSource i j := by
        refine ⟨x, ⟨⟨hx.1, ?_⟩, hx.2⟩, rfl⟩
        rwa [(c i).coordinates.left_inv hxC] at hxJ
      have heq := hqj hqiJ
      change W1p.value (u.1 i) ((c i).coordinates x) =
        W1p.value (u.1 j) ((c j).coordinates ((c i).coordinates.symm ((c i).coordinates x))) at heq
      exact congrArg (_ * ·) heq.symm
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => B (G j (u.1 j))),
    Filter.eventually_all.mpr hlocal] with q hsum hq
  change (∑ j, B (G j (u.1 j))) q = B u q
  rw [hsum]
  simp_rw [hq]
  rw [← Finset.sum_mul, ρ.sum_finsupport' ((c i).coordinates.symm q)
    (mem_univ _) (Finset.subset_univ _), one_mul]

end RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_supportedAtlasSection_partition

end PLaplaceGenus
