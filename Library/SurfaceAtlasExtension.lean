import SurfaceSectionPartition
import SurfacePartition
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Manifold BigOperators

namespace PLaplaceGenus

namespace RelativelyCompactSurfaceChart

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- A compatible Sobolev section on a subcover extends boundedly to the full atlas. -/
theorem exists_atlasSectionExtensionL
    {M ι κ : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M] [CompactSpace M] [Fintype ι] [Fintype κ]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)
    (k : κ → ι) (hcover : (⋃ j, (c (k j)).source) = univ) :
    let a := toSobolevChartFamily c hc horient
    let b := toSobolevChartFamily (fun j => c (k j)) (fun j => hc (k j))
      (fun i j => horient (k i) (k j))
    ∃ E : b.compatibleSubmodule hpTop →L[ℝ] a.compatibleSubmodule hpTop,
      ∀ u j, (E u).1 (k j) = u.1 j := by
  intro a b
  obtain ⟨ρ, hρ⟩ := exists_surfaceChart_partition (fun j => c (k j)) hcover
  choose G hG using fun j =>
    exists_supportedAtlasSectionL c hc horient hpTop (k j) ((ρ j).contMDiff) (hρ j)
  let P (j : κ) : b.compatibleSubmodule hpTop →L[ℝ] W1p volume (c (k j)).domain p :=
    (ContinuousLinearMap.proj j).comp (b.compatibleSubmodule hpTop).subtypeL
  let E : b.compatibleSubmodule hpTop →L[ℝ] a.compatibleSubmodule hpTop :=
    { toFun := fun u => ∑ j, G j (P j u)
      map_add' := fun u v => by simp only [map_add, Finset.sum_add_distrib]
      map_smul' := fun t u => by simp only [map_smul, Finset.smul_sum, RingHom.id_apply]
      cont := by
        apply continuous_induced_rng.mpr
        apply continuous_pi
        intro i
        simp only [Function.comp_apply, Submodule.coe_sum, Finset.sum_apply]
        exact continuous_finsetSum _ fun j _ =>
          ((continuous_apply i).comp (continuous_subtype_val.comp (G j).continuous)).comp
            (P j).continuous }
  refine ⟨E, fun u i => ?_⟩
  let ν : Measure ChartPlane := volume.restrict ((c (k i)).domain : Set ChartPlane)
  let B : a.compatibleSubmodule hpTop →L[ℝ] Lp ℝ p ν :=
    W1p.valueL.comp ((ContinuousLinearMap.proj (k i)).comp (a.compatibleSubmodule hpTop).subtypeL)
  apply W1p.ext_value
  change B (∑ j, G j (u.1 j)) = W1p.valueL (u.1 i)
  rw [map_sum]
  apply Lp.ext
  have hlocal (j : κ) : ∀ᵐ q ∂ν,
      B (G j (u.1 j)) q = ρ j ((c (k i)).coordinates.symm q) * W1p.value (u.1 i) q := by
    have hcomp := (ae_restrict_iff' (b.overlapSource i j).isOpen.measurableSet).1
      (b.value_overlap_of_compatible hpTop u.1 u.2 i j)
    filter_upwards [hG j (u.1 j) (k i),
      ae_restrict_of_ae (s := ((c (k i)).domain : Set ChartPlane)) hcomp,
      ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c (k i)).domain.isOpen.measurableSet]
      with q hqi hqj hqd
    change W1p.value ((G j (u.1 j)).1 (k i)) q = _
    rw [hqi]
    by_cases hqzero : ρ j ((c (k i)).coordinates.symm q) = 0
    · rw [hqzero, zero_mul, zero_mul]
    · have hxJ := hρ j (subset_tsupport _ hqzero)
      have hx := hqd
      change q ∈ ((c (k i)).domain : Set ChartPlane) at hx
      rw [← (c (k i)).coordinates_image_source_interior (hc (k i))] at hx
      obtain ⟨x, hx, rfl⟩ := hx
      have hxC : x ∈ (c (k i)).coordinates.source := by
        simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c (k i)).source_subset hx.1
      have hqiJ : (c (k i)).coordinates x ∈ b.overlapSource i j := by
        refine ⟨x, ⟨⟨hx.1, ?_⟩, hx.2⟩, rfl⟩
        rwa [(c (k i)).coordinates.left_inv hxC] at hxJ
      have heq := hqj hqiJ
      change W1p.value (u.1 i) ((c (k i)).coordinates x) =
        W1p.value (u.1 j)
          ((c (k j)).coordinates ((c (k i)).coordinates.symm ((c (k i)).coordinates x))) at heq
      exact congrArg (_ * ·) heq.symm
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => B (G j (u.1 j))),
    Filter.eventually_all.mpr hlocal] with q hsum hq
  change (∑ j, B (G j (u.1 j))) q = W1p.value (u.1 i) q
  rw [hsum]
  simp_rw [hq]
  rw [← Finset.sum_mul, ρ.sum_finsupport' ((c (k i)).coordinates.symm q)
    (mem_univ _) (Finset.subset_univ _), one_mul]

end RelativelyCompactSurfaceChart

end PLaplaceGenus

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_atlasSectionExtensionL
