import SurfaceForcingPatchOverlap
import WolffRegularForcingPlacement

noncomputable section

open Set TopologicalSpace
open scoped ContDiff Manifold

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart Wolff
local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)

include hc in
/-- A regular source point in a physical chart admits a relatively
compact local forcing window inside the prescribed larger region. -/
theorem exists_surfaceForcing_regular_placement {Ω : ι → Opens E}
    (A : ι → Opens E) (hA : ∀ i, (A i : Set E) ⊆ (c i).domain)
    {D : Set M} (hD : IsOpen D) {x : M} (hxD : x ∈ D)
    (hChart : ∃ i q, q ∈ A i ∧ (c i).coordinates.symm q = x ∧
      ForcingDomainRegularAt (Ω i) q) :
    ∃ (i : ι) (B : Opens E) (K : Set E),
      x ∈ (c i).coordinates.symm '' (B : Set E) ∧ IsCompact K ∧
      (B : Set E) ⊆ K ∧ K ⊆ A i ∧
      (c i).coordinates.symm '' (B : Set E) ⊆ D ∧ ForcingPatchPlacement B (Ω i) K := by
  obtain ⟨i, q, hq, hqx, hReg⟩ := hChart
  let C := c i
  let W := (A i : Set E) ∩ C.coordinates.symm ⁻¹' D
  have hCont : ContinuousOn C.coordinates.symm (A i) :=
    C.continuousOn_coordinateClosure_inverse.mono
      ((hA i).trans (C.domain_subset_coordinateClosure (hc i)))
  have hW : IsOpen W := hCont.isOpen_inter_preimage (A i).isOpen hD
  have hqW : q ∈ W := ⟨hq, show C.coordinates.symm q ∈ D from hqx.symm ▸ hxD⟩
  obtain ⟨B, K, hqB, hK, hBK, hKW, hP⟩ := exists_regular_forcingPatchPlacement hReg hW hqW
  refine ⟨i, B, K, ⟨q, hqB, hqx⟩, hK, hBK, hKW.trans inter_subset_left, ?_, hP⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hKW (hBK hy)).2

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceForcing_regular_placement
