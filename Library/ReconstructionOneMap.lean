import TheoremA1Inverse
import SurfaceInverseUniquenessConverse
import BoundaryFixingOrientationGlobal

/-!
# Reconstruction, step 3: one boundary-fixing map and transported coefficients

`reconstruction_oneMap` applies `linearGaugeEquivalence` to two smooth densities with the
same weak linear Dirichlet-to-Neumann map and keeps a single smooth
diffeomorphism `Φ` fixing every boundary point, orientation preserving in the
chart readings, with `Φ^* C₂ = C₁`.

`reconstruction_combinedAtlas_orientation` shows that the combined atlas
`c ⊔ Φ^* c` is oriented, so that it can carry its own densities.

`reconstruction_transportedCoeff_eq_of_pullbackEq` converts the interior
Jacobian formula of `PullbackEq` into equality of coefficients on the
transported chart domains: any density on the combined atlas whose `c`-readings
are those of `C₁` has the readings of `C₂` in the transported charts
`(c i) ∘ Φ`. Each transported chart point is reached through a chart of `c`
(atlas change) at an interior point; the extension to the closed chart cores is
carried out later by continuity (`SurfaceMatchedBackgroundMetricReconstruction`).
-/

open Set Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

section Transported

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M)
  (hd : ∀ i, ((c i).pullbackChart Φ.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M)

set_option backward.isDefEq.respectTransparency false in
include hc hd in
/-- **Transported coefficients.** If `Φ^* C₂ = C₁`, every density on the combined atlas
`c ⊔ Φ^* c` that reads as `C₁` in the charts of `c` reads as `C₂` in the transported
charts `(c i) ∘ Φ`, on the whole open chart domain. -/
theorem reconstruction_transportedCoeff_eq_of_pullbackEq
    (hsrc : (⋃ i, (c i).source) = univ)
    {C₁ C₂ : SurfaceConductivityDensity c}
    (hpull : SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂)
    (D : SurfaceConductivityDensity
      (Sum.elim c (fun j => (c j).pullbackChart Φ.toHomeomorph)))
    (hD : ∀ j q, q ∈ (c j).domain → D.coeff (Sum.inl j) q = C₁.coeff j q) :
    ∀ i q, q ∈ (c i).domain → D.coeff (Sum.inr i) q = C₂.coeff i q := by
  intro i q hq
  have hq' : q ∈ (((c i).pullbackChart Φ.toHomeomorph).domain : Set ChartPlane) := hq
  rw [← ((c i).pullbackChart Φ.toHomeomorph).coordinates_image_source_interior (hd i)] at hq'
  obtain ⟨x, ⟨hxi, hint⟩, rfl⟩ := hq'
  obtain ⟨j, hxj⟩ := mem_iUnion.mp (hsrc ▸ mem_univ x : x ∈ ⋃ j, (c j).source)
  have hxj' : x ∈ (c j).coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c j).source_subset hxj
  have hval : (c j).coordinateChange ((c i).pullbackChart Φ.toHomeomorph)
      ((c j).coordinates x) = ((c i).pullbackChart Φ.toHomeomorph).coordinates x := by
    change ((c i).pullbackChart Φ.toHomeomorph).coordinates
      ((c j).coordinates.symm ((c j).coordinates x)) = _
    rw [(c j).coordinates.left_inv hxj']
  have hov : (c j).coordinates x ∈
      (c j).overlapInterior ((c i).pullbackChart Φ.toHomeomorph) :=
    ⟨x, ⟨⟨hxj, hxi⟩, hint⟩, rfl⟩
  have hdom : (c j).coordinates x ∈ (c j).domain := by
    change (c j).coordinates x ∈ ((c j).domain : Set ChartPlane)
    rw [← (c j).coordinates_image_source_interior (hc j)]
    exact mem_image_of_mem _ ⟨hxj, hint⟩
  have hDc := D.change_coordinates (Sum.inl j) (Sum.inr i) ((c j).coordinates x) hov
  have hCc := pullbackEq_reading Φ hpull j i ((c j).coordinates x) hov
  simp only [Sum.elim_inl, Sum.elim_inr] at hDc hCc
  rw [hval] at hDc hCc
  rw [hDc, hCc, hD j _ hdom]

end Transported

section Orientation

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M)

include hc horient in
/-- **Orientation of the combined atlas.** If `Φ^* C₂ = C₁`, every transition of the
combined atlas `c ⊔ Φ^* c` has positive Jacobian determinant, up to the boundary. -/
theorem reconstruction_combinedAtlas_orientation
    (hcover : (⋃ i, (c i).innerSource) = univ)
    {C₁ C₂ : SurfaceConductivityDensity c}
    (hpull : SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂) :
    let K := Sum.elim c (fun j => (c j).pullbackChart Φ.toHomeomorph)
    ∀ i j, ∀ q ∈ ((K i).coordinateChange (K j)).source,
      0 < (fderivWithin ℝ ((K i).coordinateChange (K j))
        ((K i).coordinateChange (K j)).source q).det := by
  have hc' : ∀ i, (c i).chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
    fun i => IsManifold.subset_maximalAtlas (hc i)
  have hd' := fun i => (c i).pullbackChart_mem_maximalAtlas Φ (hc' i)
  have hcross := fun i j => pulled_det_pos hc horient Φ hcover hpull i j
  exact pulledAtlas_orientation Φ horient hcross
    (fun i j => coordinateChange_det_pos_symm (c j) _ (hc' j) (hd' i) (hcross j i))

end Orientation

section OneMap

attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- **Step 3 (one map).** Smooth densities with the same weak linear DN map are related by a
single smooth diffeomorphism fixing every boundary point, orientation preserving in the chart
readings of `c`, with `Φ^* C₂ = C₁`. The orientation conclusion is also obtained independently
from `surfaceOrientationPreserving_of_boundaryFixing`. -/
theorem reconstruction_oneMap [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      SurfaceOrientationPreserving c Φ ∧
      SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂ := by
  obtain ⟨Φ, hfix, hpull⟩ :=
    (linearGaugeEquivalence hc horient hcover root hroot hbd C₁ C₂ h₁ h₂).1 hDN
  exact ⟨Φ, hfix, surfaceOrientationPreserving_of_boundaryFixing hc horient hcover hbd Φ hfix,
    hpull⟩

end OneMap

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstruction_transportedCoeff_eq_of_pullbackEq
#print axioms PLaplaceGenus.reconstruction_combinedAtlas_orientation
#print axioms PLaplaceGenus.reconstruction_oneMap
