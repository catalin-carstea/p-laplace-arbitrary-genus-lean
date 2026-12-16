import SurfaceBoundaryRegularityGluing

noncomputable section

open Set Filter Function MeasureTheory TauCeti
open scoped ContDiff Manifold ENNReal Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- Interior and face C¹ representatives on a cover produce a single
manifold C¹ function with the same weak values on every chart. -/
theorem exists_surfaceC1_same_weakValues_of_cover
    {ι κ : Type*} (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ j, (c j).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {P : ℝ≥0∞} [Fact (1 ≤ P)] (u : ∀ j, W1p volume (c j).domain P)
    {f : M → ℝ} (hf : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f ((𝓡∂ 2).interior M))
    (hf₃ : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) 3 f
      {x | x ∈ ((𝓡∂ 2).interior M) ∧ mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f x ≠ 0})
    (v : ι → ChartPlane → ℝ)
    (hv : ∀ j, ContDiffOn ℝ 1 (v j) (c j).domain)
    (hvu : ∀ j, (W1p.value (u j) : ChartPlane → ℝ) =ᵐ[
      volume.restrict ((c j).domain : Set ChartPlane)] v j)
    (hfv : ∀ j, EqOn f (v j ∘ (c j).coordinates) ((c j).source ∩ ((𝓡∂ 2).interior M)))
    (idx : κ → ι) (B : κ → Set NormalPlane)
    (hB : ∀ k, IsOpen (B k)) (g : κ → NormalPlane → ℝ)
    (hg : ∀ k, ContDiffOn ℝ 1 (g k) (B k))
    (hgu : ∀ k, ∀ᵐ x ∂volume.restrict ((c (idx k)).domain : Set ChartPlane),
      chartToNormalPlane x ∈ B k → W1p.value (u (idx k)) x = g k (chartToNormalPlane x))
    {p : ℝ} (hp : 1 < p) (A : κ → ChartPlane → Mat₂)
    (hA : ∀ k, ContinuousOn (A k) (chartToNormalPlane ⁻¹' B k))
    (hpos : ∀ k x, x ∈ chartToNormalPlane ⁻¹' B k → (A k x).PosDef)
    (hcover : ((𝓡∂ 2).interior M) ∪ (⋃ k, (c (idx k)).source ∩
      (c (idx k)).coordinates ⁻¹' (chartToNormalPlane ⁻¹' B k)) = univ) :
    ∃ F : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 F ∧
      ∀ i, (W1p.value (u i) : ChartPlane → ℝ) =ᵐ[
        volume.restrict ((c i).domain : Set ChartPlane)] F ∘ (c i).coordinates.symm := by
  obtain ⟨F, hF, _, hFf, _⟩ := exists_surfaceC1_of_compatible_boundaryReadouts
    c hc u hf hf₃ v hv hvu hfv idx B hB g hg hgu hp A hA hpos hcover
  refine ⟨F, hF, fun i => ?_⟩
  filter_upwards [hvu i, ae_restrict_mem (c i).domain.isOpen.measurableSet] with q hq hqd
  rw [← (c i).coordinates_image_source_interior (hc i)] at hqd
  obtain ⟨x, hx, rfl⟩ := hqd
  have hx' : x ∈ (c i).coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hx.1
  rw [Function.comp_apply, (c i).coordinates.left_inv hx', hFf hx.2, hfv i hx]
  exact hq

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceC1_same_weakValues_of_cover
