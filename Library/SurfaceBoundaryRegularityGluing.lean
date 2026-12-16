import SurfaceInteriorConnected
import SurfaceInteriorRegularityCoordinate
import SurfaceBoundaryValueGradientCurrent

noncomputable section

open Set Filter Function MeasureTheory TauCeti
open scoped ContDiff Manifold ENNReal Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- Local C¹ boundary representatives agreeing with the same interior
solution extend it to a single C¹ manifold function. -/
theorem exists_surfaceC1_of_interior_and_localBoundaryRepresentatives
    {κ : Type*} (W : κ → Set M) (g : κ → M → ℝ)
    (hW : ∀ k, IsOpen (W k)) (hcover : ((𝓡∂ 2).interior M) ∪ (⋃ k, W k) = univ)
    {f : M → ℝ} (hf : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f ((𝓡∂ 2).interior M))
    (hf₃ : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) 3 f
      {x | x ∈ ((𝓡∂ 2).interior M) ∧ mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f x ≠ 0})
    (hg : ∀ k x, x ∈ W k → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 (g k) x)
    (hEq : ∀ k, EqOn f (g k) (W k ∩ ((𝓡∂ 2).interior M))) :
    ∃ F : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 F ∧
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) 3 F
        {x | x ∈ ((𝓡∂ 2).interior M) ∧ mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F x ≠ 0} ∧
      EqOn F f ((𝓡∂ 2).interior M) ∧ ∀ k, EqOn F (g k) (W k) := by
  classical
  have hS : IsOpen ((𝓡∂ 2).interior M) := (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)
  have hD : Dense ((𝓡∂ 2).interior M) := dense_manifoldInterior (I := 𝓡∂ 2)
  have hGG (i j : κ) : EqOn (g i) (g j) (W i ∩ W j) := by
    let U := W i ∩ W j
    have hU : IsOpen U := (hW i).inter (hW j)
    have hUS : U ⊆ closure (((𝓡∂ 2).interior M) ∩ U) := by
      have h : closure ((𝓡∂ 2).interior M) ∩ U ⊆ closure (((𝓡∂ 2).interior M) ∩ U) := hU.closure_inter
      simpa only [hD.closure_eq, univ_inter] using h
    have heq : EqOn (g i) (g j) (((𝓡∂ 2).interior M) ∩ U) := fun _ hx =>
      (hEq i ⟨hx.2.1, hx.1⟩).symm.trans (hEq j ⟨hx.2.2, hx.1⟩)
    exact heq.of_subset_closure
      (fun x hx => (hg i x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hg j x hx.2).continuousAt.continuousWithinAt)
      inter_subset_right hUS
  have hmem (x : M) (hx : x ∉ ((𝓡∂ 2).interior M)) : ∃ k, x ∈ W k := by
    have h : x ∈ ((𝓡∂ 2).interior M) ∪ (⋃ k, W k) := by simp only [hcover, mem_univ]
    exact mem_iUnion.mp (h.resolve_left hx)
  let F (x : M) := if hx : x ∈ ((𝓡∂ 2).interior M) then f x else g (Classical.choose (hmem x hx)) x
  have hfF : EqOn F f ((𝓡∂ 2).interior M) := fun x hx => dite_eq_left hx
  have hgF (k : κ) : EqOn F (g k) (W k) := by
    intro x hx
    by_cases h : x ∈ ((𝓡∂ 2).interior M)
    · exact (hfF h).trans (hEq k ⟨hx, h⟩)
    · change (if hx : x ∈ ((𝓡∂ 2).interior M) then f x else g (Classical.choose (hmem x hx)) x) = g k x
      rw [dite_eq_right h]
      exact hGG _ k ⟨Classical.choose_spec (hmem x h), hx⟩
  have hfEv {x : M} (hx : x ∈ ((𝓡∂ 2).interior M)) : F =ᶠ[𝓝 x] f :=
    Filter.mem_of_superset (hS.mem_nhds hx) fun _ hy => hfF hy
  refine ⟨F, ?_, ?_, hfF, hgF⟩
  · intro x
    by_cases hx : x ∈ ((𝓡∂ 2).interior M)
    · exact ((hf x hx).contMDiffAt (hS.mem_nhds hx)).congr_of_eventuallyEq (hfEv hx)
    · obtain ⟨k, hk⟩ := hmem x hx
      exact (hg k x hk).congr_of_eventuallyEq (Filter.mem_of_superset ((hW k).mem_nhds hk) fun _ hy => hgF k hy)
  · refine (hf₃.mono ?_).congr (fun _ hx => hfF hx.1)
    intro x hx
    have hmf := (hfEv hx.1).mfderiv_eq (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))
    exact ⟨hx.1, fun hz => hx.2 (hmf.trans hz)⟩

/-- Convert the full Euclidean boundary extension to its manifold patch.
Agreement on the positive side is measured against the same interior
representative in the original chart. -/
theorem surfaceBoundary_regularCoordinatePatch
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {B : Set NormalPlane} (hB : IsOpen B) {g : NormalPlane → ℝ}
    (hg : ContDiffOn ℝ 1 g B) (f : M → ℝ) (v : ChartPlane → ℝ)
    (hf : EqOn f (v ∘ c.coordinates) (c.source ∩ ((𝓡∂ 2).interior M)))
    (hRead : EqOn v (g ∘ chartToNormalPlane)
      ((c.domain : Set ChartPlane) ∩ chartToNormalPlane ⁻¹' B)) :
    let Q := chartToNormalPlane ⁻¹' B
    let W := c.source ∩ c.coordinates ⁻¹' Q
    let G := g ∘ chartToNormalPlane ∘ c.coordinates
    IsOpen W ∧ (∀ x ∈ W, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 G x) ∧ EqOn f G (W ∩ ((𝓡∂ 2).interior M)) := by
  intro Q W G
  have hQ : IsOpen Q := hB.preimage chartToNormalPlane.continuous
  have hcoordCont : ContinuousOn c.coordinates c.source :=
    c.chart.continuousOn_extend.mono (fun _ hx => by
      simpa only [OpenPartialHomeomorph.extend_source] using c.source_subset hx)
  have hG : ContDiffOn ℝ 1 (g ∘ chartToNormalPlane) Q :=
    hg.comp chartToNormalPlane.toContinuousLinearEquiv.contDiff.contDiffOn (fun _ hx => hx)
  refine ⟨hcoordCont.isOpen_inter_preimage c.isOpen_source hQ, ?_, ?_⟩
  · intro x hx
    have h := (hG _ hx.2).contDiffAt (hQ.mem_nhds hx.2)
    exact h.contMDiffAt.comp x (c.chart.contMDiffAt_extend
      (IsManifold.subset_maximalAtlas hc) (c.source_subset hx.1))
  · intro x hx
    have hd : c.coordinates x ∈ (c.domain : Set ChartPlane) := by
      rw [← c.coordinates_image_source_interior hc]
      exact ⟨x, ⟨hx.1.1, hx.2⟩, rfl⟩
    exact (hf ⟨hx.1.1, hx.2⟩).trans (hRead ⟨hd, hx.1.2⟩)

/-- Assemble the actual interior and face representatives on a cover.
The chartwise metric p-currents stay continuous on the chosen full
face patches and read the actual weak p-current on their positive side. -/
theorem exists_surfaceC1_of_compatible_boundaryReadouts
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
    let W (k : κ) := (c (idx k)).source ∩
      (c (idx k)).coordinates ⁻¹' (chartToNormalPlane ⁻¹' B k)
    let G (k : κ) := chartDifferential (g k ∘ chartToNormalPlane)
    let J (k : κ) (x : ChartPlane) := WithLp.toLp 2 (pChartFlux p (A k x) (G k x))
    ∃ F : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 F ∧
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) 3 F
        {x | x ∈ ((𝓡∂ 2).interior M) ∧ mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F x ≠ 0} ∧ EqOn F f ((𝓡∂ 2).interior M) ∧
      ∀ k, EqOn F (g k ∘ chartToNormalPlane ∘ (c (idx k)).coordinates) (W k) ∧
        ContinuousOn (G k) (chartToNormalPlane ⁻¹' B k) ∧
        ContinuousOn (J k) (chartToNormalPlane ⁻¹' B k) ∧
        (∀ᵐ x ∂volume.restrict ((c (idx k)).domain : Set ChartPlane),
          chartToNormalPlane x ∈ B k →
            WithLp.ofLp (W1p.gradient (u (idx k)) x) = G k x ∧
            WithLp.toLp 2 (pChartFlux p (A k x)
              (WithLp.ofLp (W1p.gradient (u (idx k)) x))) = J k x) := by
  intro W G J
  have hread (k : κ) := (c (idx k)).boundary_value_gradient_current_compatible
    (u (idx k)) (hv (idx k)) (hvu (idx k)) (hB k) (hg k) (hgu k) hp (hA k) (hpos k)
  have hpatch (k : κ) := surfaceBoundary_regularCoordinatePatch (c (idx k)) (hc (idx k))
    (hB k) (hg k) f (v (idx k)) (hfv (idx k)) (hread k).1
  obtain ⟨F, hF, hF₃, hFf, hFG⟩ := exists_surfaceC1_of_interior_and_localBoundaryRepresentatives
    W (fun k => g k ∘ chartToNormalPlane ∘ (c (idx k)).coordinates)
    (fun k => (hpatch k).1) hcover hf hf₃ (fun k => (hpatch k).2.1)
    (fun k => (hpatch k).2.2)
  refine ⟨F, hF, hF₃, hFf, fun k => ?_⟩
  obtain ⟨_, _, hG, hJ, _, hactual⟩ := hread k
  exact ⟨hFG k, hG, hJ, hactual⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceC1_of_interior_and_localBoundaryRepresentatives

#print axioms PLaplaceGenus.surfaceBoundary_regularCoordinatePatch

#print axioms PLaplaceGenus.exists_surfaceC1_of_compatible_boundaryReadouts
