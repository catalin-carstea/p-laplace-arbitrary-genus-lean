import ScalarRecoveryGood

/-!
# The image of the boundary under a smooth function lies on finitely many `C¹` curves

For a family of trimmed charts whose inner sources cover `M`, the boundary `∂M` is covered by
finitely many face parametrizations `y ↦ faceMap c k y = φₖ⁻¹(0, y)` restricted to compact
intervals `Icc a b` inside the inner boundary windows. For `f : M → ℂ` smooth up to the boundary,
each `y ↦ f (faceMap c k y)` is `C¹` on such an interval.

* `faceMap_eq_chart_symm` : `faceMap c k y = (c k).chart.symm (surfaceBoundaryModelPoint y)`.
* `contDiffOn_comp_faceMap` : smoothness of `f ∘ faceMap c k` on the inner boundary window.
* `exists_finite_boundary_faces` : the finite cover of `∂M` by compact face intervals, and the
  resulting `C¹` curves covering `f '' ∂M`.
-/

open Set Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

theorem faceMap_eq_chart_symm (k : ι) (y : ℝ) :
    faceMap c k y = (c k).chart.symm (surfaceBoundaryModelPoint y) := by
  have h : chartProductCoordinates.symm (0, y) = (𝓡∂ 2) (surfaceBoundaryModelPoint y) := by
    rw [SurfaceBoundaryRectangle.chartProductCoordinates_symm_boundary]; rfl
  simp only [faceMap, coordinates, OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply, h,
    ModelWithCorners.left_inv]

theorem isOpen_innerBoundaryWindow (d : RelativelyCompactSurfaceChart M) :
    IsOpen d.innerBoundaryWindow :=
  (d.chart.isOpen_image_of_subset_source d.isOpen_innerSource
    (fun _ hx => d.source_subset (d.innerSource_subset_source hx))).preimage
      continuous_surfaceBoundaryModelPoint

theorem innerBoundaryWindow_subset_target (d : RelativelyCompactSurfaceChart M) :
    d.innerBoundaryWindow ⊆ surfaceBoundaryModelPoint ⁻¹' d.chart.target := by
  rintro y ⟨x, hx, hxy⟩
  show surfaceBoundaryModelPoint y ∈ d.chart.target
  rw [← hxy]
  exact d.chart.map_source (d.source_subset (d.innerSource_subset_source hx))

/-- **Smoothness of the boundary trace in a face parametrization.** -/
theorem contDiffOn_comp_faceMap (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {f : M → ℂ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f) (k : ι) :
    ContDiffOn ℝ ∞ (fun y => f (faceMap c k y))
      (surfaceBoundaryModelPoint ⁻¹' (c k).chart.target) := by
  have h1 := contMDiffOn_extend_symm (I := 𝓡∂ 2) (n := ∞)
    (IsManifold.subset_maximalAtlas (n := ∞) (hc k))
  have h2 : ContDiffOn ℝ ∞ (f ∘ ((c k).chart.extend (𝓡∂ 2)).symm)
      ((𝓡∂ 2) '' (c k).chart.target) :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn h1)
  have hL : ContDiff ℝ ∞ fun y : ℝ => chartProductCoordinates.symm (0, y) :=
    chartProductCoordinates.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have h3 := h2.comp hL.contDiffOn (s := surfaceBoundaryModelPoint ⁻¹' (c k).chart.target)
    (fun y hy => by
      refine ⟨surfaceBoundaryModelPoint y, hy, ?_⟩
      rw [SurfaceBoundaryRectangle.chartProductCoordinates_symm_boundary]; rfl)
  exact h3

/-- Every boundary point has an open neighborhood whose boundary part is the image of a compact
interval of an inner boundary window under the face parametrization. -/
theorem exists_boundary_face_nhds (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ) {x : M} (hx : x ∈ (𝓡∂ 2).boundary M) :
    ∃ (k : ι) (a b : ℝ) (O : Set M), IsOpen O ∧ x ∈ O ∧
      Icc a b ⊆ (c k).innerBoundaryWindow ∧
      O ∩ (𝓡∂ 2).boundary M ⊆ faceMap c k '' Icc a b := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover ▸ mem_univ x)
  have hxs : x ∈ (c k).chart.source := ((c k).mem_innerSource_iff.mp hk).1
  have h0 := (surfaceBoundaryPoint_iff_chart_zero (hc k) hxs).mp hx
  set y₀ := ((c k).chart x).val 1
  have hy₀ : y₀ ∈ (c k).innerBoundaryWindow := by
    show surfaceBoundaryModelPoint y₀ ∈ (c k).chart '' (c k).innerSource
    rw [surfaceBoundaryModelPoint_tangent h0]
    exact mem_image_of_mem _ hk
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_innerBoundaryWindow (c k)) y₀ hy₀
  have hcoord : ContinuousOn (fun z => ((c k).chart z).val 1) (c k).chart.source :=
    ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).comp_continuousOn
      (c k).chart.continuousOn
  refine ⟨k, y₀ - ε / 2, y₀ + ε / 2,
    (c k).chart.source ∩ (fun z => ((c k).chart z).val 1) ⁻¹' Ioo (y₀ - ε / 2) (y₀ + ε / 2),
    hcoord.isOpen_inter_preimage (c k).chart.open_source isOpen_Ioo, ⟨hxs, ?_⟩, ?_, ?_⟩
  · constructor <;> linarith
  · intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  · rintro z ⟨⟨hzs, hzI⟩, hzb⟩
    have hz0 := (surfaceBoundaryPoint_iff_chart_zero (hc k) hzs).mp hzb
    refine ⟨((c k).chart z).val 1, Ioo_subset_Icc_self hzI, ?_⟩
    rw [faceMap_eq_chart_symm, surfaceBoundaryModelPoint_tangent hz0, (c k).chart.left_inv hzs]

/-- **Finitely many compact boundary faces cover `∂M`**, and the trace of a function smooth up to
the boundary along each is `C¹`; hence `f '' ∂M` lies on finitely many `C¹` curves. -/
theorem exists_finite_boundary_faces [CompactSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ) {f : M → ℂ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f) :
    ∃ (n : ℕ) (k : Fin n → ι) (a b : Fin n → ℝ),
      (∀ i, Icc (a i) (b i) ⊆ (c (k i)).innerBoundaryWindow) ∧
      (∀ i, ContDiffOn ℝ 1 (fun y => f (faceMap c (k i) y)) (Icc (a i) (b i))) ∧
      (𝓡∂ 2).boundary M ⊆ ⋃ i, faceMap c (k i) '' Icc (a i) (b i) ∧
      f '' (𝓡∂ 2).boundary M ⊆ ⋃ i, (fun y => f (faceMap c (k i) y)) '' Icc (a i) (b i) := by
  classical
  have hclosed : IsClosed ((𝓡∂ 2).boundary M) := by
    rw [← (𝓡∂ 2).compl_interior]
    exact ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).isClosed_compl
  choose K A B O hO hxO hW hsub using
    fun x : (𝓡∂ 2).boundary M => exists_boundary_face_nhds hc hcover x.2
  obtain ⟨t, ht⟩ := hclosed.isCompact.elim_finite_subcover O hO
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxO ⟨x, hx⟩⟩)
  let e := t.equivFin
  refine ⟨t.card, fun i => K (e.symm i), fun i => A (e.symm i), fun i => B (e.symm i),
    fun i => hW _, fun i => ?_, ?_, ?_⟩
  · exact ((contDiffOn_comp_faceMap hc hf _).mono
      ((hW _).trans (innerBoundaryWindow_subset_target _))).of_le (by norm_num)
  · have hcov : (𝓡∂ 2).boundary M ⊆ ⋃ i, faceMap c (K (e.symm i)) '' Icc (A (e.symm i))
        (B (e.symm i)) := by
      intro z hz
      obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (ht hz)
      refine mem_iUnion.2 ⟨e ⟨x, hxt⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
      exact hsub x ⟨hzx, hz⟩
    exact hcov
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (ht hz)
    refine mem_iUnion.2 ⟨e ⟨x, hxt⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    obtain ⟨y, hy, hyz⟩ := hsub x ⟨hzx, hz⟩
    exact ⟨y, hy, by simp only [hyz]⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.faceMap_eq_chart_symm
#print axioms PLaplaceGenus.contDiffOn_comp_faceMap
#print axioms PLaplaceGenus.exists_boundary_face_nhds
#print axioms PLaplaceGenus.exists_finite_boundary_faces
