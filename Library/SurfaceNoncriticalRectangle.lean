import SurfaceSingularRectangleData

open Set Metric TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace PLaplaceGenus.SurfaceBoundaryRectangle

open RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    {d : RelativelyCompactSurfaceChart M}

private theorem cartesianModelPoint (y : ℝ) :
    chartProductCoordinates.symm (0, y) = surfaceBoundaryLine y := by
  apply chartProductCoordinates.injective
  simp

/-- A noncritical open collar containing a boundary point contains the
closed positive side of a smaller boundary rectangle around that point. -/
theorem exists_face_mem_noncriticalPatch {U : Set M} (hU : IsOpen U)
    (hUd : U ⊆ d.innerSource) {y : ℝ} (hy : surfaceBoundaryModelPoint y ∈ d.chart '' U) :
    ∃ r : SurfaceBoundaryRectangle d, y ∈ r.face ∧ r.face ⊆ d.innerBoundaryWindow ∧
      MapsTo (d.coordinates.symm ∘ chartProductCoordinates.symm) r.closedPositive U := by
  let e := chartProductCoordinates
  have hUs : U ⊆ d.chart.source := hUd.trans (d.innerSource_subset_source.trans d.source_subset)
  have hV : IsOpen (d.chart '' U) := d.chart.isOpen_image_of_subset_source hU hUs
  obtain ⟨O, hO, hpre⟩ := isOpen_induced_iff.1 hV
  let W := e.symm ⁻¹' (O ∩ ball d.center.val (d.radius / 2))
  have hW : IsOpen W := (hO.inter isOpen_ball).preimage e.symm.continuous
  have hyw : y ∈ d.innerBoundaryWindow := by
    obtain ⟨x, hx, he⟩ := hy
    exact ⟨x, hUd hx, he⟩
  have hpoint : ((0 : ℝ), y) ∈ W := by
    change e.symm (0, y) ∈ O ∩ ball d.center.val (d.radius / 2)
    rw [cartesianModelPoint]
    exact ⟨show (surfaceBoundaryModelPoint y).val ∈ O from (congrArg (fun s => surfaceBoundaryModelPoint y ∈ s) hpre).mpr hy,
      d.mem_innerBoundaryWindow_iff.1 hyw⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hpoint)
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hbox : Icc (-ε) ε ×ˢ Icc (y - ε) (y + ε) ⊆ W := by
    intro z hz
    apply hball
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_lt, abs_lt]
    change (-δ < z.1 ∧ z.1 < δ) ∧ (-δ < z.2 - y ∧ z.2 - y < δ)
    obtain ⟨⟨hz₀, hz₁⟩, ⟨hz₂, hz₃⟩⟩ := hz
    change -ε ≤ z.1 at hz₀
    change z.1 ≤ ε at hz₁
    change y - ε ≤ z.2 at hz₂
    change z.2 ≤ y + ε at hz₃
    dsimp [ε] at hz₀ hz₁ hz₂ hz₃
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let r : SurfaceBoundaryRectangle d :=
    ⟨ε, y - ε, y + ε, hε, by linarith, fun z hz =>
      ball_subset_ball (half_le_self d.radius_pos.le) ((hbox hz).2)⟩
  refine ⟨r, ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩, ?_, ?_⟩
  · intro t ht
    apply d.mem_innerBoundaryWindow_iff.2
    have hz : ((0 : ℝ), t) ∈ W := hbox ⟨⟨neg_nonpos.mpr hε.le, hε.le⟩, Ioo_subset_Icc_self ht⟩
    have ht' : chartProductCoordinates.symm (0, t) ∈ ball d.center.val (d.radius / 2) := hz.2
    rwa [cartesianModelPoint] at ht'
  · intro z hz
    have hzW := hbox ⟨⟨(neg_nonpos.mpr hε.le).trans hz.1.1, hz.1.2⟩, hz.2⟩
    have hn : 0 ≤ e.symm z 0 := by
      have he : e.symm z 0 = z.1 := congrArg Prod.fst (e.apply_symm_apply z)
      exact he.symm ▸ hz.1.1
    let w : EuclideanHalfSpace 2 := ⟨e.symm z, hn⟩
    have hwO : w ∈ Subtype.val ⁻¹' O := hzW.1
    have hw : w ∈ d.chart '' U := hpre ▸ hwO
    obtain ⟨x, hx, hxe⟩ := hw
    have hxC : x ∈ d.coordinates.source := by
      simpa only [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_source] using hUs hx
    have hxE : d.coordinates x = e.symm z := congrArg Subtype.val hxe
    change d.coordinates.symm (e.symm z) ∈ U
    rw [← hxE, d.coordinates.left_inv hxC]
    exact hx

end PLaplaceGenus.SurfaceBoundaryRectangle

#print axioms PLaplaceGenus.SurfaceBoundaryRectangle.exists_face_mem_noncriticalPatch
