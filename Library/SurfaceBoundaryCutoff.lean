import SurfaceBoundaryCoordinates

open Function Set Metric Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace PLaplaceGenus

noncomputable section

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

theorem contDiffOn_surfaceBoundaryChartScalar
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) M)
    {ρ : M → ℝ} (hρ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ρ) :
    ContDiffOn ℝ ∞ (fun y => ρ (e.symm (surfaceBoundaryModelPoint y)))
      (surfaceBoundaryModelPoint ⁻¹' e.target) := by
  have hmaps : MapsTo surfaceBoundaryLine (surfaceBoundaryModelPoint ⁻¹' e.target)
      ((𝓡∂ 2) '' e.target) := by
    intro y hy
    exact ⟨surfaceBoundaryModelPoint y, hy, rfl⟩
  have hs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞
      (e.extend (𝓡∂ 2)).symm ((𝓡∂ 2) '' e.target) :=
    contMDiffOn_extend_symm (IsManifold.subset_maximalAtlas he)
  have h := (hρ.comp_contMDiffOn hs).contDiffOn
  exact (h.comp contDiff_surfaceBoundaryLine.contDiffOn hmaps).congr (by
    intro y _
    change ρ (e.symm (surfaceBoundaryModelPoint y)) =
      ρ ((e.extend (𝓡∂ 2)).symm ((𝓡∂ 2) (surfaceBoundaryModelPoint y)))
    rw [OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply, ModelWithCorners.left_inv])

theorem exists_surfaceBoundaryChartScalar_cutoff (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {ρ : M → ℝ} (hρ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hsub : tsupport ρ ⊆ c.innerSource) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      (∀ y ∉ surfaceBoundaryModelPoint ⁻¹' (c.chart '' c.innerSource), η y = 0) ∧
      (∀ y ∈ surfaceBoundaryModelPoint ⁻¹' c.chart.target,
        η y = ρ (c.chart.symm (surfaceBoundaryModelPoint y))) := by
  let U := surfaceBoundaryModelPoint ⁻¹' c.chart.target
  let V := surfaceBoundaryModelPoint ⁻¹' (c.chart '' c.innerSource)
  let K := surfaceBoundaryLine ⁻¹' closedBall c.center.val c.radius
  let g := fun y : ℝ => ρ (c.chart.symm (surfaceBoundaryModelPoint y))
  let η := U.indicator g
  have hU : IsOpen U := c.chart.open_target.preimage continuous_surfaceBoundaryModelPoint
  have hKclosed : IsClosed K :=
    isClosed_closedBall.preimage contDiff_surfaceBoundaryLine.continuous
  have hKU : K ⊆ U := fun _ hy => c.closedBall_subset_target hy
  have hVK : V ⊆ K := by
    rintro y ⟨x, hx, hxy⟩
    change surfaceBoundaryLine y ∈ closedBall c.center.val c.radius
    have hd := ((c.mem_innerSource_iff).mp hx).2
    rw [← show (surfaceBoundaryModelPoint y).val = surfaceBoundaryLine y from rfl, ← hxy]
    exact ball_subset_closedBall (ball_subset_ball (half_le_self c.radius_pos.le) hd)
  have hsupport : support η ⊆ V := by
    intro y hy
    have hyU : y ∈ U := by
      by_contra hn
      exact hy (indicator_of_notMem hn _)
    have hyg : g y ≠ 0 := by
      intro hz
      exact hy ((indicator_of_mem hyU _).trans hz)
    exact ⟨c.chart.symm (surfaceBoundaryModelPoint y),
      hsub (subset_closure hyg), c.chart.right_inv hyU⟩
  have hcompact : IsCompact K := by
    refine ((isCompact_closedBall c.center.val c.radius).image
      (EuclideanSpace.proj (1 : Fin 2)).continuous).of_isClosed_subset hKclosed ?_
    intro y hy
    exact ⟨surfaceBoundaryLine y, hy, surfaceBoundaryLine_tangent y⟩
  refine ⟨η, contDiff_iff_contDiffAt.mpr (fun y => ?_), ?_, ?_, ?_⟩
  · by_cases hy : y ∈ U
    · have hg : ContDiffAt ℝ ∞ g y :=
        ((contDiffOn_surfaceBoundaryChartScalar hc hρ) y hy).contDiffAt (hU.mem_nhds hy)
      exact hg.congr_of_eventuallyEq (by
        filter_upwards [hU.mem_nhds hy] with z hz
        exact indicator_of_mem hz _)
    · have hyK : y ∉ K := fun h => hy (hKU h)
      have hzero : ContDiffAt ℝ ∞ (fun _ : ℝ => (0 : ℝ)) y := contDiffAt_const
      refine hzero.congr_of_eventuallyEq ?_
      filter_upwards [hKclosed.isOpen_compl.mem_nhds hyK] with z hz
      exact notMem_support.mp (fun h => hz (hVK (hsupport h)))
  · exact hcompact.of_isClosed_subset isClosed_closure
      (closure_minimal (hsupport.trans hVK) hKclosed)
  · exact fun y hy => notMem_support.mp (fun h => hy (hsupport h))
  · exact fun _ hy => indicator_of_mem hy _

end
end PLaplaceGenus
