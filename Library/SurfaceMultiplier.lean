import SurfacePartition
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

open Set Topology Filter Function
open scoped Manifold ContDiff Gradient

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : RelativelyCompactSurfaceChart M)
  (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
  {ρ : M → ℝ}

omit [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
private theorem coordinateClosure_subset_target :
    c.coordinateClosure ⊆ c.coordinates.target := by
  rintro _ ⟨x, hx, rfl⟩
  apply c.coordinates.map_source
  simpa only [coordinates, OpenPartialHomeomorph.extend_source]
    using c.compact_closure_source.2 hx

include hc in
omit [T2Space M] in
private theorem contDiffOn_weight_target (hρ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ρ) :
    ContDiffOn ℝ ∞ (ρ ∘ c.coordinates.symm) c.coordinates.target := by
  intro q hq
  have hsrc : c.coordinates.symm q ∈ c.coordinates.source := c.coordinates.map_target hq
  have hsrc' : c.coordinates.symm q ∈ c.chart.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using hsrc
  have h := (contMDiffWithinAt_iff_source_of_mem_maximalAtlas (s := univ)
    (IsManifold.subset_maximalAtlas hc) hsrc').1
      (hρ (c.coordinates.symm q)).contMDiffWithinAt
  rw [contMDiffWithinAt_iff_contDiffWithinAt] at h
  simp only [preimage_univ, univ_inter, coordinates, c.coordinates.right_inv hq] at h
  exact h.mono (c.chart.extend_target_subset_range (I := 𝓡∂ 2))

include hc in
theorem coordinateWeight_contDiffOn_bounds (hρ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ρ) :
    ContDiffOn ℝ ∞ (ρ ∘ c.coordinates.symm) (c.domain : Set _) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ (c.domain : Set _),
      |(ρ ∘ c.coordinates.symm) q| ≤ B ∧ ‖∇ (ρ ∘ c.coordinates.symm) q‖ ≤ B := by
  let f := ρ ∘ c.coordinates.symm
  let T := c.coordinates.target
  have hK := c.coordinateClosure_subset_target
  have hsub := c.domain_subset_coordinateClosure hc
  have hf := c.contDiffOn_weight_target hc hρ
  have huniq : UniqueDiffOn ℝ T := by
    rw [show T = (𝓡∂ 2).symm ⁻¹' c.chart.target ∩ range (𝓡∂ 2) from
      c.chart.extend_target]
    exact (𝓡∂ 2).uniqueDiffOn_preimage c.chart.open_target
  have hd := hf.continuousOn_fderivWithin huniq (by simp)
  have hgrad : ContinuousOn (gradientWithin f T) T :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn hd
  obtain ⟨B, hB⟩ := c.isCompact_coordinateClosure.exists_bound_of_continuousOn
    ((hf.continuousOn.prodMk hgrad).mono hK)
  refine ⟨hf.mono (hsub.trans hK), max 0 B, le_max_left .., fun q hq => ?_⟩
  have hn : T ∈ 𝓝 q := mem_of_superset (c.domain.isOpen.mem_nhds hq) (hsub.trans hK)
  have heq : gradientWithin f T q = ∇ f q := by
    unfold gradientWithin gradient
    rw [fderivWithin_of_mem_nhds hn]
  have hbq := (hB q (hsub hq)).trans (le_max_right 0 B)
  change ‖(f q, gradientWithin f T q)‖ ≤ _ at hbq
  rw [heq, Prod.norm_def, max_le_iff, Real.norm_eq_abs] at hbq
  exact hbq

omit [T2Space M] in
include hc in
theorem coordinateWeight_relativeSupport {d : RelativelyCompactSurfaceChart M}
    (hρ : tsupport ρ ⊆ d.source) :
    (c.domain : Set _) ∩ tsupport (ρ ∘ c.coordinates.symm) ⊆ c.overlapInterior d := by
  intro q hq
  have hdom := hq.1
  rw [← c.coordinates_image_source_interior hc] at hdom
  obtain ⟨x, hx, rfl⟩ := hdom
  have hsrc : x ∈ c.coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using c.source_subset hx.1
  have hs : (c.domain : Set _) ⊆ c.coordinates.target := by
    rw [← c.coordinates_image_source_interior hc]
    rintro _ ⟨y, hy, rfl⟩
    exact c.coordinates.map_source (by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using c.source_subset hy.1)
  have hcont : ContinuousAt c.coordinates.symm (c.coordinates x) :=
    (c.chart.continuousOn_extend_symm.mono hs _ hq.1).continuousAt
      (c.domain.isOpen.mem_nhds hq.1)
  have hsup : c.coordinates.symm (c.coordinates x) ∈ tsupport ρ :=
    by
      by_contra hz
      have hneigh := (isClosed_tsupport (f := ρ)).isOpen_compl.mem_nhds hz
      have hzero : ∀ᶠ y in 𝓝 (c.coordinates x), (ρ ∘ c.coordinates.symm) y = 0 :=
        (hcont.eventually hneigh).mono fun y hy => image_eq_zero_of_notMem_tsupport (f := ρ) hy
      exact (notMem_tsupport_iff_eventuallyEq.mpr hzero) hq.2
  rw [c.coordinates.left_inv hsrc] at hsup
  exact ⟨x, ⟨⟨hx.1, hρ hsup⟩, hx.2⟩, rfl⟩


include hc in
theorem smooth_subordinate_ambientCutoff
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hs : tsupport ψ ⊆ Metric.ball c.center.val c.radius) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (c.source.indicator (ψ ∘ c.coordinates)) ∧
      tsupport (c.source.indicator (ψ ∘ c.coordinates)) ⊆ c.source := by
  classical
  let K : Set (EuclideanHalfSpace 2) := Subtype.val ⁻¹' tsupport ψ
  have hKsub : K ⊆ c.chart.target := fun y hy =>
    c.closedBall_subset_target (Metric.ball_subset_closedBall (hs hy))
  have hK : IsCompact K := by
    refine IsCompact.of_isClosed_subset (s := Subtype.val ⁻¹' Metric.closedBall c.center.val c.radius) ?_ ((isClosed_tsupport (f := ψ)).preimage continuous_subtype_val)
      (fun _ hy => Metric.ball_subset_closedBall (hs hy))
    have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} :=
      isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)
    exact hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall _ _)
  let S := c.chart.symm '' K
  have hS : IsClosed S :=
    (hK.image_of_continuousOn (c.chart.symm.continuousOn.mono hKsub)).isClosed
  have hSsub : S ⊆ c.source := image_mono fun _ hy => hs hy
  let f := c.source.indicator (ψ ∘ c.coordinates)
  have hfsub : Function.support f ⊆ S := by
    intro x hx
    have hxc : x ∈ c.source := by
      by_contra h
      exact hx (indicator_of_notMem h _)
    have hxs := c.source_subset hxc
    have hne : ψ (c.coordinates x) ≠ 0 := by
      simpa only [f, indicator_of_mem hxc, Function.comp_apply, Function.mem_support] using hx
    exact ⟨c.chart x, subset_tsupport _ hne, c.chart.left_inv hxs⟩
  have ht : tsupport f ⊆ S := closure_minimal hfsub hS
  refine ⟨fun x => ?_, ht.trans hSsub⟩
  by_cases hx : x ∈ c.source
  · have hg : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (ψ ∘ c.coordinates) x :=
      hψ.contDiffAt.contMDiffAt.comp x
        (c.chart.contMDiffAt_extend (IsManifold.subset_maximalAtlas hc) (c.source_subset hx))
    apply hg.congr_of_eventuallyEq
    filter_upwards [c.isOpen_source.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  · have hg : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun _ : M => (0 : ℝ)) x :=
      contMDiffAt_const
    apply hg.congr_of_eventuallyEq
    exact notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hSsub (ht h)))

/-- A trimmed chart has an ambient cutoff equal to one on its inner
half-ball whose extension to the surface is smooth and supported in the
outer chart source. -/
theorem exists_surfaceChart_inner_cutoff
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (β : M → ℝ),
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Metric.ball c.center.val c.radius ∧
      (∀ q ∈ Metric.closedBall c.center.val (c.radius / 2), ψ q = 1) ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ β ∧ tsupport β ⊆ c.source ∧
      (∀ x ∈ c.source, β x = ψ (c.coordinates x)) ∧
      (∀ x ∈ c.innerSource, β x = 1) := by
  have hr := c.radius_pos
  let ψ : ContDiffBump c.center.val :=
    { rIn := c.radius / 2
      rOut := 3 * c.radius / 4
      rIn_pos := half_pos hr
      rIn_lt_rOut := by linarith }
  have hψ : tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ Metric.ball c.center.val c.radius := by
    rw [ψ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by change 3 * c.radius / 4 < c.radius; linarith)
  obtain ⟨hβ, hβsupp⟩ := c.smooth_subordinate_ambientCutoff hc ψ.contDiff hψ
  refine ⟨ψ, c.source.indicator (ψ ∘ c.coordinates), ψ.contDiff, ψ.hasCompactSupport,
    hψ, fun _ hq => ψ.one_of_mem_closedBall hq, hβ, hβsupp,
    fun _ hx => indicator_of_mem hx _, fun x hx => ?_⟩
  rw [indicator_of_mem (c.innerSource_subset_source hx)]
  apply ψ.one_of_mem_closedBall
  exact Metric.ball_subset_closedBall (c.mem_innerSource_iff.1 hx).2

end PLaplaceGenus.RelativelyCompactSurfaceChart
