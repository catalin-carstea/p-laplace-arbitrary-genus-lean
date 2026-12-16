import SurfaceScalarExtensionSmooth
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

noncomputable section

open Set Filter Metric Function Topology
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceExtension

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [HasContDiffBump E] [TopologicalSpace N] [T2Space N]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

/-- A smooth ambient chart can be read by a global smooth function near
its center, using a bump with compact support in the chart target. -/
theorem exists_globalChartGerm (x : N) :
    ∃ (F : N → E) (U : Set N), IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt E x).source ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ F ∧ EqOn F (chartAt E x) U := by
  classical
  let c := chartAt E x
  have hx : x ∈ c.source := mem_chart_source E x
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source hx))
  let β : ContDiffBump (c x) :=
    { rIn := δ / 4
      rOut := δ / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hβ : closedBall (c x) β.rOut ⊆ c.target := by
    intro z hz
    apply hsub
    exact (Metric.mem_closedBall.mp hz).trans_lt (by dsimp [β]; linarith)
  let K := c.symm '' closedBall (c x) β.rOut
  have hK : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    (c.continuousOn_symm.mono hβ)).isClosed
  have hKs : K ⊆ c.source := by
    rintro y ⟨z, hz, rfl⟩
    exact c.map_target (hβ hz)
  let F (y : N) : E := if y ∈ c.source then β (c y) • c y else 0
  have hFzero {y : N} (hy : y ∉ K) : F y = 0 := by
    by_cases hyc : y ∈ c.source
    · have hnot : c y ∉ tsupport β := by
        rw [β.tsupport_eq]
        exact fun hz ↦ hy ⟨c y, hz, c.left_inv hyc⟩
      simp only [F, ite_eq_left hyc, image_eq_zero_of_notMem_tsupport hnot, zero_smul]
    · simp only [F, ite_eq_right hyc]
  let U := c.source ∩ c ⁻¹' ball (c x) β.rIn
  refine ⟨F, U, c.isOpen_inter_preimage isOpen_ball, ⟨hx, mem_ball_self β.rIn_pos⟩,
    inter_subset_left, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ K
    · have hcy : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c y :=
        contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds (hKs hy))
      have hprod := ((β.contDiff.contMDiff.contMDiffAt).comp y hcy).smul hcy
      refine (hprod.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [c.open_source.mem_nhds (hKs hy)] with z hz
      rw [show F z = β (c z) • c z by simp only [F, ite_eq_left hz]]
      rfl
    · refine ((contMDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hK.isOpen_compl.mem_nhds hy] with z hz
      exact hFzero hz
  · intro y hy
    simp only [F, ite_eq_left hy.1, β.one_of_mem_closedBall (ball_subset_closedBall hy.2), one_smul]
    rfl

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.exists_globalChartGerm
