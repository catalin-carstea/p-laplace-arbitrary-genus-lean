import HalfSpaceSmoothExtension

noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace PLaplaceGenus.SurfaceExtension

open TauCeti.HalfSpaceExtension

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [HasContDiffBump (ℝ × E)]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A smooth germ within a flat half-space at its boundary has a single
smooth representative on an ambient neighborhood. -/
theorem exists_local_smoothExtension_halfSpace (f : ℝ × E → V)
    {U : Set (ℝ × E)} (hU : IsOpen U) (p : E) (hp : (0, p) ∈ U)
    (hf : ContDiffOn ℝ ∞ f (upperHalfSpace E ∩ U)) :
    ∃ g : ℝ × E → V, ContDiff ℝ ∞ g ∧
      ∀ᶠ z in 𝓝 ((0 : ℝ), p), 0 ≤ z.1 → g z = f z := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  let β : ContDiffBump ((0 : ℝ), p) :=
    { rIn := δ / 4
      rOut := δ / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hβU : tsupport β ⊆ U := by
    rw [β.tsupport_eq]
    intro z hz
    apply hsub
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by dsimp [β]; linarith)
  let F : ℝ × E → V := fun z ↦ β z • f z
  have hF : ContDiffOn ℝ ∞ F (upperHalfSpace E) := by
    intro z hz
    by_cases hzβ : z ∈ tsupport β
    · have hloc := (contDiffWithinAt_inter (hU.mem_nhds (hβU hzβ))).mp
        (hf z ⟨hz, hβU hzβ⟩)
      exact β.contDiffAt.contDiffWithinAt.smul hloc
    · have hzero : ContDiffAt ℝ ∞ F z := by
        apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hzβ] with y hy
        simp only [F, hy, Pi.zero_apply, zero_smul]
      exact hzero.contDiffWithinAt
  let K := Prod.snd '' tsupport β
  have hK : IsCompact K := β.hasCompactSupport.image continuous_snd
  have hsupp (x : E) (hx : x ∉ K) (t : ℝ) : F (t, x) = 0 := by
    have hn : (t, x) ∉ tsupport β := fun h ↦ hx ⟨(t, x), h, rfl⟩
    have hz := image_eq_zero_of_notMem_tsupport hn
    simp [F, hz]
  obtain ⟨g, hg, heq⟩ := exists_smoothExtension_halfSpace_of_tangentialSupport F hF hK
    (fun x hx t _ ↦ hsupp x hx t)
  refine ⟨g, hg, ?_⟩
  filter_upwards [ball_mem_nhds ((0 : ℝ), p) β.rIn_pos] with z hz htime
  rw [heq (mem_upperHalfSpace.mpr htime)]
  dsimp only [F]
  rw [β.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.exists_local_smoothExtension_halfSpace
