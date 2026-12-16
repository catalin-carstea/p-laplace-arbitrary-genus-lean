import TauCeti.Analysis.Sobolev.Trace.Reflection.HalfSpace
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section

open Filter Set Metric
open scoped Topology ContDiff

namespace PLaplaceGenus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [HasContDiffBump (ℝ × E)]

/-- On one fixed smaller half-space neighborhood, a smooth chart field has
globally Lipschitz ambient extensions of every finite positive order. -/
theorem exists_halfSpaceFixedExtension (f : ℝ × E → F)
    {U : Set (ℝ × E)} (hU : IsOpen U) {p : E} (hp : (0, p) ∈ U)
    (hf : ContDiffOn ℝ ∞ f (TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ U)) :
    ∃ r : ℝ, 0 < r ∧ ball (0, p) r ⊆ U ∧
      ∀ k : ℕ, ∃ g : ℝ × E → F, ∃ K, LipschitzWith K g ∧
        ContDiff ℝ (k + 1 : ℕ) g ∧
        EqOn g f (TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ ball (0, p) r) := by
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
  refine ⟨β.rIn, β.rIn_pos, ?_, ?_⟩
  · intro z hz
    exact hsub ((mem_ball.mp hz).trans (by dsimp [β]; linarith))
  · intro k
    let f₀ : ℝ × E → F := fun z ↦ β z • f z
    have hf₀ : ContDiffOn ℝ (k + 1 : ℕ) f₀ (TauCeti.HalfSpaceExtension.upperHalfSpace E) := by
      intro z hz
      by_cases hzβ : z ∈ tsupport β
      · have hlocal : ContDiffWithinAt ℝ (k + 1 : ℕ) f (TauCeti.HalfSpaceExtension.upperHalfSpace E) z :=
          (contDiffWithinAt_inter (hU.mem_nhds (hβU hzβ))).mp
            ((hf z ⟨hz, hβU hzβ⟩).of_le (by simp))
        exact β.contDiffAt.contDiffWithinAt.smul hlocal
      · have hzero : ContDiffAt ℝ (k + 1 : ℕ) f₀ z := by
          apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hzβ] with y hy
          simp only [f₀, hy, Pi.zero_apply, zero_smul]
        exact hzero.contDiffWithinAt
    obtain ⟨g, hg, heq⟩ := TauCeti.HalfSpaceExtension.exists_contDiff_extension_halfSpace (k + 1) f₀ hf₀
    let g₀ : ℝ × E → F := fun z ↦ β z • g z
    have hgs : ContDiff ℝ (k + 1 : ℕ) g₀ := β.contDiff.smul hg
    have hgc : HasCompactSupport g₀ :=
      β.hasCompactSupport.smul_right
    obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgc hgs (by simp)
    refine ⟨g₀, K, hK, hgs, ?_⟩
    intro z hz
    have hone := β.one_of_mem_closedBall (ball_subset_closedBall hz.2)
    simp only [g₀, heq hz.1, f₀, hone, one_smul]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_halfSpaceFixedExtension
