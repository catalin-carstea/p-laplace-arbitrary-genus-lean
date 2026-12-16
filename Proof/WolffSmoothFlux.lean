module

public import Proof.WolffFluxRemainder
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

open Set Filter
open scoped Topology

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A smooth radial flux agrees on a neighborhood of every point whose
norm exceeds the prescribed cutoff radius. -/
theorem exists_smooth_radialPFlux_extension (p : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ J : E → E, ContDiff ℝ (⊤ : ℕ∞) J ∧
      ∀ x : E, r < ‖x‖ → J =ᶠ[𝓝 x] radialPFlux p := by
  let χ : ContDiffBump (0 : E) := ⟨r / 2, r, by positivity, by linarith⟩
  let J (x : E) := (1 - χ x) • radialPFlux p x
  refine ⟨J, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst x
      have hN : Metric.ball (0 : E) (r / 2) ∈ 𝓝 0 := Metric.ball_mem_nhds _ (by positivity)
      have hJ : J =ᶠ[𝓝 (0 : E)] fun _ => (0 : E) := by
        filter_upwards [hN] with x hx
        have hχ : χ x = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
        simp [J, hχ]
      exact contDiffAt_const.congr_of_eventuallyEq hJ
    · have hJ : ContDiffAt ℝ (⊤ : ℕ∞) (radialPFlux (E := E) p) x :=
        (contDiffOn_radialPFlux p).contDiffAt
          (isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hx))
      exact (contDiffAt_const.sub χ.contDiff.contDiffAt).smul hJ
  · intro x hx
    have hN : ∀ᶠ y in 𝓝 x, r < ‖y‖ := (isOpen_lt continuous_const continuous_norm).eventually_mem hx
    filter_upwards [hN] with y hy
    have hχ : χ y = 0 := χ.zero_of_le_dist (by simpa only [dist_zero_right] using hy.le)
    simp [J, hχ]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_smooth_radialPFlux_extension

end
