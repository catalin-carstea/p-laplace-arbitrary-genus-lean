import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Filter Set
open scoped ContDiff Topology BigOperators

namespace PLaplaceGenus.Wolff

/-- A smooth reciprocal on the real line, agreeing with the ordinary
reciprocal away from a prescribed neighborhood of zero. -/
theorem exists_smooth_reciprocal {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) c ∧ ∀ x, r ≤ ‖x‖ → c x = x⁻¹ := by
  let χ : ContDiffBump (0 : ℝ) := ⟨r/2, r, by positivity, by linarith⟩
  let c (x : ℝ) := (1 - χ x) * x⁻¹
  refine ⟨c, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst x
      have he : c =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < r/2 by positivity)] with y hy
        simp [c, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
      exact contDiffAt_const.congr_of_eventuallyEq he
    exact (contDiffAt_const.sub χ.contDiff.contDiffAt).mul (contDiffAt_id.inv hx)
  · intro x hx
    have hχ : χ x = 0 := χ.zero_of_le_dist (by simpa only [dist_zero_right] using hx)
    simp [c,hχ]

/-- Smooth normalization preserves the order of a vanishing residual jet. -/
theorem iteratedDeriv_mul_eq_zero_of_right_jet
    {f g : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (hzero : ∀ j ≤ n, iteratedDeriv j g x = 0) :
    iteratedDeriv n (fun h => f h * g h) x = 0 := by
  rw [iteratedDeriv_fun_mul hf hg]
  apply Finset.sum_eq_zero
  intro j _
  rw [hzero (n-j) (Nat.sub_le ..), mul_zero]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_smooth_reciprocal
#print axioms PLaplaceGenus.Wolff.iteratedDeriv_mul_eq_zero_of_right_jet
