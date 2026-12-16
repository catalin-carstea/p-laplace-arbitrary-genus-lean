import Proof.WolffCellPointwiseEstimate

open Filter Set MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

/-- Integrated H² reduction: the second derivative is controlled in L² by
the forcing and the H¹ components of a smooth solution. -/
theorem cell_second_derivative_L2_reduction {p : ℝ} (hp : 1 < p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u F : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) u → Continuous F →
      (∀ s, cellOperator hp u s = F s) →
      (∫ s in (0 : ℝ)..period p, (deriv (deriv u) s) ^ 2) ≤
        K * ((∫ s in (0 : ℝ)..period p, F s ^ 2) +
          (∫ s in (0 : ℝ)..period p, deriv u s ^ 2) +
          (∫ s in (0 : ℝ)..period p, u s ^ 2)) := by
  obtain ⟨C, hC, hpoint⟩ := cell_second_derivative_pointwise_bound hp
  refine ⟨3 * C ^ 2, by positivity, fun u F hu hF hsol => ?_⟩
  have hu₁ := (contDiff_infty_iff_deriv.mp hu).2
  have hu₂ := (contDiff_infty_iff_deriv.mp hu₁).2
  have hFi : IntervalIntegrable (fun s => F s ^ 2) volume 0 (period p) := (hF.pow 2).intervalIntegrable _ _
  have hUi : IntervalIntegrable (fun s => u s ^ 2) volume 0 (period p) := (hu.continuous.pow 2).intervalIntegrable _ _
  have hU₁i : IntervalIntegrable (fun s => deriv u s ^ 2) volume 0 (period p) := (hu₁.continuous.pow 2).intervalIntegrable _ _
  have hU₂i : IntervalIntegrable (fun s => deriv (deriv u) s ^ 2) volume 0 (period p) := (hu₂.continuous.pow 2).intervalIntegrable _ _
  have hsum : IntervalIntegrable (fun s => 3 * C ^ 2 * (F s ^ 2 + deriv u s ^ 2 + u s ^ 2)) volume 0 (period p) :=
    ((hFi.add hU₁i).add hUi).const_mul _
  calc
    _ ≤ ∫ s in (0 : ℝ)..period p, 3 * C ^ 2 * (F s ^ 2 + deriv u s ^ 2 + u s ^ 2) := by
      apply intervalIntegral.integral_mono_on (period_pos hp).le hU₂i hsum
      intro s hs
      have h := hpoint u F hu hsol s hs
      have hs0 : 0 ≤ |F s| + |deriv u s| + |u s| := by positivity
      have hsquared := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hC hs0)).2 h
      have hthree : (|F s| + |deriv u s| + |u s|) ^ 2 ≤
          3 * (F s ^ 2 + deriv u s ^ 2 + u s ^ 2) := by
        nlinarith [sq_nonneg (|F s| - |deriv u s|), sq_nonneg (|F s| - |u s|),
          sq_nonneg (|deriv u s| - |u s|), sq_abs (F s), sq_abs (deriv u s), sq_abs (u s)]
      have hm := mul_le_mul_of_nonneg_left hthree (sq_nonneg C)
      nlinarith [sq_abs (deriv (deriv u) s)]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hFi.add hU₁i) hUi,
        intervalIntegral.integral_add hFi hU₁i]

#print axioms cell_second_derivative_L2_reduction
end PLaplaceGenus.Wolff
