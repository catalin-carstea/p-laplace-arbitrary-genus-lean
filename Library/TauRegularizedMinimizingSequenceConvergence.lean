import TauUniformConvexMinimizingConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Filter Set
open scoped Topology

noncomputable section

namespace PLaplaceGenus

set_option maxHeartbeats 2400000 in
/-- The minimizers of the regularized energies converge strongly after
a vanishing translation of their affine classes, provided the
unregularized comparison error tends to zero. -/
theorem tendsto_of_regularized_minimizing_comparison
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]
    {x : E} {u recover shift : ℕ → E} {err : ℕ → ℝ} {p : ℝ} (hp : 0 < p)
    (hRec : Tendsto recover atTop (𝓝 x))
    (hShift : Tendsto shift atTop (𝓝 0)) (hErr : Tendsto err atTop (𝓝 0))
    (hComp : ∀ n, ‖u n‖ ^ p ≤ ‖recover n‖ ^ p + err n)
    (hLower : ∀ n, ‖x‖ ≤ ‖u n + shift n‖)
    (hMid : ∀ n, ‖x‖ ≤ ‖(1 / 2 : ℝ) • ((u n + shift n) + x)‖) :
    Tendsto u atTop (𝓝 x) := by
  let F := fun n => ‖recover n‖ ^ p + err n
  have hF₀ (n : ℕ) : 0 ≤ F n := (Real.rpow_nonneg (norm_nonneg _) _).trans (hComp n)
  have hCont (r : ℝ) (hr : 0 < r) : Continuous (fun y : ℝ => y ^ r) :=
    continuous_id.rpow_const (fun _ => Or.inr hr.le)
  have hF : Tendsto F atTop (𝓝 (‖x‖ ^ p)) := by
    have h := ((hCont p hp).continuousAt.tendsto.comp hRec.norm).add hErr
    change Tendsto F atTop (𝓝 (‖x‖ ^ p + 0)) at h
    simpa only [add_zero] using h
  have hFP : Tendsto (fun n => F n ^ p⁻¹) atTop (𝓝 ‖x‖) := by
    have h := (hCont p⁻¹ (inv_pos.mpr hp)).continuousAt.tendsto.comp hF
    have hx : (‖x‖ ^ p) ^ p⁻¹ = ‖x‖ := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp.ne', Real.rpow_one]
    rwa [hx] at h
  have hU : Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖x‖) := by
    have hLo : Tendsto (fun n => ‖x‖ - ‖shift n‖) atTop (𝓝 ‖x‖) := by
      simpa only [norm_zero, sub_zero] using tendsto_const_nhds.sub hShift.norm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hLo hFP ?_ ?_
    · intro n
      have h := (hLower n).trans (norm_add_le (u n) (shift n))
      linarith only [h]
    · intro n
      have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (hComp n) (inv_nonneg.mpr hp.le)
      rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp.ne', Real.rpow_one] at h
      exact h
  let t := fun n => u n + shift n
  have ht : Tendsto (fun n => ‖t n‖) atTop (𝓝 ‖x‖) := by
    have hHi : Tendsto (fun n => ‖u n‖ + ‖shift n‖) atTop (𝓝 ‖x‖) := by
      simpa only [norm_zero, add_zero] using hU.add hShift.norm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hHi hLower
      (fun n => norm_add_le _ _)
  have hmin := tendsto_of_norm_minimizing_midpoints ht hLower hMid
  have h := hmin.sub hShift
  have hUeq : (fun n => t n - shift n) = u := by funext n; exact add_sub_cancel_right _ _
  rwa [hUeq, sub_zero] at h

end PLaplaceGenus

#print axioms PLaplaceGenus.tendsto_of_regularized_minimizing_comparison
