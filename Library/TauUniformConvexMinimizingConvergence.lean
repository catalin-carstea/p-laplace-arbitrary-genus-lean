import Mathlib.Analysis.Convex.Uniform
import Mathlib.Tactic.Linarith

open Filter Set Metric
open scoped Topology

noncomputable section

namespace PLaplaceGenus

/-- Norm-minimizing sequences converge strongly to a given minimizer in a
uniformly convex space when their midpoints with the minimizer are feasible. -/
theorem tendsto_of_norm_minimizing_midpoints
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]
    {u : ℕ → E} {x : E} (hnorm : Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖x‖))
    (hx : ∀ n, ‖x‖ ≤ ‖u n‖)
    (hmid : ∀ n, ‖x‖ ≤ ‖(1 / 2 : ℝ) • (u n + x)‖) :
    Tendsto u atTop (𝓝 x) := by
  by_cases hz : x = 0
  · subst x
    simpa only [norm_zero, ← tendsto_zero_iff_norm_tendsto_zero] using hnorm
  have hm : 0 < ‖x‖ := norm_pos_iff.2 hz
  let R : ℝ := ‖x‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hUC⟩ := exists_forall_closed_ball_dist_add_le_two_sub E (div_pos hε hR)
  have hN₁ : ∀ᶠ n in atTop, ‖u n‖ < R := hnorm.eventually
    (gt_mem_nhds (show ‖x‖ < R by dsimp [R]; linarith))
  have hN₂ : ∀ᶠ n in atTop, ‖u n‖ < ‖x‖ + ‖x‖ * δ / 2 := hnorm.eventually
    (gt_mem_nhds (by nlinarith only [mul_pos hm hδ]))
  filter_upwards [hN₁, hN₂] with n hn hn₂
  by_contra! hdist
  let t := ‖u n‖
  have ht : 0 < t := hm.trans_le (hx n)
  have ht₁ : t⁻¹ * t = 1 := inv_mul_cancel₀ ht.ne'
  let w := t⁻¹ • u n
  let z := t⁻¹ • x
  have hw : ‖w‖ ≤ 1 := by
    change ‖t⁻¹ • u n‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    exact ht₁.le
  have hz' : ‖z‖ ≤ 1 := by
    change ‖t⁻¹ • x‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    exact (mul_le_mul_of_nonneg_left (hx n) (inv_nonneg.mpr ht.le)).trans_eq ht₁
  have hWZ : ε / R ≤ ‖w - z‖ := by
    change _ ≤ ‖t⁻¹ • u n - t⁻¹ • x‖
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), ← dist_eq_norm]
    calc
      _ ≤ ε / t := div_le_div_of_nonneg_left hε.le ht hn.le
      _ ≤ _ := by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr ht.le)
  have hsum := hUC hw hz' hWZ
  change ‖t⁻¹ • u n + t⁻¹ • x‖ ≤ 2 - δ at hsum
  rw [← smul_add, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum ht.le
  rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at hmul
  have hmid' := hmid n
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))] at hmid'
  have hδt : ‖x‖ * δ ≤ t * δ := mul_le_mul_of_nonneg_right (hx n) hδ.le
  change t < ‖x‖ + ‖x‖ * δ / 2 at hn₂
  nlinarith only [hmul, hmid', hδt, hn₂]

end PLaplaceGenus

#print axioms PLaplaceGenus.tendsto_of_norm_minimizing_midpoints
