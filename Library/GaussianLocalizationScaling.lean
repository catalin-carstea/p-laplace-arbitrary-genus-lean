import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Filter Topology Set Metric

namespace PLaplaceGenus

theorem integrable_exp_neg_norm_pow (D : ℕ) (hD : 1 ≤ D) :
    Integrable (fun w : ℂ => Real.exp (-‖w‖ ^ (2 * D))) (volume : Measure ℂ) := by
  have h := (integrable_fun_norm_addHaar (volume : Measure ℂ)
    (f := fun y : ℝ => Real.exp (-y ^ (2 * D)))).2
  apply h
  have hp : (0 : ℝ) < ((2 * D : ℕ) : ℝ) := by positivity
  have h2 := integrableOn_rpow_mul_exp_neg_rpow (p := ((2 * D : ℕ) : ℝ)) (s := 1)
    (by norm_num) hp
  refine h2.congr_fun ?_ measurableSet_Ioi
  intro y hy
  simp only [Complex.finrank_real_complex, smul_eq_mul, Real.rpow_natCast, Real.rpow_one]
  norm_num

theorem integral_exp_neg_norm_pow_pos (D : ℕ) (hD : 1 ≤ D) :
    0 < ∫ w : ℂ, Real.exp (-‖w‖ ^ (2 * D)) := by
  rw [integral_pos_iff_support_of_nonneg (fun w => (Real.exp_pos _).le)
    (integrable_exp_neg_norm_pow D hD)]
  have : Function.support (fun w : ℂ => Real.exp (-‖w‖ ^ (2 * D))) = univ := by
    ext w; simp [(Real.exp_pos _).ne']
  rw [this]
  simp

theorem gaussian_scaling_limit (D : ℕ) (hD : 1 ≤ D) {r : ℝ} (hr : 0 < r) (g : ℂ → ℂ)
    (hg : ContinuousOn g (closedBall 0 r)) :
    Tendsto (fun lam : ℝ => lam ^ ((2 : ℝ) / D) •
        ∫ z in ball (0 : ℂ) r, Real.exp (-(lam ^ 2 * ‖z‖ ^ (2 * D))) • g z)
      atTop (𝓝 ((∫ w : ℂ, Real.exp (-‖w‖ ^ (2 * D))) • g 0)) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z ∈ closedBall (0 : ℂ) r, ‖g z‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hg
    exact ⟨M, hM⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self hr.le))
  set a : ℝ → ℝ := fun lam => lam ^ (-(1 / (D : ℝ))) with ha
  have apos : ∀ lam : ℝ, 0 < lam → 0 < a lam := fun lam h => Real.rpow_pos_of_pos h _
  have ha2D : ∀ lam : ℝ, 0 < lam → lam ^ 2 * (a lam) ^ (2 * D) = 1 := by
    intro lam hlam
    simp only [ha]
    rw [← Real.rpow_natCast (lam ^ (-(1 / (D : ℝ)))) (2 * D), ← Real.rpow_mul hlam.le,
      ← Real.rpow_natCast lam 2, ← Real.rpow_add hlam]
    have : -(1 / (D : ℝ)) * ((2 * D : ℕ) : ℝ) = -2 := by
      push_cast; field_simp
    rw [this]; norm_num
  have haa : ∀ lam : ℝ, 0 < lam → lam ^ ((2 : ℝ) / D) * (a lam) ^ 2 = 1 := by
    intro lam hlam
    simp only [ha]
    rw [← Real.rpow_natCast (lam ^ (-(1 / (D : ℝ)))) 2, ← Real.rpow_mul hlam.le,
      ← Real.rpow_add hlam]
    have : (2 : ℝ) / D + -(1 / (D : ℝ)) * ((2 : ℕ) : ℝ) = 0 := by
      push_cast; field_simp; ring
    rw [this]; simp
  have ha0 : Tendsto a atTop (𝓝 0) := by
    simp only [ha]
    exact tendsto_rpow_neg_atTop (by positivity)
  let F : ℝ → ℂ → ℂ := fun lam w =>
    (ball (0 : ℂ) (r / a lam)).indicator (fun w : ℂ => Real.exp (-‖w‖ ^ (2 * D)) • g (a lam • w)) w
  have hint : ∀ lam : ℝ, 0 < lam →
      lam ^ ((2 : ℝ) / D) • ∫ z in ball (0 : ℂ) r, Real.exp (-(lam ^ 2 * ‖z‖ ^ (2 * D))) • g z
        = ∫ w, F lam w := by
    intro lam hlam
    rw [← integral_indicator measurableSet_ball]
    have h1 := Measure.integral_comp_smul (volume : Measure ℂ)
      ((ball (0 : ℂ) r).indicator (fun z : ℂ => Real.exp (-(lam ^ 2 * ‖z‖ ^ (2 * D))) • g z))
      (a lam)
    have h2 : ∀ w : ℂ, (ball (0 : ℂ) r).indicator
        (fun z : ℂ => Real.exp (-(lam ^ 2 * ‖z‖ ^ (2 * D))) • g z) (a lam • w) = F lam w := by
      intro w
      have hap := apos lam hlam
      have hmem : a lam • w ∈ ball (0 : ℂ) r ↔ w ∈ ball (0 : ℂ) (r / a lam) := by
        simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hap.le]
        rw [lt_div_iff₀ hap, mul_comm]
      by_cases hw : w ∈ ball (0 : ℂ) (r / a lam)
      · simp only [F]
        rw [indicator_of_mem (hmem.2 hw), indicator_of_mem hw]
        congr 3
        rw [norm_smul, Real.norm_of_nonneg hap.le, mul_pow, ← mul_assoc, ha2D lam hlam, one_mul]
      · simp only [F]
        rw [indicator_of_notMem (fun h => hw (hmem.1 h)), indicator_of_notMem hw]
    simp_rw [h2] at h1
    rw [Complex.finrank_real_complex] at h1
    have hap := apos lam hlam
    have hJ : ∫ x, (ball (0 : ℂ) r).indicator
        (fun z : ℂ => Real.exp (-(lam ^ 2 * ‖z‖ ^ (2 * D))) • g z) x
          = (a lam) ^ 2 • ∫ w, F lam w := by
      rw [h1, abs_of_pos (by positivity), smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [hJ, smul_smul, haa lam hlam, one_smul]
  have hlim : Tendsto (fun lam : ℝ => ∫ w, F lam w) atTop
      (𝓝 (∫ w : ℂ, Real.exp (-‖w‖ ^ (2 * D)) • g 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun w : ℂ => M * Real.exp (-‖w‖ ^ (2 * D))) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with lam hlam
      have hap := apos lam hlam
      have hc : ContinuousOn (fun w : ℂ => Real.exp (-‖w‖ ^ (2 * D)) • g (a lam • w))
          (ball (0 : ℂ) (r / a lam)) := by
        have hsub : MapsTo (fun w : ℂ => a lam • w) (ball (0 : ℂ) (r / a lam))
            (closedBall (0 : ℂ) r) := by
          intro w hw
          have := mem_ball_zero_iff.1 hw
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hap.le]
          rw [lt_div_iff₀ hap] at this
          nlinarith
        exact (by fun_prop : Continuous fun w : ℂ => Real.exp (-‖w‖ ^ (2 * D))).continuousOn.smul
          (hg.comp (by fun_prop : Continuous fun w : ℂ => a lam • w).continuousOn hsub)
      exact (aestronglyMeasurable_indicator_iff measurableSet_ball).2
        (hc.aestronglyMeasurable measurableSet_ball)
    · filter_upwards [eventually_gt_atTop 0] with lam hlam
      refine Eventually.of_forall fun w => ?_
      have hap := apos lam hlam
      simp only [F]
      by_cases hw : w ∈ ball (0 : ℂ) (r / a lam)
      · rw [indicator_of_mem hw, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have : ‖g (a lam • w)‖ ≤ M := by
          apply hM
          have := mem_ball_zero_iff.1 hw
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hap.le]
          rw [lt_div_iff₀ hap] at this
          nlinarith
        rw [mul_comm M]
        exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      · rw [indicator_of_notMem hw]
        simp only [norm_zero]
        exact mul_nonneg hM0 (Real.exp_pos _).le
    · exact (integrable_exp_neg_norm_pow D hD).const_mul M
    · refine Eventually.of_forall fun w => ?_
      have hev : ∀ᶠ lam in atTop, F lam w = Real.exp (-‖w‖ ^ (2 * D)) • g (a lam • w) := by
        have h1 : ∀ᶠ lam in atTop, a lam * ‖w‖ < r := by
          have : Tendsto (fun lam => a lam * ‖w‖) atTop (𝓝 (0 * ‖w‖)) := ha0.mul_const _
          rw [zero_mul] at this
          exact this.eventually (gt_mem_nhds hr)
        filter_upwards [h1, eventually_gt_atTop 0] with lam h1 hlam
        have hap := apos lam hlam
        simp only [F]
        rw [indicator_of_mem]
        rw [mem_ball_zero_iff, lt_div_iff₀ hap, mul_comm]; exact h1
      refine Tendsto.congr' (EventuallyEq.symm hev) ?_
      have hcont : ContinuousAt g 0 := hg.continuousAt (closedBall_mem_nhds 0 hr)
      have h0 : Tendsto (fun lam => a lam • w) atTop (𝓝 0) := by
        have := ha0.smul_const w
        rwa [zero_smul] at this
      exact (hcont.tendsto.comp h0).const_smul _
  refine Tendsto.congr' ?_ (by rwa [integral_smul_const] at hlim)
  filter_upwards [eventually_gt_atTop 0] with lam hlam
  exact (hint lam hlam).symm

#print axioms integrable_exp_neg_norm_pow
#print axioms integral_exp_neg_norm_pow_pos
#print axioms gaussian_scaling_limit

end PLaplaceGenus
