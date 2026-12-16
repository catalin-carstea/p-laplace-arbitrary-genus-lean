import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open MeasureTheory Set Filter
open scoped Topology

namespace PLaplaceGenus

/-- Rescaled derivative kernels recover the value of a continuous pairing at height zero. -/
theorem tendsto_setIntegral_rescaled_normal_kernel {k G : ℝ → ℝ}
    (hk : Measurable k) (hki : IntegrableOn k (Ioi (0 : ℝ)))
    (hk0 : ∀ s > 1, k s = 0) (hG : Measurable G) (hGc : ContinuousAt G 0) :
    Tendsto (fun n : ℕ => ∫ t in Ioi (0 : ℝ),
      (((n : ℝ) + 1) * k (((n : ℝ) + 1) * t)) * G t) atTop
      (𝓝 ((∫ s in Ioi (0 : ℝ), k s) * G 0)) := by
  let a : ℕ → ℝ := fun n => (n : ℝ) + 1
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hsmall : Tendsto (fun n => (a n)⁻¹) atTop (𝓝 0) := by
    simpa [a, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hrescale (n : ℕ) : (∫ t in Ioi (0 : ℝ), (a n * k (a n * t)) * G t) =
      ∫ s in Ioi (0 : ℝ), k s * G ((a n)⁻¹ * s) := by
    let F : ℝ → ℝ := fun s => k s * G ((a n)⁻¹ * s)
    have hcomp (t : ℝ) : a n • F (a n * t) = (a n * k (a n * t)) * G t := by
      dsimp [F]
      rw [← mul_assoc (a n)⁻¹, inv_mul_cancel₀ (ha n).ne', one_mul]
      ring
    calc
      _ = ∫ t in Ioi (0 : ℝ), a n • F (a n * t) := by simp_rw [hcomp]
      _ = a n • ∫ t in Ioi (0 : ℝ), F (a n * t) := integral_smul _ _
      _ = _ := by simpa only [mul_zero, F] using integral_comp_mul_left_Ioi' F 0 (ha n)
  simp_rw [show (fun n : ℕ => ∫ t in Ioi (0 : ℝ), (((n : ℝ) + 1) *
    k (((n : ℝ) + 1) * t)) * G t) = fun n => ∫ s in Ioi (0 : ℝ), k s * G ((a n)⁻¹ * s) from
      funext hrescale, ← integral_mul_const]
  have hball : ∀ᶠ x in 𝓝 (0 : ℝ), G x ∈ Metric.ball (G 0) 1 :=
    hGc (Metric.ball_mem_nhds _ zero_lt_one)
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.1 hball
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => ‖k s‖ * (‖G 0‖ + 1)) ?_ ?_ (hki.norm.mul_const _) ?_
  · exact Eventually.of_forall fun n => (hk.mul
      (hG.comp (measurable_const_mul ((a n)⁻¹)))).aestronglyMeasurable
  · filter_upwards [hsmall.eventually (gt_mem_nhds hδ)] with n hn
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioi (a := (0 : ℝ)))] with s hs
    by_cases hle : s ≤ 1
    · have hnonneg : 0 ≤ (a n)⁻¹ * s := mul_nonneg (inv_pos.mpr (ha n)).le (mem_Ioi.mp hs).le
      have hle' : (a n)⁻¹ * s ≤ (a n)⁻¹ :=
        mul_le_of_le_one_right (inv_pos.mpr (ha n)).le hle
      have hmem : (a n)⁻¹ * s ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
        exact hle'.trans_lt hn
      have hg : ‖G ((a n)⁻¹ * s)‖ ≤ ‖G 0‖ + 1 := by
        have hdiff : ‖G ((a n)⁻¹ * s) - G 0‖ < 1 := by
          have h : G ((a n)⁻¹ * s) ∈ Metric.ball (G 0) 1 := hδball hmem
          rwa [Metric.mem_ball, dist_eq_norm] at h
        have htri := norm_add_le (G ((a n)⁻¹ * s) - G 0) (G 0)
        rw [sub_add_cancel] at htri
        linarith
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hg (norm_nonneg _)
    · simp [hk0 s (lt_of_not_ge hle)]
  · exact Eventually.of_forall fun s => by
      have h' : Tendsto (fun n => (a n)⁻¹ * s) atTop (𝓝 0) := by
        simpa only [zero_mul] using hsmall.mul tendsto_const_nhds
      exact tendsto_const_nhds.mul ((show Tendsto G (𝓝 0) (𝓝 (G 0)) from hGc).comp h')

/-- An integrable bulk pairing vanishes when tested by a bounded cutoff
whose support shrinks to the boundary from the positive side. -/
theorem tendsto_integral_rescaled_height_cutoff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hbound : ∀ t, ‖χ t‖ ≤ 1) (hzero : ∀ t > 1, χ t = 0)
    {a : X → ℝ} (ha : Measurable a) (hae : ∀ᵐ x ∂μ, 0 < a x)
    {g : X → ℝ} (hg : Integrable g μ) :
    Tendsto (fun n : ℕ => ∫ x, χ (((n : ℝ) + 1) * a x) * g x ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero (α := X) (μ := μ) (G := ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖) ?_ ?_ hg.norm ?_
  · exact Eventually.of_forall fun n =>
      (hχ.comp (measurable_const.mul ha)).aestronglyMeasurable.mul hg.aestronglyMeasurable
  · exact Eventually.of_forall fun n => Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hbound _)
  · filter_upwards [hae] with x hx
    have hdiv : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * a x) atTop atTop := by
      have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
      exact hn.atTop_mul_const hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hdiv.eventually (eventually_gt_atTop 1)] with n hn
    simp [hzero _ hn]

/-- A cutoff equal to one at zero has total derivative mass minus one
on the positive half-line. -/
theorem integral_deriv_Ioi_of_zero_after_one {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hs : ∀ t > 1, deriv χ t = 0) (h1 : χ 1 = 0) (h0 : χ 0 = 1) :
    (∫ t in Ioi (0 : ℝ), deriv χ t) = -1 := by
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hz : ∀ᵐ t ∂ν, t ∉ Ioc (0 : ℝ) 1 → deriv χ t = 0 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    intro h
    exact hs t (lt_of_not_ge fun hle => h ⟨ht, hle⟩)
  calc
    _ = ∫ t in Ioc (0 : ℝ) 1, deriv χ t ∂ν :=
      (setIntegral_eq_integral_of_ae_compl_eq_zero hz).symm
    _ = ∫ t in (0 : ℝ)..1, deriv χ t := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      dsimp [ν]
      rw [Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.2 Ioc_subset_Ioi_self]
    _ = _ := by
      rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => hχ.differentiable one_ne_zero t)
        (hχ.continuous_deriv_one.intervalIntegrable _ _), h1, h0, zero_sub]

end PLaplaceGenus
