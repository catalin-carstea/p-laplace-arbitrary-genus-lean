import CauchyTransformModulusRadial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

open MeasureTheory Set Metric

namespace PLaplaceGenus

/-- The singular profile `r ↦ r^(-3/2)` cut off to `r ≤ ε`. -/
noncomputable def singProfile (ε : ℝ) : ℝ → ℝ :=
  (Iic ε).indicator (fun r : ℝ => r ^ (-(3 / 2 : ℝ)))

theorem singProfile_nonneg (ε : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ singProfile ε r := by
  unfold singProfile
  by_cases h : r ∈ Iic ε
  · rw [indicator_of_mem h]; exact Real.rpow_nonneg hr _
  · rw [indicator_of_notMem h]

private theorem mul_singProfile_eq {ε r : ℝ} (hr : 0 < r) (hrε : r ≤ ε) :
    r * singProfile ε r = r ^ (-(1 / 2 : ℝ)) := by
  unfold singProfile
  rw [indicator_of_mem (show r ∈ Iic ε from hrε)]
  have : r * r ^ (-(3 / 2 : ℝ)) = r ^ (1 + -(3 / 2 : ℝ)) := by
    rw [Real.rpow_add hr, Real.rpow_one]
  rw [this]; norm_num

private theorem mul_singProfile_eq_zero {ε r : ℝ} (hrε : ε < r) :
    r * singProfile ε r = 0 := by
  unfold singProfile
  rw [indicator_of_notMem (show r ∉ Iic ε from not_le.2 hrε)]; simp

theorem integrableOn_mul_singProfile (ε : ℝ) :
    IntegrableOn (fun r : ℝ => r * singProfile ε r) (Ioi 0) := by
  have h1 : IntegrableOn (fun r : ℝ => r * singProfile ε r) (Ioc 0 ε) := by
    have : IntegrableOn (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) (Ioc 0 ε) := by
      by_cases hε : 0 ≤ ε
      · have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ε)
          (r := -(1 / 2 : ℝ)) (by norm_num))
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hε).1 this
      · rw [Ioc_eq_empty (by linarith [not_le.1 hε])]; exact integrableOn_empty
    exact this.congr_fun (fun r hr => (mul_singProfile_eq hr.1 hr.2).symm) measurableSet_Ioc
  have h2 : IntegrableOn (fun r : ℝ => r * singProfile ε r) (Ioi ε) := by
    refine (integrableOn_zero (s := Ioi ε)).congr_fun (fun r hr => ?_) measurableSet_Ioi
    exact (mul_singProfile_eq_zero hr).symm
  refine (h1.union h2).mono_set ?_
  intro r hr
  by_cases h : r ≤ ε
  · exact Or.inl ⟨hr, h⟩
  · exact Or.inr (not_le.1 h)

theorem integral_mul_singProfile {ε : ℝ} (hε : 0 < ε) :
    ∫ r in Ioi (0 : ℝ), r * singProfile ε r = 2 * ε ^ (1 / 2 : ℝ) := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc 0 ε) measurableSet_Ioi
    Ioc_subset_Ioi_self]
  · rw [setIntegral_congr_fun measurableSet_Ioc
      (fun r hr => mul_singProfile_eq hr.1 hr.2)]
    rw [← intervalIntegral.integral_of_le hε.le, integral_rpow (Or.inl (by norm_num))]
    rw [Real.zero_rpow (by norm_num)]
    norm_num
    ring
  · intro r hr
    exact mul_singProfile_eq_zero (not_le.1 (fun h => hr.2 ⟨hr.1, h⟩))

theorem integrable_singProfile (ε : ℝ) (a : ℂ) :
    Integrable (fun z : ℂ => singProfile ε ‖z - a‖) :=
  radial_integrable_complex _ a (integrableOn_mul_singProfile ε)

theorem integral_singProfile {ε : ℝ} (hε : 0 < ε) (a : ℂ) :
    ∫ z : ℂ, singProfile ε ‖z - a‖ = 4 * Real.pi * ε ^ (1 / 2 : ℝ) := by
  rw [radial_integral_complex, integral_mul_singProfile hε]; ring

theorem column_pointwise {R : ℝ} (hR : 0 < R) (z w : ℂ) :
    ‖z - w‖ ^ (-(3 / 2 : ℝ)) ≤
      singProfile (2 * R) ‖z - w‖ + (2 * R) ^ (-(3 / 2 : ℝ)) := by
  have hn := singProfile_nonneg (2 * R) (norm_nonneg (z - w))
  by_cases h : ‖z - w‖ ≤ 2 * R
  · have : singProfile (2 * R) ‖z - w‖ = ‖z - w‖ ^ (-(3 / 2 : ℝ)) := by
      unfold singProfile; rw [indicator_of_mem (show _ ∈ Iic (2 * R) from h)]
    have hC : 0 ≤ (2 * R) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    linarith
  · have h' := not_le.1 h
    have : ‖z - w‖ ^ (-(3 / 2 : ℝ)) ≤ (2 * R) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) h'.le (by norm_num)
    linarith

theorem integrableOn_column (c : ℂ) {R : ℝ} (hR : 0 < R) (w : ℂ) :
    IntegrableOn (fun z : ℂ => ‖z - w‖ ^ (-(3 / 2 : ℝ))) (closedBall c R) := by
  have hG := integrable_singProfile (2 * R) w
  have hc : IntegrableOn (fun _ : ℂ => (2 * R) ^ (-(3 / 2 : ℝ))) (closedBall c R) :=
    integrableOn_const measure_closedBall_lt_top.ne
  refine Integrable.mono' (hG.integrableOn.add hc) ?_ ?_
  · exact (by fun_prop : Measurable fun z : ℂ => ‖z - w‖ ^ (-(3 / 2 : ℝ))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun z => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact column_pointwise hR z w

/-- Column bound: the integral over the ball of `‖z - w‖^(-3/2)` is bounded independently of `w`. -/
theorem column_bound (c : ℂ) {R : ℝ} (hR : 0 < R) (w : ℂ) :
    ∫ z in closedBall c R, ‖z - w‖ ^ (-(3 / 2 : ℝ)) ≤
      4 * Real.pi * (2 * R) ^ (1 / 2 : ℝ) + Real.pi * R ^ 2 * (2 * R) ^ (-(3 / 2 : ℝ)) := by
  set C : ℝ := (2 * R) ^ (-(3 / 2 : ℝ))
  have hC : 0 ≤ C := Real.rpow_nonneg (by linarith) _
  have hG := integrable_singProfile (2 * R) w
  have hle : ∫ z in closedBall c R, ‖z - w‖ ^ (-(3 / 2 : ℝ)) ≤
      ∫ z in closedBall c R, (singProfile (2 * R) ‖z - w‖ + C) := by
    refine integral_mono_of_nonneg ?_ ?_ ?_
    · exact Filter.Eventually.of_forall (fun z => Real.rpow_nonneg (norm_nonneg _) _)
    · exact hG.integrableOn.add (integrableOn_const measure_closedBall_lt_top.ne)
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_closedBall]
      exact Filter.Eventually.of_forall (fun z _ => column_pointwise hR z w)
  refine hle.trans ?_
  rw [integral_add (hG.integrableOn) (integrableOn_const measure_closedBall_lt_top.ne), setIntegral_const]
  have h1 : ∫ z in closedBall c R, singProfile (2 * R) ‖z - w‖ ≤
      ∫ z, singProfile (2 * R) ‖z - w‖ :=
    setIntegral_le_integral hG (Filter.Eventually.of_forall
      (fun z => singProfile_nonneg _ (norm_nonneg _)))
  rw [integral_singProfile (by linarith)] at h1
  have h2 : (volume : Measure ℂ).real (closedBall c R) = Real.pi * R ^ 2 := by
    rw [Measure.real, Complex.volume_closedBall]
    simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR.le, NNReal.coe_real_pi]
    ring
  rw [h2, smul_eq_mul]
  nlinarith

#print axioms column_bound

end PLaplaceGenus
