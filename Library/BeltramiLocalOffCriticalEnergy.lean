import BeltramiWeightedEnergy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.L2Space

open Filter Set Function MeasureTheory Metric
open scoped ContDiff ENNReal Topology

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

private theorem complexOperator_sq_norm_le_partial_energy (D : E →L[ℝ] ℂ) :
    ‖D‖ ^ 2 ≤ 2 * (‖D (e 0)‖ ^ 2 + ‖D (e 1)‖ ^ 2) := by
  have h₁ : ‖D‖ ≤ ‖D (e 0)‖ + ‖D (e 1)‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    have h₀ := congrArg D (e.sum_repr x)
    have hread : D x = x 0 • D (e 0) + x 1 • D (e 1) := by
      simpa only [EuclideanSpace.basisFun_repr, Fin.sum_univ_two, map_add, map_smul] using h₀.symm
    rw [hread]
    calc
      _ ≤ ‖x 0 • D (e 0)‖ + ‖x 1 • D (e 1)‖ := norm_add_le _ _
      _ = ‖x 0‖ * ‖D (e 0)‖ + ‖x 1‖ * ‖D (e 1)‖ := by simp only [norm_smul]
      _ ≤ ‖x‖ * ‖D (e 0)‖ + ‖x‖ * ‖D (e 1)‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x 0) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x 1) (norm_nonneg _))
      _ = _ := by ring
  calc
    _ ≤ (‖D (e 0)‖ + ‖D (e 1)‖) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 h₁
    _ ≤ _ := by nlinarith [sq_nonneg (‖D (e 0)‖ - ‖D (e 1)‖)]

set_option maxHeartbeats 3500000 in
/-- The classical differential has finite square energy near every
point, measured on the nonzero set. The critical set may be arbitrary.
The regularity required off that set is C² for the complex field. -/
theorem exists_memLp_fderiv_off_zero_of_Wirtinger_inequality
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℂ} (hf : ContinuousOn f Ω)
    (hC : ∀ x ∈ Ω, f x ≠ 0 → ContDiffAt ℝ 2 f x)
    {k d : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (hd : 0 ≤ d)
    (hI : ∀ x ∈ Ω, f x ≠ 0 → ‖chartWirtingerBarZ f x‖ ≤
      k * ‖chartWirtingerZ f x‖ + d * ‖f x‖) :
    ∀ x ∈ Ω, ∃ r > 0, closedBall x r ⊆ Ω ∧
      MemLp (fderiv ℝ f) 2 ((volume : Measure E).restrict {y | y ∈ ball x r ∧ f y ≠ 0}) := by
  intro x hx
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.1 (hΩ.mem_nhds hx)
  let φ : ContDiffBump x := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let r := R / 4
  have hrc : closedBall x r ⊆ Ω :=
    (closedBall_subset_ball (show r < R by dsimp [r]; linarith)).trans hsub
  have hφΩ : tsupport (φ : E → ℝ) ⊆ Ω := by
    rw [φ.tsupport_eq]
    exact (closedBall_subset_ball (show R / 2 < R by linarith)).trans hsub
  obtain ⟨M, hM, hMb⟩ := exists_uniform_radialBeltramiWeightedEnergy_le hΩ hf hC hk hk1 hd
    hI φ.contDiff φ.hasCompactSupport hφΩ
  refine ⟨r, by dsimp [r]; positivity, hrc, ?_⟩
  let P := {y | y ∈ ball x r ∧ f y ≠ 0}
  have hPΩ : P ⊆ Ω := fun _ hy => hrc (ball_subset_closedBall hy.1)
  have hPo : IsOpen P := by
    have hEq : P = ball x r ∩ f ⁻¹' ({0} : Set ℂ)ᶜ := by ext y; simp [P]
    rw [hEq]
    exact (hf.mono (ball_subset_closedBall.trans hrc)).isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
  let μ := (volume : Measure E).restrict P
  have hp : ContDiffOn ℝ 2 f P :=
    fun y hy => (hC y (hPΩ hy) hy.2).contDiffWithinAt
  have hdC := hp.continuousOn_fderiv_of_isOpen hPo (by norm_num)
  have hDmeas : AEStronglyMeasurable (fderiv ℝ f) μ := hdC.aestronglyMeasurable hPo.measurableSet
  have hEc : ContinuousOn (chartComplexSquaredGradient f) P := by
    have hh (i : Fin 2) : ContinuousOn (fun y => ‖fderiv ℝ f y (e i)‖ ^ 2) P :=
      (hdC.clm_apply continuousOn_const).norm.pow 2
    exact (hh 0).add (hh 1)
  let ε (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hε (n : ℕ) : 0 < ε n := by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  let H (n : ℕ) (y : E) : ℝ :=
    (φ y) ^ 2 * radialBeltramiJacobianFactor (ε n) (‖f y‖ ^ 2) * chartComplexSquaredGradient f y
  have hHc (n : ℕ) : ContinuousOn (H n) P := by
    have hρ : Continuous (radialBeltramiJacobianFactor (ε n)) := by
      have h := (contDiff_radialBeltramiCutoff (ε n)).of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
      exact h.continuous.mul (h.continuous.add ((continuous_const.mul continuous_id).mul h.continuous_deriv_one))
    exact ((φ.continuous.continuousOn.pow 2).mul
      (hρ.comp_continuousOn ((hf.mono hPΩ).norm.pow 2))).mul hEc
  have hHm (n : ℕ) : AEMeasurable (fun y => ENNReal.ofReal (H n y)) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((hHc n).aestronglyMeasurable hPo.measurableSet).aemeasurable
  have hHpos (n : ℕ) (y : E) : 0 ≤ H n y := by
    have h₀ := radialBeltramiJacobianFactor_nonneg (hε n) (sq_nonneg ‖f y‖)
    dsimp [H, chartComplexSquaredGradient]
    positivity
  have hHbound (n : ℕ) : ∫⁻ y, ENNReal.ofReal (H n y) ∂μ ≤ ENNReal.ofReal M := by
    apply (lintegral_mono' (Measure.restrict_mono hPΩ le_rfl) le_rfl).trans
    rw [← ofReal_integral_eq_lintegral_ofReal _ (Eventually.of_forall (hHpos n))]
    · exact ENNReal.ofReal_le_ofReal (hMb (ε n) (hε n))
    · exact integrableOn_radialBeltramiWeightedEnergy hΩ hf hC φ.contDiff φ.hasCompactSupport hφΩ (hε n)
  have hLim : ∀ᵐ y ∂μ, liminf (fun n => ENNReal.ofReal (H n y)) atTop =
      ENNReal.ofReal (chartComplexSquaredGradient f y) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) hPo.measurableSet] with y hy
    have hφy : φ y = 1 := φ.one_of_mem_closedBall (ball_subset_closedBall hy.1)
    have hsmall : ∀ᶠ n in atTop, 2 * ε n < ‖f y‖ ^ 2 :=
      (((tendsto_const_nhds (x := (2 : ℝ))).mul hε0).eventually
        (Iio_mem_nhds (by simpa using sq_pos_of_pos (norm_pos_iff.2 hy.2))))
    have he : (fun n => ENNReal.ofReal (H n y)) =ᶠ[atTop]
        (fun _ => ENNReal.ofReal (chartComplexSquaredGradient f y)) := by
      filter_upwards [hsmall] with n hn
      simp [H, hφy, radialBeltramiJacobianFactor_eq_one (hε n) hn]
    rw [Filter.liminf_congr he, Filter.liminf_const]
  have hE : ∫⁻ y, ENNReal.ofReal (chartComplexSquaredGradient f y) ∂μ ≤ ENNReal.ofReal M := by
    rw [← lintegral_congr_ae hLim]
    exact (lintegral_liminf_le' hHm).trans (liminf_le_of_frequently_le' (Frequently.of_forall hHbound))
  apply (memLp_two_iff_integrable_sq_norm hDmeas).2
  have hN (y : E) : 0 ≤ ‖fderiv ℝ f y‖ ^ 2 := sq_nonneg _
  refine ⟨hDmeas.norm.pow 2, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hN)).2 ?_⟩
  refine (lintegral_mono (fun y => ENNReal.ofReal_le_ofReal
    (complexOperator_sq_norm_le_partial_energy (fderiv ℝ f y)))).trans_lt ?_
  simp_rw [ENNReal.ofReal_mul zero_le_two]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (show ENNReal.ofReal 2 * (∫⁻ y, ENNReal.ofReal (chartComplexSquaredGradient f y) ∂μ) ≤ ENNReal.ofReal 2 * ENNReal.ofReal M by gcongr).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_memLp_fderiv_off_zero_of_Wirtinger_inequality
