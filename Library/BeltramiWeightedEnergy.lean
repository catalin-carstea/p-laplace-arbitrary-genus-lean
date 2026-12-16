import BeltramiWeightedTest
import Mathlib.Analysis.Calculus.ContDiff.WithLp

open Filter Set Function MeasureTheory
open scoped ContDiff ENNReal Topology

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

private theorem eventually_radialBeltramiCutoff_eq_zero {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℂ} (hf : ContinuousOn f Ω) {ε : ℝ} (hε : 0 < ε)
    {x : E} (hx : x ∈ Ω) (hn : f x = 0) :
    ∀ᶠ y in 𝓝 x, radialBeltramiField ε f y = 0 ∧ radialBeltramiJacobianFactor ε (‖f y‖ ^ 2) = 0 := by
  have h := (((hf x hx).continuousAt (hΩ.mem_nhds hx)).norm.pow 2).eventually
    (Iio_mem_nhds (show ‖f x‖ ^ 2 < ε by simpa [hn] using hε))
  filter_upwards [h] with y hy
  have hy' : ‖f y‖ ^ 2 ≤ ε := (show ‖f y‖ ^ 2 < ε from hy).le
  exact ⟨by simp [radialBeltramiField, radialBeltramiCutoff_eq_zero hε hy'],
    radialBeltramiJacobianFactor_eq_zero hε hy'⟩

/-- The erased field is C² on the whole patch even though the input
is only known to be C² off its zeros. -/
theorem contDiffOn_radialBeltramiField_of_off_zero {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℂ} (hf : ContinuousOn f Ω)
    (hC : ∀ x ∈ Ω, f x ≠ 0 → ContDiffAt ℝ 2 f x) {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ 2 (radialBeltramiField ε f) Ω := by
  intro x hx
  by_cases h : f x = 0
  · exact (contDiffAt_const.congr_of_eventuallyEq
      ((eventually_radialBeltramiCutoff_eq_zero hΩ hf hε hx h).mono (fun _ e => e.1))).contDiffWithinAt
  · have hfc := hC x hx h
    have hq : ContDiffAt ℝ 2 (fun y => ‖f y‖ ^ 2) x := hfc.norm_sq ℂ
    exact (((contDiff_radialBeltramiCutoff ε).of_le (by simp)).contDiffAt.comp x hq
      |>.smul hfc).contDiffWithinAt

private theorem continuous_radialBeltramiJacobianFactor (ε : ℝ) :
    Continuous (radialBeltramiJacobianFactor ε) := by
  have h := ((contDiff_radialBeltramiCutoff ε).of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
  exact h.continuous.mul (h.continuous.add ((continuous_const.mul continuous_id).mul h.continuous_deriv_one))

private theorem continuousOn_weightedChartComplexSquaredGradient {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℂ} (hf : ContinuousOn f Ω)
    (hC : ∀ x ∈ Ω, f x ≠ 0 → ContDiffAt ℝ 2 f x) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun x => radialBeltramiJacobianFactor ε (‖f x‖ ^ 2) * chartComplexSquaredGradient f x) Ω := by
  intro x hx
  by_cases h : f x = 0
  · have he : (fun x => radialBeltramiJacobianFactor ε (‖f x‖ ^ 2) * chartComplexSquaredGradient f x)
        =ᶠ[𝓝 x] (fun _ => 0) :=
      (eventually_radialBeltramiCutoff_eq_zero hΩ hf hε hx h).mono (fun y h => by
        change radialBeltramiJacobianFactor ε (‖f y‖ ^ 2) * chartComplexSquaredGradient f y = 0
        rw [h.2, zero_mul])
    exact (continuousAt_const.congr he.symm).continuousWithinAt
  · have hc := (hC x hx h).continuousAt
    have hD := ((hC x hx h).fderiv_right (m := 1) (by norm_num)).continuousAt
    have hcoord (i : Fin 2) : ContinuousAt (fun q => ‖fderiv ℝ f q (e i)‖ ^ 2) x :=
      (hD.clm_apply continuousAt_const).norm.pow 2
    exact (((continuous_radialBeltramiJacobianFactor ε).continuousAt.comp (hc.norm.pow 2)).mul
      ((hcoord 0).add (hcoord 1))).continuousWithinAt

private theorem closedSupport_integrableOn_of_continuousOn {Ω K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {G : E → ℝ}
    (hG : ContinuousOn G Ω) (hzero : ∀ x ∉ K, G x = 0) : IntegrableOn G Ω := by
  have h₁ : Integrable (K.indicator G) volume :=
    ((hG.mono hKΩ).integrableOn_compact hK).integrable_indicator hK.measurableSet
  apply h₁.integrableOn.congr
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx G
    · rw [indicator_of_notMem hx, hzero x hx]

/-- For each positive erasure scale, the weighted test energy is
integrable by continuity on its compact support. -/
theorem integrableOn_radialBeltramiWeightedEnergy {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℂ} (hf : ContinuousOn f Ω)
    (hC : ∀ x ∈ Ω, f x ≠ 0 → ContDiffAt ℝ 2 f x)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω)
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun x => (φ x) ^ 2 * radialBeltramiJacobianFactor ε (‖f x‖ ^ 2) *
      chartComplexSquaredGradient f x) Ω :=
  closedSupport_integrableOn_of_continuousOn hφc.isCompact hφΩ
    (by
      simp only [mul_assoc]
      exact (hφ.continuous.continuousOn.pow 2).mul
        (continuousOn_weightedChartComplexSquaredGradient hΩ hf hC hε))
    (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])

set_option maxHeartbeats 4500000 in
/-- Compactly supported tests give a uniform bound for the Dirichlet
energy with the cutoff weight, including patches where the gradient
vanishes or changes through zero. -/
theorem exists_uniform_radialBeltramiWeightedEnergy_le
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℂ} (hf : ContinuousOn f Ω)
    (hC : ∀ x ∈ Ω, f x ≠ 0 → ContDiffAt ℝ 2 f x)
    {k d : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (hd : 0 ≤ d)
    (hI : ∀ x ∈ Ω, f x ≠ 0 → ‖chartWirtingerBarZ f x‖ ≤
      k * ‖chartWirtingerZ f x‖ + d * ‖f x‖)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε > 0,
      (∫ x in Ω, (φ x) ^ 2 * radialBeltramiJacobianFactor ε (‖f x‖ ^ 2) *
        chartComplexSquaredGradient f x) ≤ M := by
  obtain ⟨C₀, D₀, hC₀, hD₀, hB⟩ := exists_beltrami_distortion_constants hk hk1 hd
  obtain ⟨W, hW, hWb⟩ := exists_uniform_radialBeltramiJacobianFactor_le
  let C := 2 * C₀
  let D := 2 * D₀
  let t := (2 * C)⁻¹
  have hCp : 0 < C := mul_pos zero_lt_two hC₀
  have hDp : 0 ≤ D := mul_nonneg zero_le_two hD₀
  have ht : 0 < t := inv_pos.mpr (mul_pos zero_lt_two hCp)
  let Y₀ := fun x => (φ x) ^ 2 * ‖f x‖ ^ 2
  let Z₀ := fun x => ‖f x‖ ^ 2 * chartRealSquaredGradient φ x
  have hcφ : ContinuousOn (chartRealSquaredGradient φ) Ω := by
    have hc : ContinuousOn (fderiv ℝ φ) Ω := (hφ.continuous_fderiv (by simp)).continuousOn
    have h (i : Fin 2) : ContinuousOn (fun x => (fderiv ℝ φ x (e i)) ^ 2) Ω :=
      (hc.clm_apply continuousOn_const).pow 2
    exact (h 0).add (h 1)
  have hY₀c : ContinuousOn Y₀ Ω := (hφ.continuous.continuousOn.pow 2).mul (hf.norm.pow 2)
  have hZ₀c : ContinuousOn Z₀ Ω := (hf.norm.pow 2).mul hcφ
  have hY₀z (x : E) (hx : x ∉ tsupport φ) : Y₀ x = 0 := by
    simp [Y₀, image_eq_zero_of_notMem_tsupport hx]
  have hZ₀z (x : E) (hx : x ∉ tsupport φ) : Z₀ x = 0 := by
    simp [Z₀, chartRealSquaredGradient, fderiv_of_notMem_tsupport ℝ hx]
  have hY₀i := closedSupport_integrableOn_of_continuousOn hφc.isCompact hφΩ hY₀c hY₀z
  have hZ₀i := closedSupport_integrableOn_of_continuousOn hφc.isCompact hφΩ hZ₀c hZ₀z
  let M := 2 * (D * (W * ∫ x in Ω, Y₀ x) + C * t⁻¹ * (W * ∫ x in Ω, Z₀ x))
  have hY₀n : 0 ≤ ∫ x in Ω, Y₀ x := integral_nonneg fun _ => by dsimp [Y₀]; positivity
  have hZ₀n : 0 ≤ ∫ x in Ω, Z₀ x := integral_nonneg fun _ => by dsimp [Z₀, chartRealSquaredGradient]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨M, hM, fun ε hε => ?_⟩
  let w := fun x => radialBeltramiJacobianFactor ε (‖f x‖ ^ 2)
  let F := radialBeltramiField ε f
  let X := fun x => (φ x) ^ 2 * w x * chartComplexSquaredGradient f x
  let Y := fun x => w x * Y₀ x
  let Z := fun x => w x * Z₀ x
  let P := fun x => (φ x) ^ 2 * beltramiChartComplexJacobian F x
  let Q := fun x => fderiv ℝ (fun y => (φ y) ^ 2) x (chartJacobianCurrent F x)
  have hwn (x : E) : 0 ≤ w x := radialBeltramiJacobianFactor_nonneg hε (sq_nonneg _)
  have hwc : ContinuousOn w Ω := (continuous_radialBeltramiJacobianFactor ε).comp_continuousOn (hf.norm.pow 2)
  have hFc : ContDiffOn ℝ 2 F Ω := contDiffOn_radialBeltramiField_of_off_zero hΩ hf hC hε
  have hFdc := hFc.continuousOn_fderiv_of_isOpen hΩ (by norm_num)
  have hPc : ContinuousOn P Ω := by
    have hDc (i : Fin 2) : ContinuousOn (fun x => fderiv ℝ F x (e i)) Ω := hFdc.clm_apply continuousOn_const
    have hr (i : Fin 2) : ContinuousOn (fun x => (fderiv ℝ F x (e i)).re) Ω :=
      Complex.continuous_re.comp_continuousOn (hDc i)
    have hi (i : Fin 2) : ContinuousOn (fun x => (fderiv ℝ F x (e i)).im) Ω :=
      Complex.continuous_im.comp_continuousOn (hDc i)
    exact (hφ.continuous.continuousOn.pow 2).mul (((hr 0).mul (hi 1)).sub ((hr 1).mul (hi 0)))
  have hQc : ContinuousOn Q Ω :=
    ((hφ.pow 2).continuous_fderiv (by simp)).continuousOn.clm_apply
      (contDiffOn_chartJacobianCurrent hΩ hFc).continuousOn
  have hiX : IntegrableOn X Ω := integrableOn_radialBeltramiWeightedEnergy hΩ hf hC hφ hφc hφΩ hε
  have hiY : IntegrableOn Y Ω := closedSupport_integrableOn_of_continuousOn hφc.isCompact hφΩ
    (hwc.mul hY₀c) (fun x hx => by simp [Y, hY₀z x hx])
  have hiZ : IntegrableOn Z Ω := closedSupport_integrableOn_of_continuousOn hφc.isCompact hφΩ
    (hwc.mul hZ₀c) (fun x hx => by simp [Z, hZ₀z x hx])
  have hiP : IntegrableOn P Ω := closedSupport_integrableOn_of_continuousOn hφc.isCompact hφΩ
    hPc (fun x hx => by simp [P, image_eq_zero_of_notMem_tsupport hx])
  have hφs : tsupport (fun x => (φ x) ^ 2) ⊆ tsupport φ := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    apply subset_closure
    intro h
    exact hx (by simp [h])
  have hiQ : IntegrableOn Q Ω := closedSupport_integrableOn_of_continuousOn hφc.isCompact hφΩ
    hQc (fun x hx => by simp [Q, fderiv_of_notMem_tsupport ℝ fun h => hx (hφs h)])
  have hGreen : (∫ x in Ω, P x) = -(∫ x in Ω, Q x) :=
    setIntegral_mul_chartComplexJacobian hΩ hFc ((hφ.pow 2).of_le (by simp))
      (hφc.mono' (fun _ h => hφs (subset_closure h))) (hφs.trans hφΩ)
  have hDform (x : E) (hx : x ∈ Ω) : X x ≤ C * P x + D * Y x := by
    by_cases hn : f x = 0
    · have hWz : w x = 0 := radialBeltramiJacobianFactor_eq_zero hε (by simpa [hn] using hε.le)
      have he : F =ᶠ[𝓝 x] fun _ => 0 :=
        (eventually_radialBeltramiCutoff_eq_zero hΩ hf hε hx hn).mono (fun _ h => h.1)
      simp [X, Y, P, hWz, beltramiChartComplexJacobian, he.fderiv_eq]
    have hfd := (hC x hx hn).differentiableAt (by norm_num)
    have hcut : beltramiChartComplexJacobian F x = w x * beltramiChartComplexJacobian f x :=
      chartComplexJacobian_radialBeltramiField hfd ε
    have horig := hB ‖chartWirtingerZ f x‖ ‖chartWirtingerBarZ f x‖ ‖f x‖
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hI x hx hn)
    have he : chartComplexSquaredGradient f x ≤ C * beltramiChartComplexJacobian f x + D * ‖f x‖ ^ 2 := by
      rw [chartComplexSquaredGradient, chart_partial_squared_energy_eq_wirtinger,
        chartComplexJacobian_eq_wirtinger_energy]
      linarith only [horig]
    calc
      _ ≤ (φ x) ^ 2 * w x * (C * beltramiChartComplexJacobian f x + D * ‖f x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg _) (hwn x))
      _ = _ := by simp only [P, hcut, Y, Y₀]; ring
  have hQform (x : E) (hx : x ∈ Ω) : -Q x ≤ t * X x + t⁻¹ * Z x := by
    by_cases hn : f x = 0
    · have hwz : w x = 0 := radialBeltramiJacobianFactor_eq_zero hε (by simpa [hn] using hε.le)
      have he : F =ᶠ[𝓝 x] fun _ => 0 :=
        (eventually_radialBeltramiCutoff_eq_zero hΩ hf hε hx hn).mono (fun _ h => h.1)
      have hFz : F x = 0 := he.eq_of_nhds
      have hJz : chartJacobianCurrent F x = 0 := by
        apply WithLp.ofLp_injective
        funext i
        fin_cases i <;> simp [chartJacobianCurrent, hFz]
      simp [Q, X, Z, hwz, hJz]
    have h := abs_chartJacobianCurrent_radial_test_le
      ((hC x hx hn).differentiableAt (by norm_num)) (hφ.differentiable (by simp) x) hε ht
    exact (neg_le_abs (Q x)).trans (by simpa only [Q, X, Z, Z₀, w, F, mul_assoc] using h)
  have hIX : (∫ x in Ω, X x) ≤ C * (∫ x in Ω, P x) + D * (∫ x in Ω, Y x) := by
    have h := setIntegral_mono_on hiX ((hiP.const_mul C).add (hiY.const_mul D)) hΩ.measurableSet hDform
    simp only [Pi.add_apply] at h
    rwa [integral_add (hiP.const_mul C) (hiY.const_mul D), integral_const_mul, integral_const_mul] at h
  have hIP : (∫ x in Ω, P x) ≤ t * (∫ x in Ω, X x) + t⁻¹ * (∫ x in Ω, Z x) := by
    have h := setIntegral_mono_on hiQ.neg ((hiX.const_mul t).add (hiZ.const_mul t⁻¹)) hΩ.measurableSet hQform
    simp only [Pi.neg_apply, Pi.add_apply] at h
    rwa [integral_neg, ← hGreen, integral_add (hiX.const_mul t) (hiZ.const_mul t⁻¹),
      integral_const_mul, integral_const_mul] at h
  have hIY : (∫ x in Ω, Y x) ≤ W * (∫ x in Ω, Y₀ x) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hiY (hY₀i.const_mul W) hΩ.measurableSet fun x _ =>
      mul_le_mul_of_nonneg_right (hWb ε hε _ (sq_nonneg _)) (by dsimp [Y₀]; positivity)
  have hIZ : (∫ x in Ω, Z x) ≤ W * (∫ x in Ω, Z₀ x) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hiZ (hZ₀i.const_mul W) hΩ.measurableSet fun x _ =>
      mul_le_mul_of_nonneg_right (hWb ε hε _ (sq_nonneg _)) (by dsimp [Z₀, chartRealSquaredGradient]; positivity)
  have hCt : C * t = 1 / 2 := by dsimp [t]; field_simp
  have hmain₀ := hIX.trans (add_le_add (mul_le_mul_of_nonneg_left hIP hCp.le) (mul_le_mul_of_nonneg_left hIY hDp))
  rw [mul_add, ← mul_assoc, hCt, ← mul_assoc] at hmain₀
  have hmain := hmain₀.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hIZ (show 0 ≤ C * t⁻¹ by positivity))) le_rfl)
  change (∫ x in Ω, X x) ≤ M
  dsimp only [M]
  linarith

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_uniform_radialBeltramiWeightedEnergy_le
