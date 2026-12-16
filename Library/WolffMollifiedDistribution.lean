import Proof.WolffMollificationDerivatives
import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section

open ContinuousLinearMap MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped BigOperators ContDiff Convolution Distributions

namespace PLaplaceGenus.Wolff

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι] {μ : Measure E} [IsAddHaarMeasure μ]
  [SFinite μ]

/-- The mollified flux component before summing over the column index.
It is defined by transferring the derivative of the unknown to the kernel
and the coefficient, so the unknown need only be locally integrable. -/
def mollifiedDistributionFlux (μ : Measure E) (κ a u : E → ℝ) (d : E) : E → ℝ :=
  scalarMollification μ (scalarPartial d κ) (fun y => a y * u y) -
    scalarMollification μ κ (fun y => scalarPartial d a y * u y)

omit [FiniteDimensional ℝ E] in
private theorem scalarMollification_differentiable {κ f : E → ℝ}
    (hκ : ContDiff ℝ 1 κ) (hκc : HasCompactSupport κ) (hf : LocallyIntegrable f μ) :
    Differentiable ℝ (scalarMollification μ κ f) := fun x =>
  (hκc.hasFDerivAt_convolution_right (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) hf hκ x).differentiableAt

private theorem mollifiedDistributionFlux_partial {κ a u : E → ℝ}
    (hκ : ContDiff ℝ 2 κ) (hκc : HasCompactSupport κ)
    (ha : ContDiff ℝ 1 a) (hu : LocallyIntegrable u μ) (v d x : E) :
    scalarPartial v (mollifiedDistributionFlux μ κ a u d) x =
      scalarMollification μ (scalarPartial v (scalarPartial d κ)) (fun y => a y * u y) x -
        scalarMollification μ (scalarPartial v κ) (fun y => scalarPartial d a y * u y) x := by
  have hA : LocallyIntegrable (fun y => a y * u y) μ :=
    LocallyIntegrable.continuous_mul ha.continuous hu
  have hAd : LocallyIntegrable (fun y => scalarPartial d a y * u y) μ :=
    LocallyIntegrable.continuous_mul
      ((ha.continuous_fderiv one_ne_zero).clm_apply continuous_const) hu
  have hκ₁ : ContDiff ℝ 1 κ := hκ.of_le (by norm_num)
  have hκd := contDiff_scalarPartial hκ d
  have hκdc := hκc.fderiv_apply ℝ d
  change fderiv ℝ (scalarMollification μ (scalarPartial d κ) (fun y => a y * u y) -
      scalarMollification μ κ (fun y => scalarPartial d a y * u y)) x v = _
  rw [fderiv_sub (scalarMollification_differentiable hκd hκdc hA x)
    (scalarMollification_differentiable hκ₁ hκc hAd x), sub_apply]
  exact congrArg₂ (· - ·) (scalarPartial_mollification hκd hκdc hA v x)
    (scalarPartial_mollification hκ₁ hκc hAd v x)

/-- A distributional divergence equation for locally integrable u
gives the exact smooth equation for its mollified flux. Each kernel test
is supported in the original open chart, so there is no boundary term. -/
theorem mollifiedDistributionFlux_eq
    {Ω : Opens E} (d : ι → E) {κ u F : E → ℝ} {a : ι → ι → E → ℝ}
    {G : ι → E → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (ha : ∀ i j, ContDiff ℝ 1 (a i j)) (hu : LocallyIntegrable u μ)
    (hG : ∀ i, LocallyIntegrable (G i) μ)
    (hWeak : ∀ φ : 𝓓(Ω, ℝ),
      (∑ i, ∑ j, ∫ y, u y * scalarPartial (d j)
        (fun z => a i j z * scalarPartial (d i) (φ : E → ℝ) z) y ∂μ) =
        (∫ y, F y * φ y ∂μ) -
          ∑ i, ∫ y, G i y * scalarPartial (d i) (φ : E → ℝ) y ∂μ)
    (x : E) (hx : tsupport (fun y => κ (x - y)) ⊆ Ω) :
    (∑ i, ∑ j, scalarPartial (d i) (mollifiedDistributionFlux μ κ (a i j) u (d j)) x) =
      scalarMollification μ κ F x +
        ∑ i, scalarPartial (d i) (scalarMollification μ κ (G i)) x := by
  let φ := reflectedKernelTest hκ hκc x hx
  have hφ : (φ : E → ℝ) = fun y => κ (x - y) := rfl
  have hTwo : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hκ₂ : ContDiff ℝ 2 κ := hκ.of_le hTwo
  have hκ₁ : ContDiff ℝ 1 κ := hκ₂.of_le (by norm_num)
  have hφ₂ : ContDiff ℝ 2 (φ : E → ℝ) := φ.contDiff.of_le hTwo
  have hκD := hκ₁.differentiable one_ne_zero
  have hTest (i j : ι) (y : E) :
      scalarPartial (d j) (fun z => a i j z * scalarPartial (d i) (φ : E → ℝ) z) y =
        a i j y * scalarPartial (d i) (scalarPartial (d j) κ) (x - y) -
          scalarPartial (d j) (a i j) y * scalarPartial (d i) κ (x - y) := by
    have hP := fderiv_fun_mul ((ha i j).differentiable one_ne_zero y)
      ((contDiff_scalarPartial hφ₂ (d i)).differentiable one_ne_zero y)
    have hProd :
        scalarPartial (d j) (fun z => a i j z * scalarPartial (d i) (φ : E → ℝ) z) y =
        a i j y * scalarPartial (d j) (scalarPartial (d i) (φ : E → ℝ)) y +
          scalarPartial (d i) (φ : E → ℝ) y * scalarPartial (d j) (a i j) y := by
      unfold scalarPartial
      rw [hP]
      rfl
    rw [hProd, hφ, scalarPartial_reflected_kernel hκD, scalarPartial_reflected_kernel_two hκ₂,
      scalarPartial_comm hκ₂ (d j) (d i)]
    ring
  have hL (i j : ι) :
      (∫ y, u y * scalarPartial (d j) (fun z => a i j z * scalarPartial (d i) (φ : E → ℝ) z) y ∂μ) =
        scalarPartial (d i) (mollifiedDistributionFlux μ κ (a i j) u (d j)) x := by
    rw [mollifiedDistributionFlux_partial hκ₂ hκc (ha i j) hu,
      scalarMollification_apply, scalarMollification_apply]
    have hA : LocallyIntegrable (fun y => a i j y * u y) μ :=
      LocallyIntegrable.continuous_mul (ha i j).continuous hu
    have hAd : LocallyIntegrable (fun y => scalarPartial (d j) (a i j) y * u y) μ :=
      LocallyIntegrable.continuous_mul
        (((ha i j).continuous_fderiv one_ne_zero).clm_apply continuous_const) hu
    have hκd := contDiff_scalarPartial hκ₂ (d j)
    have hκdd : Continuous (scalarPartial (d i) (scalarPartial (d j) κ)) :=
      (hκd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h₁ := ((hκc.fderiv_apply ℝ (d j)).fderiv_apply ℝ (d i)).convolutionExists_right
      (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) hA hκdd x
    have h₂ := (hκc.fderiv_apply ℝ (d i)).convolutionExists_right
      (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) hAd
      ((contDiff_scalarPartial hκ₂ (d i)).continuous) x
    rw [← integral_sub
      (by simpa only [lsmul_apply, smul_eq_mul] using h₁.integrable)
      (by simpa only [lsmul_apply, smul_eq_mul] using h₂.integrable)]
    apply integral_congr_ae
    filter_upwards with y
    rw [hTest i j y]
    ring
  have hR (i : ι) : (∫ y, G i y * scalarPartial (d i) (φ : E → ℝ) y ∂μ) =
      -scalarPartial (d i) (scalarMollification μ κ (G i)) x := by
    rw [scalarPartial_mollification hκ₁ hκc (hG i), scalarMollification_apply, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with y
    rw [hφ, scalarPartial_reflected_kernel hκD, mul_neg]
  have h := hWeak φ
  simp_rw [hL, hR] at h
  rw [Finset.sum_neg_distrib, sub_neg_eq_add, hφ] at h
  rw [scalarMollification_apply]
  exact h

#print axioms mollifiedDistributionFlux_eq

end PLaplaceGenus.Wolff
