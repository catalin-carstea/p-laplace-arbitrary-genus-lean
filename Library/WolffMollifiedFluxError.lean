import WolffMollifiedDistribution
import WolffMollifierCommutator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

noncomputable section

open ContinuousLinearMap MeasureTheory MeasureTheory.Measure
open scoped ContDiff Convolution ENNReal NNReal

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsAddHaarMeasure μ] [μ.IsNegInvariant]

private abbrev realMul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
private theorem scalarMollification_flip [SFinite μ] [IsAddLeftInvariant μ]
    (κ f : E → ℝ) : scalarMollification μ κ f = κ ⋆[realMul, μ] f := by
  have h : realMul.flip = realMul := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    exact mul_comm _ _
  change f ⋆[realMul, μ] κ = κ ⋆[realMul, μ] f
  rw [← convolution_flip, h]

/-- The defect between the regularized distributional flux and the
coefficient times the regularized gradient is an ordinary coefficient
commutator and one convolution with the coefficient derivative. -/
theorem mollifiedDistributionFlux_sub_mul_scalarPartial {κ a u : E → ℝ}
    (hκ : ContDiff ℝ 1 κ) (hκc : HasCompactSupport κ) (ha : Continuous a)
    (hu : LocallyIntegrable u μ) (d x : E) :
    mollifiedDistributionFlux μ κ a u d x - a x * scalarPartial d (scalarMollification μ κ u) x =
      (∫ t, (a (x - t) - a x) • scalarPartial d κ t • u (x - t) ∂μ) -
        scalarMollification μ κ (fun y => scalarPartial d a y * u y) x := by
  let k := scalarPartial d κ
  have hkc : HasCompactSupport k := hκc.fderiv_apply ℝ d
  have hk : Continuous k := (hκ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hau := LocallyIntegrable.continuous_mul ha hu
  have hfg : ConvolutionExistsAt k (fun y => a y • u y) x realMul μ :=
    hkc.convolutionExists_left realMul hk hau x
  have hg : ConvolutionExistsAt k u x realMul μ :=
    hkc.convolutionExists_left realMul hk hu x
  rw [scalarPartial_mollification hκ hκc hu]
  change (scalarMollification μ k (fun y => a y * u y) x -
    scalarMollification μ κ (fun y => scalarPartial d a y * u y) x) -
      a x * scalarMollification μ k u x = _
  rw [sub_right_comm, scalarMollification_flip k (fun y => a y * u y),
    scalarMollification_flip k u]
  rw [show (k ⋆[realMul, μ] fun y => a y * u y) x - a x * (k ⋆[realMul, μ] u) x =
      ∫ t, (a (x - t) - a x) • k t • u (x - t) ∂μ from
    convolution_smul_sub_smul_convolution hfg hg]

/-- The scalar component of the mollified-flux error in the first
interior energy estimate is uniformly bounded on L² as the wavelength
of mollification tends to zero. -/
theorem eLpNorm_mollifiedDistributionFlux_error_le {r : ℝ} (hr : 0 < r)
    {ρ a u : E → ℝ} (hρ : ContDiff ℝ 1 ρ) (hρc : HasCompactSupport ρ)
    (hρpos : ∀ x, 0 ≤ ρ x) (ha : ContDiff ℝ 1 a)
    (hu : MemLp u 2 μ) (d : E) {K B : ℝ≥0} (haL : LipschitzWith K a)
    (haB : ∀ x, ‖scalarPartial d a x‖ ≤ (B : ℝ)) :
    let κ := scaledMollifier r ρ
    eLpNorm (fun x => mollifiedDistributionFlux μ κ a u d x -
      a x * scalarPartial d (scalarMollification μ κ u) x) 2 μ ≤
      (K * (∫⁻ t, ‖t‖ₑ * ‖fderiv ℝ ρ t d‖ₑ ∂μ) +
        ‖realMul‖ₑ * ENNReal.ofReal (∫ t, ρ t ∂μ) * B) * eLpNorm u 2 μ := by
  intro κ
  have hκ₁ : ContDiff ℝ 1 κ := contDiff_const.mul (hρ.comp (contDiff_const.smul contDiff_id))
  have hκc := hasCompactSupport_scaledMollifier hr.ne' hρc
  have hκpos (x : E) : 0 ≤ κ x :=
    mul_nonneg (pow_nonneg hr.le _) (hρpos _)
  let comm (x : E) := ∫ t, (a (x - t) - a x) • scalarPartial d κ t • u (x - t) ∂μ
  let source (x : E) := scalarPartial d a x * u x
  have hsourceMeas : AEStronglyMeasurable source μ :=
    ((ha.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable.mul
      hu.aestronglyMeasurable
  have hsNorm : eLpNorm source 2 μ ≤ (B : ℝ≥0∞) * eLpNorm u 2 μ := by
    have hCmp (x : E) : ‖source x‖ₑ ≤ (B : ℝ≥0∞) * ‖u x‖ₑ := by
      change ‖scalarPartial d a x * u x‖ₑ ≤ _
      rw [eNorm_mul]
      have hx : ‖scalarPartial d a x‖ₑ ≤ (B : ℝ≥0∞) := by
        simpa only [ofReal_norm, ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (haB x)
      exact mul_le_mul' hx le_rfl
    have hs := eLpNorm_mono_eNorm (g := fun x => (B : ℝ≥0∞) * ‖u x‖ₑ) hsourceMeas
      (fun x => by simpa only [eNorm_eq_self] using hCmp x) (p := (2 : ℝ≥0∞))
    rwa [eLpNorm_const_mul_ennreal hu.aestronglyMeasurable.eNorm.aestronglyMeasurable,
      eLpNorm_eNorm _ hu.aestronglyMeasurable] at hs
  have hκ1norm : eLpNorm κ 1 μ = ENNReal.ofReal (∫ t, ρ t ∂μ) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hκ₁.continuous.aestronglyMeasurable,
      ← integral_scaledMollifier μ hr ρ,
      ofReal_integral_eq_lintegral_ofReal (hκ₁.continuous.integrable_of_hasCompactSupport hκc)
        (Filter.Eventually.of_forall hκpos)]
    congr 1
    funext x
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hκpos x)]
  have hY := eLpNorm_convolution_le realMul hκ₁.continuous.aestronglyMeasurable hsourceMeas
    (p := (2 : ℝ≥0∞)) (by norm_num)
  have hConv : eLpNorm (scalarMollification μ κ source) 2 μ ≤
      (‖realMul‖ₑ * ENNReal.ofReal (∫ t, ρ t ∂μ) * B) * eLpNorm u 2 μ := by
    rw [scalarMollification_flip]
    exact hY.trans (by
      rw [hκ1norm, mul_assoc (‖realMul‖ₑ * ENNReal.ofReal (∫ t, ρ t ∂μ))]
      exact mul_le_mul' le_rfl hsNorm)
  have hComm := eLpNorm_scaledMollifier_directional_commutator_le hr hρ hρc d haL
    hu.aestronglyMeasurable (p := (2 : ℝ≥0∞)) (by norm_num)
  have hExact : (fun x => mollifiedDistributionFlux μ κ a u d x -
      a x * scalarPartial d (scalarMollification μ κ u) x) =
      comm - scalarMollification μ κ source := by
    funext x
    exact mollifiedDistributionFlux_sub_mul_scalarPartial hκ₁ hκc ha.continuous
      (hu.locallyIntegrable (by norm_num)) d x
  rw [hExact]
  refine (eLpNorm_sub_le (p := (2 : ℝ≥0∞)) (by norm_num)).trans ?_
  exact (add_le_add hComm hConv).trans_eq (add_mul _ _ _).symm

#print axioms mollifiedDistributionFlux_sub_mul_scalarPartial
#print axioms eLpNorm_mollifiedDistributionFlux_error_le

end PLaplaceGenus.Wolff
