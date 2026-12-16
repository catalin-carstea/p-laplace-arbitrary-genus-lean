module

public import WirtingerInverse
public import Proof.FoundationSupplement.TauCeti.Analysis.Complex.Wirtinger.Weak
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import Mathlib.MeasureTheory.Function.Jacobian

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Complex
open scoped NNReal ENNReal Topology ContDiff ComplexConjugate

noncomputable section

namespace PLaplaceGenus

local notation "CMeasure" => (volume : Measure ℂ)

def beltramiJacobian (A μ : ℂ → ℂ) (z : ℂ) : ℝ :=
  Complex.normSq (A z) - Complex.normSq (μ z * A z)

/-- The conjugate Wirtinger derivative after composing with a
rectifying inverse, expressed in the original coordinates. -/
def beltramiRectificationError (e : ℂ ≃ₜ ℂ) (A μ a b : ℂ → ℂ) (y : ℂ) : ℂ :=
  let z := e.symm y
  A z * (b z - μ z * a z) / (beltramiJacobian A μ z : ℂ)

theorem beltramiJacobian_pos {A μ : ℂ → ℂ} {z : ℂ} (hA : A z ≠ 0) (hμ : ‖μ z‖ < 1) :
    0 < beltramiJacobian A μ z := by
  unfold beltramiJacobian
  have hAp := norm_pos_iff.mpr hA
  have hn : ‖μ z * A z‖ < ‖A z‖ := by rw [norm_mul]; exact mul_lt_of_lt_one_left hAp hμ
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < ‖A z‖ + ‖μ z * A z‖ by positivity)]

private theorem wirtingerPartsCLM_read_barZ_rect (a b : ℂ) :
    (2 : ℂ)⁻¹ • (wirtingerPartsCLM a b 1 + Complex.I • wirtingerPartsCLM a b Complex.I) = b := by
  simp only [wirtingerPartsCLM_apply, smul_eq_mul, map_one, one_mul, Complex.conj_I, neg_mul]
  linear_combination ((a - b) / 2) * Complex.I_sq

private theorem fderiv_symm_of_beltrami {e : ℂ ≃ₜ ℂ} {A μ : ℂ → ℂ}
    (he : ContDiff ℝ 1 e.symm)
    (hD : ∀ z, HasFDerivAt e (wirtingerPartsCLM (A z) (μ z * A z)) z)
    (hA : ∀ z, A z ≠ 0) (hμ : ∀ z, ‖μ z‖ < 1) (y : ℂ) :
    let z := e.symm y
    let J : ℂ := beltramiJacobian A μ z
    fderiv ℝ e.symm y = wirtingerPartsCLM (conj (A z) / J) (-(μ z * A z) / J) := by
  intro z J
  let D := wirtingerPartsCLM (A z) (μ z * A z)
  let L := wirtingerPartsCLM (conj (A z) / J) (-(μ z * A z) / J)
  have hJ := (beltramiJacobian_pos (hA z) (hμ z)).ne'
  have hDL : D.comp L = ContinuousLinearMap.id ℝ ℂ := by
    exact (by simpa only [D, L, J, beltramiJacobian, Complex.ofReal_sub] using
      (wirtingerPartsCLM_inverse (a := A z) (b := μ z * A z) hJ).2)
  have hDS : (fderiv ℝ e.symm y).comp D = ContinuousLinearMap.id ℝ ℂ := by
    have hy := ((he.differentiable one_ne_zero) (e z)).hasFDerivAt.comp z (hD z)
    have hId : ((e.symm : ℂ → ℂ) ∘ (e : ℂ → ℂ)) = id := funext e.symm_apply_apply
    have hc := hy.fderiv
    rw [hId, fderiv_id, show e z = y from e.apply_symm_apply y] at hc
    exact hc.symm
  calc
    _ = (fderiv ℝ e.symm y).comp (D.comp L) := by rw [hDL, ContinuousLinearMap.comp_id]
    _ = ((fderiv ℝ e.symm y).comp D).comp L := rfl
    _ = L := by rw [hDS, ContinuousLinearMap.id_comp]

/-- Exact weak error after a smooth straightening for a possibly different
coefficient. This is the chain-rule input to measurable rectification. -/
theorem hasWeakConjWirtingerDerivOn_comp_beltrami_inverse
    {U V : Opens ℂ} {F A μ a b : ℂ → ℂ} (e : ℂ ≃ₜ ℂ)
    (he : ContDiff ℝ 1 e.symm) (hMap : MapsTo e.symm V U)
    (hD : ∀ z, HasFDerivAt e (wirtingerPartsCLM (A z) (μ z * A z)) z)
    (hA : ∀ z, A z ≠ 0) (hμ : ∀ z, ‖μ z‖ < 1)
    (hFD : HasWeakFDerivOn CMeasure U F (fun z => wirtingerPartsCLM (a z) (b z))) :
    HasWeakConjWirtingerDerivOn CMeasure V (F ∘ e.symm) (beltramiRectificationError e A μ a b) := by
  have hDet (y : ℂ) (_ : y ∈ V) : (fderiv ℝ e.symm y).det ≠ 0 := by
    let z := e.symm y
    let D := wirtingerPartsCLM (A z) (μ z * A z)
    have hy := ((he.differentiable one_ne_zero) (e z)).hasFDerivAt.comp z (hD z)
    have hId : ((e.symm : ℂ → ℂ) ∘ (e : ℂ → ℂ)) = id := funext e.symm_apply_apply
    have hc := hy.fderiv
    rw [hId, fderiv_id, show e z = y from e.apply_symm_apply y] at hc
    have hd := congrArg ContinuousLinearMap.det hc
    change (LinearMap.id : ℂ →ₗ[ℝ] ℂ).det =
      (((fderiv ℝ e.symm y).toLinearMap).comp D.toLinearMap).det at hd
    rw [LinearMap.det_comp, LinearMap.det_id] at hd
    intro h
    change ((fderiv ℝ e.symm y).toLinearMap).det = 0 at h
    rw [h, zero_mul] at hd
    exact one_ne_zero hd
  have hC := hFD.comp_contDiffOn_diffeo he.contDiffOn hDet hMap
  refine hC.hasWeakConjWirtingerDerivOn.congr_ae_deriv (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [fderiv_symm_of_beltrami he hD hA hμ]
  rw [wirtingerPartsCLM_comp, wirtingerPartsCLM_read_barZ_rect]
  let z := e.symm y
  let J := beltramiJacobian A μ z
  change (-(μ z * A z) / (J : ℂ)) * a z + conj (conj (A z) / (J : ℂ)) * b z =
    A z * (b z - μ z * a z) / (J : ℂ)
  have hJ : (J : ℂ) ≠ 0 := by exact_mod_cast (beltramiJacobian_pos (hA z) (hμ z)).ne'
  rw [map_div₀, Complex.conj_conj, Complex.conj_ofReal]
  field_simp
  ring

/-- The real Jacobian cancels the denominator in the transported
antiholomorphic derivative, so its local (L^1) error is a product of two
original-coordinate fields. -/
theorem integral_norm_beltramiRectificationError
    {T : Set ℂ} (hT : MeasurableSet T) {A μ a b : ℂ → ℂ} (e : ℂ ≃ₜ ℂ)
    (hD : ∀ z, HasFDerivAt e (wirtingerPartsCLM (A z) (μ z * A z)) z)
    (hA : ∀ z, A z ≠ 0) (hμ : ∀ z, ‖μ z‖ < 1) :
    ∫ y in T, ‖beltramiRectificationError e A μ a b y‖ ∂CMeasure =
      ∫ z in e ⁻¹' T, ‖A z‖ * ‖b z - μ z * a z‖ ∂CMeasure := by
  have hpre : MeasurableSet (e ⁻¹' T) := e.continuous.measurable hT
  nth_rw 1 [← image_preimage_eq T e.surjective]
  rw [integral_image_eq_integral_abs_det_fderiv_smul CMeasure hpre
      (fun z _ => (hD z).hasFDerivWithinAt) e.injective.injOn]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [det_wirtingerPartsCLM]
  have hJ := beltramiJacobian_pos (hA z) (hμ z)
  change |beltramiJacobian A μ z| * ‖beltramiRectificationError e A μ a b (e z)‖ = _
  rw [abs_of_pos hJ, beltramiRectificationError, Homeomorph.symm_apply_apply, norm_div, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hJ]
  field_simp

/-- Extended (L^1) form of the exact cancellation. -/
theorem lintegral_eNorm_beltramiRectificationError
    {T : Set ℂ} (hT : MeasurableSet T) {A μ a b : ℂ → ℂ} (e : ℂ ≃ₜ ℂ)
    (hD : ∀ z, HasFDerivAt e (wirtingerPartsCLM (A z) (μ z * A z)) z)
    (hA : ∀ z, A z ≠ 0) (hμ : ∀ z, ‖μ z‖ < 1) :
    ∫⁻ y in T, ‖beltramiRectificationError e A μ a b y‖ₑ ∂CMeasure =
      ∫⁻ z in e ⁻¹' T, ‖A z * (b z - μ z * a z)‖ₑ ∂CMeasure := by
  have hpre : MeasurableSet (e ⁻¹' T) := e.continuous.measurable hT
  nth_rw 1 [← image_preimage_eq T e.surjective]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul CMeasure hpre
      (fun z _ => (hD z).hasFDerivWithinAt) e.injective.injOn]
  apply lintegral_congr
  intro z
  rw [det_wirtingerPartsCLM]
  have hJ := beltramiJacobian_pos (hA z) (hμ z)
  change ENNReal.ofReal |beltramiJacobian A μ z| *
    ‖beltramiRectificationError e A μ a b (e z)‖ₑ = _
  rw [abs_of_pos hJ, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hJ.le]
  congr 1
  rw [beltramiRectificationError, Homeomorph.symm_apply_apply, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hJ]
  field_simp

end PLaplaceGenus

#print axioms PLaplaceGenus.hasWeakConjWirtingerDerivOn_comp_beltrami_inverse
#print axioms PLaplaceGenus.integral_norm_beltramiRectificationError

#print axioms PLaplaceGenus.lintegral_eNorm_beltramiRectificationError
