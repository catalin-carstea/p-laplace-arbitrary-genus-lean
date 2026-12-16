import CoordinatePiola
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Equiv

noncomputable section

set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 175000
set_option backward.isDefEq.respectTransparency false

open Filter Set Function MeasureTheory
open scoped ContDiff ENNReal Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

def affineDilation (x₀ : E) (h : ℝ) (x : E) : E := x₀ + h • x

def affineUndilation (x₀ : E) (h : ℝ) (x : E) : E := h⁻¹ • (x - x₀)

theorem affineUndilation_leftInverse (x₀ : E) {h : ℝ} (hh : h ≠ 0) :
    LeftInverse (affineUndilation x₀ h) (affineDilation x₀ h) := by
  intro x
  rw [affineUndilation, affineDilation, add_comm, add_sub_cancel_right, smul_smul,
    inv_mul_cancel₀ hh, one_smul]

theorem affineUndilation_rightInverse (x₀ : E) {h : ℝ} (hh : h ≠ 0) :
    RightInverse (affineUndilation x₀ h) (affineDilation x₀ h) := by
  intro x
  rw [affineUndilation, affineDilation, smul_smul, mul_inv_cancel₀ hh, one_smul, add_comm x₀, sub_add_cancel]

theorem contDiff_affineDilation (x₀ : E) (h : ℝ) : ContDiff ℝ ∞ (affineDilation x₀ h) :=
  contDiff_const.add (contDiff_id.const_smul h)

theorem contDiff_affineUndilation (x₀ : E) (h : ℝ) : ContDiff ℝ ∞ (affineUndilation x₀ h) :=
  (contDiff_id.sub contDiff_const).const_smul h⁻¹

theorem hasFDerivAt_affineDilation (x₀ : E) (h : ℝ) (x : E) :
    HasFDerivAt (affineDilation x₀ h) (h • ContinuousLinearMap.id ℝ E) x :=
  ((hasFDerivAt_id x).const_smul h).const_add x₀

theorem affineDilation_det (h : ℝ) :
    (h • ContinuousLinearMap.id ℝ E).det = h ^ 2 := by
  change (h • (LinearMap.id : E →ₗ[ℝ] E)).det = h ^ 2
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]

theorem affineDilation_volume_image
    (x₀ : E) (h : ℝ) (hh : h ≠ 0) (Ω : Set E) (hΩ : MeasurableSet Ω) :
    Measure.map (affineDilation x₀ h) (ENNReal.ofReal (h ^ 2) • (volume : Measure E).restrict Ω) =
      (volume : Measure E).restrict (affineDilation x₀ h '' Ω) := by
  have hmap := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure E) hΩ.nullMeasurableSet
    (fun x _ => (hasFDerivAt_affineDilation x₀ h x).hasFDerivWithinAt)
    (affineUndilation_leftInverse x₀ hh).injective.injOn
  simp only [affineDilation_det, abs_of_nonneg (sq_nonneg h), withDensity_const] at hmap
  exact hmap

theorem setIntegral_affineDilation (x₀ : E) (h : ℝ) (hh : h ≠ 0)
    (Ω : Set E) (hΩ : MeasurableSet Ω) (g : E → ℝ) :
    (∫ y in affineDilation x₀ h '' Ω, g y) =
      h ^ 2 * ∫ x in Ω, g (affineDilation x₀ h x) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure E) hΩ
      (fun x _ => (hasFDerivAt_affineDilation x₀ h x).hasFDerivWithinAt)
      (affineUndilation_leftInverse x₀ hh).injective.injOn]
  simp only [affineDilation_det, abs_of_nonneg (sq_nonneg h), smul_eq_mul, integral_const_mul]

theorem fderiv_comp_affineDilation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E → F) (x₀ : E) (h : ℝ) (q : E) :
    fderiv ℝ (u ∘ affineDilation x₀ h) q = h • fderiv ℝ u (affineDilation x₀ h q) := by
  change fderiv ℝ (fun x => (fun y => u (x₀ + y)) (h • x)) q =
    h • fderiv ℝ u (x₀ + h • q)
  have h₁ := fderiv_comp_smul (f := fun y : E => u (x₀ + y)) (x := q) h
  have h₂ := fderiv_comp_add_left (𝕜 := ℝ) (f := u) (x := h • q) x₀
  exact h₁.trans (congrArg (fun L : E →L[ℝ] F => h • L) h₂)

theorem coordinateDivergence_comp_affineDilation (u : E → E) (x₀ : E) (h : ℝ) (q : E) :
    coordinateDivergence (u ∘ affineDilation x₀ h) q =
      h * coordinateDivergence u (affineDilation x₀ h q) := by
  rw [coordinateDivergence_eq_sum, coordinateDivergence_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change fderiv ℝ ((fun x => u x i) ∘ affineDilation x₀ h) q _ =
    h * fderiv ℝ (fun x => u x i) (affineDilation x₀ h q) _
  rw [fderiv_comp_affineDilation]
  rfl

theorem coordinateDivergence_const_smul (u : E → E) (r : ℝ) (q : E) :
    coordinateDivergence (fun x => r • u x) q = r * coordinateDivergence u q := by
  by_cases hr : r = 0
  · subst r
    simp [coordinateDivergence_eq_sum]
  · let _ : Invertible r := invertibleOfNonzero hr
    rw [coordinateDivergence_eq_sum, coordinateDivergence_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change fderiv ℝ (r • (fun x => u x i)) q _ = r * fderiv ℝ (fun x => u x i) q _
    rw [fderiv_const_smul_of_invertible]
    rfl

/-- Translate and dilate an unweighted chart Lᵖ function, retaining the
exact measure scaling on the rescaled region. -/
theorem memLp_affineDilation {p : ℝ≥0∞} {u : E → ℝ}
    (x₀ : E) (h : ℝ) (hh : h ≠ 0) (Ω : Set E) (hΩ : MeasurableSet Ω)
    (hu : MemLp u p ((volume : Measure E).restrict (affineDilation x₀ h '' Ω))) :
    MemLp (u ∘ affineDilation x₀ h) p ((volume : Measure E).restrict Ω) := by
  let m := ENNReal.ofReal (h ^ 2)
  have hm : m ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hh)).ne'
  have hm' : m ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have heq := affineDilation_volume_image x₀ h hh Ω hΩ
  have hp := (heq.symm ▸ hu : MemLp u p (Measure.map (affineDilation x₀ h)
    (m • (volume : Measure E).restrict Ω))).comp_of_map
      (contDiff_affineDilation x₀ h).continuous.measurable.aemeasurable
  have hs := hp.smul_measure (ENNReal.inv_ne_top.mpr hm)
  rwa [smul_smul, ENNReal.inv_mul_cancel hm hm', one_smul] at hs

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.affineDilation_volume_image
#print axioms PLaplaceGenus.Wolff.memLp_affineDilation
