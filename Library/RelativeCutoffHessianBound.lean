import WeakHessianRelativeCutoff
import FlatFaceCordes

open Filter Set MeasureTheory TopologicalSpace TauCeti InnerProductSpace
open scoped ENNReal ContDiff Gradient InnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace PLaplaceGenus

private abbrev E := NormalPlane
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem gradient_sq_cutoff {η : E → ℝ} (hη : ContDiff ℝ (∞ : ℕ∞ω) η) (x : E) :
    ∇ (fun y => (η y)^2) x = (2 * η x) • ∇ η x := by
  have hx := ((hη.differentiable (by simp)) x).hasFDerivAt.pow 2
  simp only [gradient, hx.fderiv, Nat.reduceSub, pow_one, two_nsmul, ← two_mul, map_smul]

theorem norm_normalPlaneOperatorMatrixL_le (D : E →L[ℝ] E) :
    ‖normalPlaneOperatorMatrixL D‖ ≤ 2 * ‖D‖ := by
  let b := normalPlaneBasis
  have h (i j : Fin 2) : normalPlaneOperatorMatrixL D i j ^ 2 ≤ ‖D‖ ^ 2 := by
    rw [← sq_abs (normalPlaneOperatorMatrixL D i j)]
    apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg D)).2
    change |⟪b i, D (b j)⟫_ℝ| ≤ ‖D‖
    have hg := abs_real_inner_le_norm (b i) (D (b j))
    have hd := D.le_opNorm (b j)
    rw [OrthonormalBasis.norm_eq_one, one_mul] at hg
    rw [OrthonormalBasis.norm_eq_one, mul_one] at hd
    exact hg.trans hd
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [norm_sq_frobenius_fin_two]
  nlinarith only [h 0 0, h 0 1, h 1 0, h 1 1]

set_option maxHeartbeats 3800000 in
/-- The squared-cutoff Hessian has errors involving the weighted
gradient and the unweighted potential. -/
theorem ae_sqCutoff_weakHessian_error_bound
    {U H : Opens E} (hUH : U ≤ H)
    (u : Wkp Vol U 2 2) (w : Wkp Vol H 2 2)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η)
    (hw : (Wkp.value 2 w : E → ℝ) =ᵐ[(Vol).restrict (U : Set E)]
      fun x => η x ^ 2 * Wkp.value 2 u x)
    {B B₂ : ℝ} (hB : ∀ x, ‖∇ η x‖ ≤ B)
    (hB₂ : ∀ x, ‖fderiv ℝ (∇ (fun y => η y ^ 2)) x‖ ≤ B₂) :
    ∀ᵐ x ∂(Vol).restrict (U : Set E),
      ‖Wkp.iteratedGradient 1 w x - η x ^ 2 • Wkp.iteratedGradient 1 u x‖ ≤
        (4 * B) * ‖η x • W1p.gradient (Wkp.firstOrder 1 u) x‖ + B₂ * ‖Wkp.value 2 u x‖ := by
  let v := Wkp.restrictL hUH 2 w
  let z := fun x => η x ^ 2
  have hz := hη.pow 2
  have hwv := (Wkp.value_restrictL_ae hUH 2 w).trans hw
  have hDv := Wkp.iteratedGradient_one_ae_eq_of_value_ae_eq_mul hz hwv
  filter_upwards [Wkp.iteratedGradient_restrictL_ae hUH 1 w, hDv] with x hD hx
  let a := W1p.gradient (Wkp.firstOrder 1 u) x
  let R := (innerSL ℝ (∇ z x)).smulRight a
  let S := (innerSL ℝ a).smulRight (∇ z x)
  let T := Wkp.value 2 u x • fderiv ℝ (∇ z) x
  have hE : Wkp.iteratedGradient 1 w x - η x ^ 2 • Wkp.iteratedGradient 1 u x = R + S + T := by
    rw [← hD, hx]
    rw [← Wkp.gradient_firstOrder_one]
    dsimp only [z, R, S, T, a]
    abel
  have hg : ‖∇ z x‖ * ‖a‖ ≤ (2 * B) * ‖η x • a‖ := by
    rw [gradient_sq_cutoff hη, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    have hn := mul_le_mul_of_nonneg_right (hB x) (show 0 ≤ (2 : ℝ) * |η x| * ‖a‖ by positivity)
    nlinarith only [hn]
  have hR : ‖R‖ ≤ (2 * B) * ‖η x • a‖ := by
    dsimp only [R]
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
    exact hg
  have hS : ‖S‖ ≤ (2 * B) * ‖η x • a‖ := by
    dsimp only [S]
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]
    exact hg
  have hT : ‖T‖ ≤ B₂ * ‖Wkp.value 2 u x‖ := by
    dsimp only [T]
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB₂ x) (norm_nonneg _)
  rw [hE]
  have hn := (norm_add_le (R + S) T).trans
    (add_le_add ((norm_add_le R S).trans (add_le_add hR hS)) hT)
  nlinarith only [hn]

end PLaplaceGenus

#print axioms PLaplaceGenus.norm_normalPlaneOperatorMatrixL_le
#print axioms PLaplaceGenus.ae_sqCutoff_weakHessian_error_bound
