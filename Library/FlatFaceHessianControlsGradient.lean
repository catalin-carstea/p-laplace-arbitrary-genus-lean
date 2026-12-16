import FlatFaceWeightedCordes
import NormalPlaneMatrixControlsOperator

open Filter MeasureTheory Matrix TopologicalSpace TauCeti Set InnerProductSpace
open scoped ENNReal InnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace PLaplaceGenus

private abbrev E := NormalPlane
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 2600000 in
/-- A zero-trace H² jet has its full H¹ norm controlled by its value and
Cordes matrix seminorm. This supplies the lower-order bounds for the
strong lower-exponent compactness argument. -/
theorem flatFace_firstOrder_gradient_le_value_add_matrixHessian {a : ℝ}
    (w : Wkp Vol (normalHalfSpace a) 2 2)
    (hw : Wkp.firstOrder 1 w ∈ w1p0Submodule Vol (normalHalfSpace a) 2) :
    let ν := (Vol).restrict (normalHalfSpace (E := ℝ) a : Set E)
    ‖W1p.gradient (Wkp.firstOrder 1 w)‖ ≤ ‖W1p.value (Wkp.firstOrder 1 w)‖ +
      (eLpNorm (fun x => normalPlaneOperatorMatrixL (Wkp.iteratedGradient 1 w x)) 2 ν).toReal := by
  intro ν
  let v := Wkp.firstOrder 1 w
  let f := W1p.value v
  let g := W1p.gradient v
  let t := (traceCLM ℝ E).compLpL 2 ν (Wkp.iteratedGradient 1 w)
  have ht : (t : E → ℝ) =ᵐ[ν] (fun x => traceCLM ℝ E (Wkp.iteratedGradient 1 w x)) :=
    (traceCLM ℝ E).coeFn_compLpL _
  have hI := integral_gradient_inner_eq_neg_weakHessian_trace w v hw
  change (∫ x, ⟪g x, g x⟫_ℝ ∂ν) = -(∫ x, f x * traceCLM ℝ E (Wkp.iteratedGradient 1 w x) ∂ν) at hI
  have hE : ‖g‖ ^ 2 = -⟪f, t⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine hI.trans ?_
    congr 1
    exact integral_congr_ae (ht.mono fun x hx => by
      change f x * traceCLM ℝ E (Wkp.iteratedGradient 1 w x) = ⟪f x, t x⟫_ℝ
      rw [Real.inner_apply, hx, mul_comm])
  have h := norm_inner_le_norm (𝕜 := ℝ) f t
  have hgt : ‖g‖ ^ 2 ≤ ‖f‖ * ‖t‖ :=
    hE.le.trans ((neg_le_abs _).trans h)
  have hL : ‖g‖ ≤ ‖f‖ + ‖t‖ := by
    by_contra! hh
    have hs := sq_lt_sq' (by linarith [norm_nonneg g, norm_nonneg f, norm_nonneg t]) hh
    nlinarith [sq_nonneg ‖f‖, sq_nonneg ‖t‖, mul_nonneg (norm_nonneg f) (norm_nonneg t)]
  have hte : ‖t‖ = (eLpNorm (fun x => normalPlaneOperatorMatrixL (Wkp.iteratedGradient 1 w x)) 2 ν).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae ht, flatFace_matrix_eLpNorm_eq_trace w hw]
  simpa only [hte] using hL

end PLaplaceGenus

#print axioms PLaplaceGenus.flatFace_firstOrder_gradient_le_value_add_matrixHessian
