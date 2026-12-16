import FlatFaceHessianControlsGradient

open Filter MeasureTheory TauCeti TopologicalSpace Set
open scoped ENNReal Matrix.Norms.Frobenius

noncomputable section

namespace PLaplaceGenus

private abbrev E := NormalPlane
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 2600000 in
/-- Turn the matrix Cordes seminorm for a squared cutoff into a bound on
the full H² graph norm with a fixed numerical loss. -/
theorem flatFace_squaredCutoff_H2_norm_bound {a : ℝ}
    (v : W1p Vol (normalHalfSpace a) 2) (w : Wkp Vol (normalHalfSpace a) 2 2)
    (hw₀ : Wkp.firstOrder 1 w ∈ w1p0Submodule Vol (normalHalfSpace a) 2)
    {η : E → ℝ} (hη : ∀ x, |η x| ≤ 1)
    (hw : (Wkp.value 2 w : E → ℝ) =ᵐ[(Vol).restrict (normalHalfSpace (E := ℝ) a : Set E)]
      fun x => η x ^ 2 * W1p.value v x) :
    let ν := (Vol).restrict (normalHalfSpace (E := ℝ) a : Set E)
    ‖w‖ ≤ 2 * ‖W1p.value v‖ +
      5 * (eLpNorm (fun x => normalPlaneOperatorMatrixL (Wkp.iteratedGradient 1 w x)) 2 ν).toReal := by
  intro ν
  let S := fun x => normalPlaneOperatorMatrixL (Wkp.iteratedGradient 1 w x)
  let d := (eLpNorm S 2 ν).toReal
  have hF : ‖Wkp.value 2 w‖ ≤ ‖W1p.value v‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.memLp (W1p.value v)).eLpNorm_ne_top
    apply eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
    filter_upwards [hw] with x hx
    rw [hx, norm_mul, norm_pow, Real.norm_eq_abs (η x)]
    calc
      _ ≤ 1 ^ 2 * ‖W1p.value v x‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hη x) _) (norm_nonneg _)
      _ = _ := by ring
  have hD : ‖Wkp.iteratedGradient 1 w‖ ≤ 4 * d := by
    have hMem := normalPlaneOperatorMatrixL.comp_memLp' (Lp.memLp (Wkp.iteratedGradient 1 w))
    have h : eLpNorm ((Wkp.iteratedGradient 1 w : Lp (E →L[ℝ] E) 2 ν) : E → E →L[ℝ] E) 2 ν
        ≤ ENNReal.ofReal 4 * eLpNorm S 2 ν :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 w))
        (Eventually.of_forall fun x => normalPlaneOperator_norm_le_four_mul_matrix_norm (Wkp.iteratedGradient 1 w x)) 2
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hMem.eLpNorm_ne_top) h
    rw [← Lp.norm_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4)] at ht
    exact ht
  have hG := flatFace_firstOrder_gradient_le_value_add_matrixHessian w hw₀
  have hFirst : ‖Wkp.firstOrder 1 w‖ ≤ 2 * ‖W1p.value v‖ + d := by
    have h := W1p.norm_le_norm_value_add_norm_gradient (Wkp.firstOrder 1 w)
    rw [Wkp.value_firstOrder 1 w] at h hG
    linarith only [h, hG, hF]
  have h := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 w
  rw [← Wkp.firstOrder_one w] at h
  change ‖w‖ ≤ 2 * ‖W1p.value v‖ + 5 * d
  calc
    _ ≤ ‖Wkp.firstOrder 1 w‖ + ‖Wkp.iteratedGradient 1 w‖ := h
    _ ≤ (2 * ‖W1p.value v‖ + d) + 4 * d := add_le_add hFirst hD
    _ = _ := by ring

end PLaplaceGenus

#print axioms PLaplaceGenus.flatFace_squaredCutoff_H2_norm_bound
