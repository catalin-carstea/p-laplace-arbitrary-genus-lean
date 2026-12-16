module

public import NaturalGradientPower
public import Mathlib.Analysis.InnerProductSpace.Adjoint

public section

open scoped InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The flux associated to the power of the norm of a transformed
gradient, expressed using the adjoint of the metric factor. -/
def factoredGradientFlux (a : ℝ) (L : E →L[ℝ] E) (v : E) : E :=
  L.adjoint (radialGradientPower a (L v))

theorem norm_factoredGradientFlux_sub_le {a : ℝ} (ha : 0 ≤ a) {L : E →L[ℝ] E}
    {M : ℝ} (hLM : ‖L‖ ≤ M) (x y : E) :
    ‖factoredGradientFlux a L y - factoredGradientFlux a L x‖ ≤
      (1 + a) * M ^ (a + 2) * (‖x‖ + ‖y‖) ^ a * ‖y - x‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hLM
  have hL (v : E) : ‖L v‖ ≤ M * ‖v‖ :=
    (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hLM (norm_nonneg _))
  have hsum : ‖L x‖ + ‖L y‖ ≤ M * (‖x‖ + ‖y‖) := by
    rw [mul_add]
    exact add_le_add (hL _) (hL _)
  let d := radialGradientPower a (L y) - radialGradientPower a (L x)
  change ‖L.adjoint (radialGradientPower a (L y)) - L.adjoint (radialGradientPower a (L x))‖ ≤ _
  rw [← map_sub, show _ - _ = d from rfl]
  have hA : ‖L.adjoint‖ ≤ M := by simpa only [ContinuousLinearMap.adjoint.norm_map] using hLM
  calc
    _ ≤ M * ‖d‖ := (L.adjoint.le_opNorm d).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    _ ≤ M * ((1 + a) * (‖L x‖ + ‖L y‖) ^ a * ‖L y - L x‖) :=
      mul_le_mul_of_nonneg_left (norm_radialGradientPower_sub_le ha _ _) hM
    _ ≤ M * ((1 + a) * (M * (‖x‖ + ‖y‖)) ^ a * (M * ‖y - x‖)) := by
      rw [← map_sub]
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (hL _) (norm_nonneg _) ?_) hM
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsum ha) (by positivity)
      · positivity
    _ = _ := by
      rw [Real.mul_rpow hM (by positivity),
        Real.rpow_add_of_nonneg hM ha (by norm_num),
        show M ^ (2 : ℝ) = M ^ (2 : ℕ) by norm_num]
      ring

theorem inner_factoredGradientFlux_sub_ge {a : ℝ} (ha : 0 ≤ a) {L : E →L[ℝ] E}
    {m : ℝ} (hm : 0 ≤ m) (hL : ∀ v : E, m * ‖v‖ ≤ ‖L v‖) (x y : E) :
    (2 * (2 : ℝ) ^ a)⁻¹ * m ^ (a + 2) * (‖x‖ + ‖y‖) ^ a * ‖y - x‖ ^ 2 ≤
      ⟪factoredGradientFlux a L y - factoredGradientFlux a L x, y - x⟫_ℝ := by
  have hsum : m * (‖x‖ + ‖y‖) ≤ ‖L x‖ + ‖L y‖ := by
    rw [mul_add]
    exact add_le_add (hL _) (hL _)
  simp only [factoredGradientFlux, ← map_sub, ContinuousLinearMap.adjoint_inner_left]
  rw [map_sub L y x]
  refine le_trans ?_ (inner_radialGradientPower_sub_ge ha (L x) (L y))
  calc
    _ = (2 * (2 : ℝ) ^ a)⁻¹ * (m * (‖x‖ + ‖y‖)) ^ a * (m * ‖y - x‖) ^ 2 := by
      rw [Real.mul_rpow hm (by positivity), Real.rpow_add_of_nonneg hm ha (by norm_num),
        show (m ^ (2 : ℝ)) = m ^ (2 : ℕ) by norm_num]
      ring
    _ ≤ _ := by
      refine mul_le_mul ?_ ?_ (sq_nonneg _) (by positivity)
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsum ha) (by positivity)
      · rw [← map_sub]
        exact pow_le_pow_left₀ (by positivity) (hL _) 2

theorem norm_factoredGradientFlux_change_factor_le {a : ℝ} (ha : 0 ≤ a)
    {L P : E →L[ℝ] E} {M : ℝ} (hLM : ‖L‖ ≤ M) (hPM : ‖P‖ ≤ M) (v : E) :
    ‖factoredGradientFlux a L v - factoredGradientFlux a P v‖ ≤
      ((1 + (1 + a) * (2 : ℝ) ^ a) * M ^ (a + 1)) * ‖L - P‖ * ‖v‖ ^ (a + 1) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hLM
  have hLv := (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hLM (norm_nonneg _))
  have hPv := (P.le_opNorm v).trans (mul_le_mul_of_nonneg_right hPM (norm_nonneg _))
  have hs : ‖L v‖ + ‖P v‖ ≤ (2 * M) * ‖v‖ := by
    have h := add_le_add hLv hPv
    linarith
  have hD : ‖(L - P).adjoint‖ = ‖L - P‖ := ContinuousLinearMap.adjoint.norm_map _
  have hP : ‖P.adjoint‖ ≤ M := by simpa only [ContinuousLinearMap.adjoint.norm_map] using hPM
  let X := radialGradientPower a (L v)
  let Y := radialGradientPower a (P v)
  have hX : ‖X‖ ≤ (M * ‖v‖) ^ (a + 1) :=
    (norm_radialGradientPower_of_neg_one_lt (by linarith : -1 < a) (L v)).trans_le
      (Real.rpow_le_rpow (norm_nonneg _) hLv (by linarith))
  have hd : ‖X - Y‖ ≤ (1 + a) * ((2 * M) * ‖v‖) ^ a * (‖L - P‖ * ‖v‖) := by
    refine (norm_radialGradientPower_sub_le ha _ _).trans ?_
    rw [add_comm ‖P v‖ ‖L v‖, ← sub_apply]
    refine mul_le_mul ?_ ((L - P).le_opNorm v) (norm_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hs ha) (by positivity)
  have hdecomp : factoredGradientFlux a L v - factoredGradientFlux a P v =
      (L - P).adjoint X + P.adjoint (X - Y) := by
    have hAdj : (L - P).adjoint = L.adjoint - P.adjoint := map_sub ContinuousLinearMap.adjoint L P
    rw [hAdj, sub_apply, map_sub]
    dsimp [factoredGradientFlux, X, Y]
    abel
  rw [hdecomp]
  calc
    _ ≤ ‖(L - P).adjoint X‖ + ‖P.adjoint (X - Y)‖ := norm_add_le _ _
    _ ≤ ‖L - P‖ * (M * ‖v‖) ^ (a + 1) +
        M * ((1 + a) * ((2 * M) * ‖v‖) ^ a * (‖L - P‖ * ‖v‖)) := by
      apply add_le_add
      · exact ((L - P).adjoint.le_opNorm X).trans (by
          rw [hD]
          exact mul_le_mul_of_nonneg_left hX (norm_nonneg _))
      · exact (P.adjoint.le_opNorm (X - Y)).trans
          (mul_le_mul hP hd (norm_nonneg _) hM)
    _ = _ := by
      rw [Real.mul_rpow hM (norm_nonneg _), Real.mul_rpow (by positivity : 0 ≤ 2 * M) (norm_nonneg _),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hM,
        Real.rpow_add_of_nonneg hM ha (by norm_num),
        Real.rpow_add_of_nonneg (norm_nonneg v) ha (by norm_num),
        Real.rpow_one, Real.rpow_one]
      ring

end PLaplaceGenus

#print axioms PLaplaceGenus.norm_factoredGradientFlux_sub_le
#print axioms PLaplaceGenus.inner_factoredGradientFlux_sub_ge
#print axioms PLaplaceGenus.norm_factoredGradientFlux_change_factor_le
