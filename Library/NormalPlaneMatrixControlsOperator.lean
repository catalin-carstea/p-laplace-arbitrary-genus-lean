import NormalPlaneOperatorPairing

open Matrix TauCeti InnerProductSpace ContinuousLinearMap
open scoped Matrix.Norms.Frobenius InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev E := NormalPlane
private abbrev b := normalPlaneBasis

/-- The Frobenius weak Hessian bound controls its weak operator norm. -/
theorem normalPlaneOperator_norm_le_four_mul_matrix_norm (D : E →L[ℝ] E) :
    ‖D‖ ≤ 4 * ‖normalPlaneOperatorMatrixL D‖ := by
  let M := normalPlaneOperatorMatrixL D
  have hM : 0 ≤ ‖M‖ := norm_nonneg M
  have hEntry (i j : Fin 2) : |M i j| ≤ ‖M‖ := by
    exact_mod_cast Matrix.nnNorm_apply_le_frobenius_nnNorm M i j
  have hVec (x : E) : x = ⟪b 0, x⟫_ℝ • b 0 + ⟪b 1, x⟫_ℝ • b 1 := by
    simpa only [Fin.sum_univ_two, OrthonormalBasis.repr_apply_apply] using (b.sum_repr x).symm
  have hColumn (j : Fin 2) : ‖D (b j)‖ ≤ 2 * ‖M‖ := by
    have h := norm_add_le (⟪b 0, D (b j)⟫_ℝ • b 0) (⟪b 1, D (b j)⟫_ℝ • b 1)
    rw [← hVec (D (b j))] at h
    have h' : ‖D (b j)‖ ≤ |M 0 j| + |M 1 j| := by
      change ‖D (b j)‖ ≤ |⟪b 0, D (b j)⟫_ℝ| + |⟪b 1, D (b j)⟫_ℝ|
      simpa only [norm_smul, OrthonormalBasis.norm_eq_one, mul_one, Real.norm_eq_abs] using h
    exact h'.trans ((add_le_add (hEntry 0 j) (hEntry 1 j)).trans_eq (two_mul _).symm)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hCoeff (i : Fin 2) : |⟪b i, x⟫_ℝ| ≤ ‖x‖ := by
    simpa only [OrthonormalBasis.norm_eq_one, one_mul] using abs_real_inner_le_norm (b i) x
  have hc (i : Fin 2) : ‖⟪b i, x⟫_ℝ • D (b i)‖ ≤ ‖x‖ * (2 * ‖M‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hCoeff i) (hColumn i) (norm_nonneg _) (norm_nonneg _)
  have he := congrArg D (hVec x)
  rw [map_add, map_smul, map_smul] at he
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (hc 0) (hc 1)).trans_eq ?_)
  ring

end PLaplaceGenus

#print axioms PLaplaceGenus.normalPlaneOperator_norm_le_four_mul_matrix_norm
