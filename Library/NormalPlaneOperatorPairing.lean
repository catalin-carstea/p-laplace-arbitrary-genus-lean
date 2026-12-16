import FlatFaceCordes

open Matrix TauCeti InnerProductSpace ContinuousLinearMap
open scoped Matrix.Norms.Frobenius InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev E := NormalPlane
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
private abbrev b := normalPlaneBasis

theorem normalPlaneOperatorMatrix_comp (P H : E →L[ℝ] E) :
    normalPlaneOperatorMatrixL (P ∘L H) = normalPlaneOperatorMatrixL P * normalPlaneOperatorMatrixL H := by
  ext i j
  rw [Matrix.mul_apply]
  change ⟪b i, P (H (b j))⟫_ℝ = ∑ k, ⟪b i, P (b k)⟫_ℝ * ⟪b k, H (b j)⟫_ℝ
  have hVec : (∑ k, ⟪b k, H (b j)⟫_ℝ • b k) = H (b j) := by
    simpa only [← OrthonormalBasis.repr_apply_apply] using b.sum_repr (H (b j))
  have h₁ : P (H (b j)) = ∑ k, ⟪b k, H (b j)⟫_ℝ • P (b k) := by
    calc
      _ = P (∑ k, ⟪b k, H (b j)⟫_ℝ • b k) := congrArg P hVec.symm
      _ = _ := by simp only [map_sum, map_smul]
  rw [h₁, inner_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_right, mul_comm]

theorem normalPlaneOperatorMatrix_trace (H : E →L[ℝ] E) :
    (normalPlaneOperatorMatrixL H).trace = traceCLM ℝ E H := by
  rw [Matrix.trace, traceCLM_apply, LinearMap.trace_eq_sum_inner _ b]
  rfl

theorem normalPlaneOperatorMatrix_id :
    normalPlaneOperatorMatrixL (ContinuousLinearMap.id ℝ E) = (1 : Mat) := by
  ext i j
  change ⟪b i, b j⟫_ℝ = _
  rw [Matrix.one_apply]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one, one_pow]
  · rw [ite_eq_right h]
    exact b.orthonormal.2 h

private theorem matrix_trace_mul_of_symm (A H : Mat) (hA : ∀ i j, A j i = A i j) :
    (A * H).trace = ∑ i, ∑ j, A i j * H i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hA i j]

/-- Matrix contraction with the symmetric principal part reads exactly the
actual trace of the composed operator used in the weak equation. -/
theorem trace_comp_eq_sum_normalPlaneOperatorPairing (P H : E →L[ℝ] E)
    (hP : ∀ i j, normalPlaneOperatorMatrixL P j i = normalPlaneOperatorMatrixL P i j) :
    traceCLM ℝ E (P ∘L H) =
      ∑ i, ∑ j, normalPlaneOperatorMatrixL P i j * normalPlaneOperatorMatrixL H i j := by
  rw [← normalPlaneOperatorMatrix_trace, normalPlaneOperatorMatrix_comp, matrix_trace_mul_of_symm _ _ hP]

end PLaplaceGenus

#print axioms PLaplaceGenus.trace_comp_eq_sum_normalPlaneOperatorPairing
