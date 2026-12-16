import TauPlanarCordes

open Matrix
open scoped Matrix.Norms.Frobenius

noncomputable section

namespace PLaplaceGenus

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- The actual equation of a squared cutoff keeps the same Cordes defect;
the Hessian product errors are paired with the controlled normalized matrix. -/
theorem cordes_sqCutoff_source
    (A H W : Mat) {η S q : ℝ}
    (hA : ‖(1 : Mat) - A‖ ≤ q)
    (hEq : (∑ i, ∑ j, A i j * H i j) + S = 0) :
    let E := W - η ^ 2 • H
    let F := -(η ^ 2 * S) + ∑ i, ∑ j, A i j * E i j
    W.trace - F = ∑ i, ∑ j, ((1 : Mat) - A) i j * W i j ∧
      |F| ≤ η ^ 2 * |S| + (‖(1 : Mat)‖ + q) * ‖E‖ := by
  intro E F
  have hAE : (∑ i, ∑ j, A i j * E i j) =
      (∑ i, ∑ j, A i j * W i j) - η ^ 2 * (∑ i, ∑ j, A i j * H i j) := by
    simp only [E, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    ring
  have hF : F = ∑ i, ∑ j, A i j * W i j := by
    change -(η ^ 2 * S) + (∑ i, ∑ j, A i j * E i j) = _
    rw [hAE, eq_neg_of_add_eq_zero_left hEq]
    ring
  constructor
  · rw [hF, Matrix.trace_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ite_true, ite_false]
    ring
  · have hAN : ‖A‖ ≤ ‖(1 : Mat)‖ + q := by
      have h := norm_sub_le (1 : Mat) ((1 : Mat) - A)
      rw [sub_sub_cancel] at h
      exact h.trans (add_le_add (le_refl _) hA)
    change |-(η ^ 2 * S) + ∑ i, ∑ j, A i j * E i j| ≤ _
    calc
      _ ≤ |-(η ^ 2 * S)| + |∑ i, ∑ j, A i j * E i j| := abs_add_le _ _
      _ ≤ η ^ 2 * |S| + (‖(1 : Mat)‖ + q) * ‖E‖ := by
        rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg η)]
        exact add_le_add le_rfl
          ((abs_planar_hessian_pairing_le A E).trans (mul_le_mul_of_nonneg_right hAN (norm_nonneg _)))

end PLaplaceGenus

#print axioms PLaplaceGenus.cordes_sqCutoff_source
