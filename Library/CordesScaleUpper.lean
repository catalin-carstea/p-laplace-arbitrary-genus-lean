import TauPlanarCordes

open Matrix
open scoped Matrix.Norms.Frobenius

noncomputable section

namespace PLaplaceGenus

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- A uniform positive lower diagonal bound controls the Cordes
normalization, with the same bound after adding any scalar viscosity. -/
theorem nonneg_and_le_inv_adjustedCordesScale_of_diagonal_lower
    (A : Mat) {l d : ℝ} (hl : 0 < l) (hd : 0 ≤ d)
    (h₀ : l ≤ A 0 0) (h₁ : l ≤ A 1 1) :
    let γ := planarCordesScale A
    0 ≤ γ / (1 + d * γ) ∧ γ / (1 + d * γ) ≤ l⁻¹ := by
  intro γ
  have hA : A ≠ 0 := by
    intro he
    rw [he, Matrix.zero_apply] at h₀
    exact hl.not_ge h₀
  have hDen : 0 < ‖A‖ ^ 2 := pow_pos (norm_pos_iff.2 hA) _
  have hTr : 0 ≤ A.trace := by rw [Matrix.trace_fin_two]; linarith
  have hγ : 0 ≤ γ := div_nonneg hTr hDen.le
  have hγle : γ ≤ l⁻¹ := by
    change A.trace / ‖A‖ ^ 2 ≤ l⁻¹
    rw [inv_eq_one_div, div_le_div_iff₀ hDen hl, one_mul, Matrix.trace_fin_two,
      norm_sq_frobenius_fin_two]
    have hL := mul_le_mul_of_nonneg_right h₀ (hl.le.trans h₀)
    have hR := mul_le_mul_of_nonneg_right h₁ (hl.le.trans h₁)
    nlinarith only [hL, hR, sq_nonneg (A 0 1), sq_nonneg (A 1 0)]
  have hden : 1 ≤ 1 + d * γ := le_add_of_nonneg_right (mul_nonneg hd hγ)
  refine ⟨div_nonneg hγ (zero_le_one.trans hden), ?_⟩
  exact (div_le_self hγ hden).trans hγle

end PLaplaceGenus

#print axioms PLaplaceGenus.nonneg_and_le_inv_adjustedCordesScale_of_diagonal_lower
