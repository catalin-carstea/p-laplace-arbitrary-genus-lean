import TauPlanarCordes

open Matrix
open scoped Matrix.Norms.Frobenius

noncomputable section

namespace PLaplaceGenus
private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℝ

/-- Adding scalar viscosity preserves a Cordes contraction. This allows
the regularization used for boundary difference quotients to have a
positive ellipticity floor while keeping the same normalized defect. -/
theorem planarCordes_add_scalar_viscosity
    (A : Mat₂) {γ δ q : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hq : 0 ≤ q)
    (hA : ‖(1 : Mat₂) - γ • A‖ ≤ q) :
    ‖(1 : Mat₂) - (γ / (1 + δ * γ)) • (A + δ • (1 : Mat₂))‖ ≤ q := by
  let r : ℝ := 1 + δ * γ
  have hr : 1 ≤ r := by dsimp [r]; nlinarith [mul_nonneg hδ hγ]
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have he : (1 : Mat₂) - (γ / r) • (A + δ • (1 : Mat₂)) =
      r⁻¹ • ((1 : Mat₂) - γ • A) := by
    simp only [smul_add, smul_sub, smul_smul]
    have h₁ : γ / r * δ = 1 - r⁻¹ := by
      dsimp [r] at *
      field_simp
      ring
    have h₂ : γ / r = r⁻¹ * γ := by ring
    rw [h₁, h₂, sub_smul, one_smul]
    abel
  change ‖(1 : Mat₂) - (γ / r) • (A + δ • (1 : Mat₂))‖ ≤ q
  rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le)]
  calc
    _ ≤ r⁻¹ * q := mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr hr₀.le)
    _ ≤ 1 * q := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hr) hq
    _ = q := one_mul q

end PLaplaceGenus

#print axioms PLaplaceGenus.planarCordes_add_scalar_viscosity
