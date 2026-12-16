import WeightedChartPCell
import Mathlib.Analysis.Complex.Norm

open Matrix Complex
open scoped ComplexConjugate

noncomputable section

namespace PLaplaceGenus

/-- The z derivative of uₓ - i*uᵧ for a symmetric Hessian, in the
orientation of the ordered planar coordinates. -/
def complexGradientZ (H : Mat₂) : ℂ :=
  Complex.mk ((H 0 0 - H 1 1) / 2) (-H 0 1)

/-- The bar-z derivative is real when the mixed derivatives agree. -/
def complexGradientBarZ (H : Mat₂) : ℂ :=
  ((H 0 0 + H 1 1) / 2 : ℝ)

/-- The complex coefficient encoding the anisotropy of a positive
principal matrix in the first-order complex-gradient equation. -/
def gradientBeltramiCoeff (B : Mat₂) : ℂ :=
  Complex.mk (-(B 0 0 - B 1 1) / (2 * (B 0 0 + B 1 1)))
    (-(B 0 1) / (B 0 0 + B 1 1))

private theorem posDef_mat₂_symmetric {B : Mat₂} (hB : B.PosDef) : B 0 1 = B 1 0 := by
  have h := congrArg (fun C : Mat₂ => C 1 0) hB.isHermitian
  simpa only [Matrix.conjTranspose_apply, star_trivial] using h

/-- Positive definiteness gives the strict Beltrami ellipticity bound,
independently of the Hessian or right hand side. -/
theorem norm_gradientBeltramiCoeff_add_norm_conj_lt_one {B : Mat₂} (hB : B.PosDef) :
    ‖gradientBeltramiCoeff B‖ + ‖conj (gradientBeltramiCoeff B)‖ < 1 := by
  have h₀ : 0 < B 0 0 := hB.diag_pos
  have h₁ : 0 < B 1 1 := hB.diag_pos
  have htr : 0 < B 0 0 + B 1 1 := add_pos h₀ h₁
  have hdet := hB.det_pos
  rw [det_fin_two, ← posDef_mat₂_symmetric hB, ← pow_two] at hdet
  let μ := gradientBeltramiCoeff B
  have hnorm : ‖μ‖ ^ 2 = ((B 0 0 - B 1 1) / (2 * (B 0 0 + B 1 1))) ^ 2 +
      (B 0 1 / (B 0 0 + B 1 1)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (-(B 0 0 - B 1 1) / (2 * (B 0 0 + B 1 1))) *
        (-(B 0 0 - B 1 1) / (2 * (B 0 0 + B 1 1))) +
      (-B 0 1 / (B 0 0 + B 1 1)) * (-B 0 1 / (B 0 0 + B 1 1)) = _
    ring
  have hs : (‖μ‖ + ‖μ‖) ^ 2 < (1 : ℝ) ^ 2 := by
    rw [← two_mul, mul_pow, hnorm]
    have htr2 : 0 < (B 0 0 + B 1 1) ^ 2 := sq_pos_of_pos htr
    apply (mul_lt_mul_iff_right₀ htr2).mp
    field_simp [htr.ne']
    nlinarith
  change ‖μ‖ + ‖conj μ‖ < 1
  rw [Complex.norm_conj]
  exact (sq_lt_sq₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one).1 hs

/-- A real uniformly elliptic nondivergence equation for a Hessian
becomes a generalized complex-gradient Beltrami equation with its
explicit lower-order term. -/
theorem complexGradientBeltrami_of_nondivergence {B H : Mat₂} (hB : B.PosDef)
    (F : ℝ) (hEq : B 0 0 * H 0 0 + 2 * B 0 1 * H 0 1 + B 1 1 * H 1 1 + F = 0) :
    complexGradientBarZ H =
      gradientBeltramiCoeff B * complexGradientZ H +
        conj (gradientBeltramiCoeff B) * conj (complexGradientZ H) -
        ((F / (B 0 0 + B 1 1) : ℝ) : ℂ) := by
  have hb0 : 0 < B 0 0 := hB.diag_pos
  have hb1 : 0 < B 1 1 := hB.diag_pos
  have htr : 0 < B 0 0 + B 1 1 := add_pos hb0 hb1
  apply Complex.ext
  · simp only [complexGradientBarZ, complexGradientZ, gradientBeltramiCoeff, ofReal_re, add_re,
      sub_re, mul_re, conj_re, conj_im]
    field_simp [htr.ne']
    linarith
  · simp only [complexGradientBarZ, complexGradientZ, gradientBeltramiCoeff, ofReal_im, add_im,
      sub_im, mul_im, conj_re, conj_im, sub_zero]
    ring

end PLaplaceGenus

#print axioms PLaplaceGenus.norm_gradientBeltramiCoeff_add_norm_conj_lt_one
#print axioms PLaplaceGenus.complexGradientBeltrami_of_nondivergence
