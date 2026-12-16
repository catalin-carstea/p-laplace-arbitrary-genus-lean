import BeltramiJacobianIBP
import BeltramiRadialCutoff

open Complex Set Filter
open scoped ContDiff Topology

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

def chartRealSquaredGradient (φ : E → ℝ) (x : E) : ℝ :=
  (fderiv ℝ φ x (e 0)) ^ 2 + (fderiv ℝ φ x (e 1)) ^ 2

def chartComplexSquaredGradient (f : E → ℂ) (x : E) : ℝ :=
  ‖fderiv ℝ f x (e 0)‖ ^ 2 + ‖fderiv ℝ f x (e 1)‖ ^ 2

private theorem realDerivative_pair (D : E →L[ℝ] ℝ) (v : E) :
    D v = D (e 0) * v 0 + D (e 1) * v 1 := by
  have h := congrArg D ((e).sum_repr v)
  simpa only [Fin.sum_univ_two, EuclideanSpace.basisFun_repr, map_add, map_smul, smul_eq_mul, mul_comm] using h.symm

private theorem twice_mul_le_young (a b t : ℝ) (ht : 0 < t) :
    2 * a * b ≤ t * a ^ 2 + t⁻¹ * b ^ 2 := by
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [mul_add, show t * (t⁻¹ * b ^ 2) = b ^ 2 by field_simp]
  nlinarith [sq_nonneg (t * a - b)]

/-- The signed Jacobian primitive has a controlled cutoff derivative,
with the same nonnegative radial factor multiplying both energy terms. -/
theorem abs_chartJacobianCurrent_radial_test_le
    {f : E → ℂ} {φ : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hφ : DifferentiableAt ℝ φ x) {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    let w := radialBeltramiJacobianFactor ε (‖f x‖ ^ 2)
    |fderiv ℝ (fun x => φ x ^ 2) x (chartJacobianCurrent (radialBeltramiField ε f) x)| ≤
      t * ((φ x) ^ 2 * w * chartComplexSquaredGradient f x) +
        t⁻¹ * (w * ‖f x‖ ^ 2 * chartRealSquaredGradient φ x) := by
  intro w
  let F := radialBeltramiField ε f
  let A := ‖fderiv ℝ f x (e 0)‖
  let B := ‖fderiv ℝ f x (e 1)‖
  let X := |fderiv ℝ φ x (e 0)|
  let Y := |fderiv ℝ φ x (e 1)|
  have hW : 0 ≤ w := radialBeltramiJacobianFactor_nonneg hε (sq_nonneg _)
  have hD (i : Fin 2) : fderiv ℝ (fun x => φ x ^ 2) x (e i) =
      2 * φ x * fderiv ℝ φ x (e i) := by
    have h := (hφ.hasFDerivAt.pow 2).fderiv
    simp only [Nat.reduceSub, pow_one] at h
    rw [h]
    simp only [smul_apply, two_nsmul, smul_eq_mul, two_mul]
  have hQ (i : Fin 2) : |(F x).re| * |(fderiv ℝ F x (e i)).im| ≤
      w * (‖f x‖ * ‖fderiv ℝ f x (e i)‖) :=
    (mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
      (abs_nonneg _) (norm_nonneg _)).trans (norm_radialBeltramiField_mul_norm_fderiv_le hf hε (e i))
  rw [realDerivative_pair, hD, hD]
  change |(2 * φ x * fderiv ℝ φ x (e 0)) * ((F x).re * (fderiv ℝ F x (e 1)).im) +
      (2 * φ x * fderiv ℝ φ x (e 1)) * (-((F x).re * (fderiv ℝ F x (e 0)).im))| ≤ _
  calc
    _ ≤ (2 * |φ x| * X) * (|(F x).re| * |(fderiv ℝ F x (e 1)).im|) +
        (2 * |φ x| * Y) * (|(F x).re| * |(fderiv ℝ F x (e 0)).im|) := by
      simpa only [abs_mul, abs_neg, abs_two, X, Y] using abs_add_le
        ((2 * φ x * fderiv ℝ φ x (e 0)) * ((F x).re * (fderiv ℝ F x (e 1)).im))
        ((2 * φ x * fderiv ℝ φ x (e 1)) * (-((F x).re * (fderiv ℝ F x (e 0)).im)))
    _ ≤ (2 * |φ x| * X) * (w * (‖f x‖ * B)) + (2 * |φ x| * Y) * (w * (‖f x‖ * A)) :=
      add_le_add (mul_le_mul_of_nonneg_left (hQ 1) (by positivity))
        (mul_le_mul_of_nonneg_left (hQ 0) (by positivity))
    _ = w * (2 * (|φ x| * B) * (‖f x‖ * X) + 2 * (|φ x| * A) * (‖f x‖ * Y)) := by ring
    _ ≤ w * ((t * (|φ x| * B) ^ 2 + t⁻¹ * (‖f x‖ * X) ^ 2) +
            (t * (|φ x| * A) ^ 2 + t⁻¹ * (‖f x‖ * Y) ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (twice_mul_le_young _ _ _ ht) (twice_mul_le_young _ _ _ ht)) hW
    _ = _ := by
      simp only [chartComplexSquaredGradient, chartRealSquaredGradient, X, Y, A, B, sq_abs, mul_pow]
      ring

end PLaplaceGenus

#print axioms PLaplaceGenus.abs_chartJacobianCurrent_radial_test_le
