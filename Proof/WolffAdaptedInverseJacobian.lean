import WeakGradientCoordinates
import MetricSupport.Reconstruction
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section

open Matrix ContinuousLinearMap
open scoped Matrix

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "matrixOperator" => Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)

/-- A two-dimensional matrix with bounded entries has bounded Euclidean
operator norm. -/
theorem norm_toEuclideanCLM_le_of_entry_bound (P : Mat₂) {M : ℝ} (hM : 0 ≤ M)
    (hP : ∀ i j, |P i j| ≤ M) : ‖matrixOperator P‖ ≤ 4*M := by
  apply opNorm_le_bound _ (by positivity)
  intro x
  let y := matrixOperator P x
  have hy (i : Fin 2) : |y i| ≤ 2*M*‖x‖ := by
    have hread : y i = P i 0 * x 0 + P i 1 * x 1 := by
      have he := congrFun (Matrix.ofLp_toEuclideanCLM P x) i
      simpa only [y, mulVec, dotProduct, Fin.sum_univ_two] using he
    rw [hread]
    calc
      _ ≤ |P i 0 * x 0| + |P i 1 * x 1| := abs_add_le ..
      _ ≤ M*‖x‖ + M*‖x‖ := by
        rw [abs_mul, abs_mul]
        exact add_le_add
          (mul_le_mul (hP i 0) (PiLp.norm_apply_le x 0) (abs_nonneg _) hM)
          (mul_le_mul (hP i 1) (PiLp.norm_apply_le x 1) (abs_nonneg _) hM)
      _ = _ := by ring
  change ‖y‖ ≤ 4*M*‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h0 := pow_le_pow_left₀ (abs_nonneg (y 0)) (hy 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg (y 1)) (hy 1) 2
  rw [sq_abs] at h0 h1
  nlinarith [sq_nonneg (M*‖x‖)]

/-- The actual inverse of an adapted Jacobian has a uniform operator
bound from its entry bound and a positive determinant gap. -/
theorem norm_toEuclideanCLM_inverse_le (P : Mat₂) {M a : ℝ} (hM : 0 ≤ M)
    (hP : ∀ i j, |P i j| ≤ M) (ha : 0 < a) (hdet : a ≤ |P.det|) :
    ‖matrixOperator (P⁻¹)‖ ≤ 4 * (M / a) := by
  apply norm_toEuclideanCLM_le_of_entry_bound _ (div_nonneg hM ha.le)
  intro i j
  have hA : |P.adjugate i j| ≤ M := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, hP]
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv]
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul hA (by simpa only [one_div] using one_div_le_one_div_of_le ha hdet)
    (inv_nonneg.mpr (abs_nonneg _)) hM

/-- The matrix inverse bound applies to the derivative of an actual
inverse coordinate chart. -/
theorem norm_inverseLinearMap_le_of_jacobian {A B : E →L[ℝ] E}
    (hBA : B * A = 1) {M a : ℝ} (hM : 0 ≤ M)
    (hP : ∀ i j, |euclideanJacobian A i j| ≤ M) (ha : 0 < a)
    (hdet : a ≤ |(euclideanJacobian A).det|) :
    ‖B‖ ≤ 4 * (M / a) := by
  let P : Mat₂ := euclideanJacobian A
  let G : E →L[ℝ] E := matrixOperator (P⁻¹)
  have hA : matrixOperator P = A := by
    apply ContinuousLinearMap.coe_injective
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_toMatrix _ _ _
  have hunit : IsUnit P.det := isUnit_iff_ne_zero.mpr (abs_pos.mp (ha.trans_le hdet))
  have hG : A * G = 1 := by
    change A * matrixOperator (P⁻¹) = 1
    rw [← hA, ← map_mul, Matrix.mul_nonsing_inv P hunit, map_one]
  have hBG : B = G := by
    calc
      B = B * (A * G) := by rw [hG,mul_one]
      _ = G := by rw [← mul_assoc,hBA,one_mul]
  rw [hBG]
  exact norm_toEuclideanCLM_inverse_le P hM hP ha hdet


end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.norm_toEuclideanCLM_inverse_le

#print axioms PLaplaceGenus.Wolff.norm_inverseLinearMap_le_of_jacobian
