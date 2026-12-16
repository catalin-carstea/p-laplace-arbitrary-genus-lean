import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Frobenius

namespace PLaplaceGenus
private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℝ

theorem norm_sq_frobenius_fin_two (A : Mat₂) :
    ‖A‖ ^ 2 = A 0 0 ^ 2 + A 0 1 ^ 2 + (A 1 0 ^ 2 + A 1 1 ^ 2) := by
  rw [Matrix.frobenius_norm_def]
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j))]
  simp only [Fin.sum_univ_two]

/-- The optimal scalar normalization used in the two-dimensional
Cordes estimate, with the Frobenius norm on matrices. -/
def planarCordesScale (A : Mat₂) : ℝ := A.trace / ‖A‖ ^ 2

/-- The squared deviation of the normalized operator from the Laplacian.
In dimension two a strictly positive determinant gives a strict gain. -/
theorem planarCordes_defect_sq (A : Mat₂)
    (hSym : A 1 0 = A 0 1) (hA : A ≠ 0) :
    ‖(1 : Mat₂) - planarCordesScale A • A‖ ^ 2 =
      1 - (2 * A.det) / ‖A‖ ^ 2 := by
  have hden : 0 < ‖A‖ ^ 2 := pow_pos (norm_pos_iff.mpr hA) _
  rw [norm_sq_frobenius_fin_two]
  have hD := norm_sq_frobenius_fin_two A
  simp only [hSym] at hD
  simp only [planarCordesScale, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, ite_true, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide, ite_false, Matrix.trace_fin_two,
    Matrix.det_fin_two, hSym]
  rw [hD] at hden ⊢
  field_simp [hden.ne']
  ring

/-- Uniform lower determinant and upper Frobenius bounds give a single
strict Cordes contraction constant throughout a planar coefficient
family. -/
theorem exists_uniform_planarCordes_contraction
    {X : Type*} (A : X → Mat₂) {m K : ℝ} (hm : 0 < m) (hK : 2*m ≤ K)
    (hSym : ∀ x, A x 1 0 = A x 0 1)
    (hdet : ∀ x, m ≤ (A x).det) (hB : ∀ x, ‖A x‖ ^ 2 ≤ K) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x, ‖(1 : Mat₂) - planarCordesScale (A x) • A x‖ ≤ q := by
  have hK' : 0 < K := (by positivity : 0 < 2*m).trans_le hK
  have hratio : 0 ≤ 1 - 2*m/K :=
    sub_nonneg.mpr ((div_le_iff₀ hK').mpr (by simpa only [one_mul] using hK))
  let q := Real.sqrt (1 - 2*m/K)
  refine ⟨q,Real.sqrt_nonneg _,?_,?_⟩
  · have hpos : 0 < 2*m/K := by positivity
    have hsq : q^2 = 1 - 2*m/K := Real.sq_sqrt hratio
    nlinarith only [hsq,hpos,Real.sqrt_nonneg (1 - 2*m/K)]
  · intro x
    have hne : A x ≠ 0 := by
      intro he
      have hd := hdet x
      rw [he, Matrix.det_zero] at hd
      exact hm.not_ge hd
    have hnorm : 0 < ‖A x‖^2 := pow_pos (norm_pos_iff.mpr hne) _
    have hr : 2*m/K ≤ 2*(A x).det / ‖A x‖^2 := by
      calc
        _ ≤ 2*m / ‖A x‖^2 := div_le_div_of_nonneg_left (by positivity) hnorm (hB x)
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hdet x) (by norm_num)) hnorm.le
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [planarCordes_defect_sq _ (hSym x) hne, Real.sq_sqrt hratio]
    linarith only [hr]


/-- The pointwise Cordes error is bounded by the Frobenius norm of the
matrix error times the full Hessian norm. -/
theorem abs_planar_hessian_pairing_le (A H : Mat₂) :
    |∑ i, ∑ j, A i j * H i j| ≤ ‖A‖ * ‖H‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [sq_abs, mul_pow, norm_sq_frobenius_fin_two, norm_sq_frobenius_fin_two]
  have h :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2 × Fin 2))
      (fun z => A z.1 z.2) (fun z => H z.1 z.2)
  rw [← Finset.univ_product_univ] at h
  simpa only [Finset.sum_product, Fin.sum_univ_two] using h

end PLaplaceGenus

#print axioms PLaplaceGenus.planarCordes_defect_sq
#print axioms PLaplaceGenus.exists_uniform_planarCordes_contraction

#print axioms PLaplaceGenus.abs_planar_hessian_pairing_le
