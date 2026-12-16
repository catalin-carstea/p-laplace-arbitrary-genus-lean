import DensityConformal
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.LinearCombination

namespace PLaplaceGenus

open Matrix

/-- The complex dilation associated with a symmetric determinant-one density,
in positively oriented Cartesian coordinates. -/
noncomputable def beltramiCoefficient (A : Mat₂) : ℂ :=
  Complex.mk (A 1 1 - A 0 0) (-2 * A 0 1) / ((A 0 0 + A 1 1 + 2 : ℝ) : ℂ)

/-- A stream function has covector obtained by rotating the density flux by
a positive right angle. -/
def streamCovector (A : Mat₂) (du : Covector) : Covector := ![-(A *ᵥ du) 1, (A *ᵥ du) 0]

private theorem streamCovector_zero (A : Mat₂) (du : Covector) :
    streamCovector A du 0 = -(A *ᵥ du) 1 := rfl

private theorem streamCovector_one (A : Mat₂) (du : Covector) :
    streamCovector A du 1 = (A *ᵥ du) 0 := rfl

/-- Twice the complex derivative of a pair of real differentials. -/
def doubledWirtinger (du dv : Covector) : ℂ :=
  Complex.mk (du 0 + dv 1) (dv 0 - du 1)

/-- Twice the conjugate complex derivative of a pair of real differentials. -/
def doubledWirtingerBar (du dv : Covector) : ℂ :=
  Complex.mk (du 0 - dv 1) (dv 0 + du 1)

private theorem normalizedDensity_denominator_pos {A : Mat₂} (hA : A.PosDef) :
    0 < A 0 0 + A 1 1 + 2 := by
  have h₀ : 0 < A 0 0 := hA.diag_pos
  have h₁ : 0 < A 1 1 := hA.diag_pos
  linarith

private theorem normalizedDensity_det_entry {A : Mat₂} (hA : A.PosDef) (hdet : A.det = 1) :
    A 0 0 * A 1 1 - A 0 1 ^ 2 = 1 := by
  have hsym : A 1 0 = A 0 1 := by
    simpa using congrArg (fun B : Mat₂ => B 0 1) hA.isHermitian.eq
  rwa [det_fin_two, hsym, ← pow_two] at hdet

/-- The stream-function differential of a determinant-one conductivity gives
the Beltrami equation with the calculated complex dilation. -/
theorem streamCovector_wirtinger_eq {A : Mat₂} (hA : A.PosDef) (hdet : A.det = 1)
    (du : Covector) :
    doubledWirtingerBar du (streamCovector A du) =
      beltramiCoefficient A * doubledWirtinger du (streamCovector A du) := by
  have hd := normalizedDensity_det_entry hA hdet
  have hden := (normalizedDensity_denominator_pos hA).ne'
  have hsym : A 1 0 = A 0 1 := by
    simpa using congrArg (fun B : Mat₂ => B 0 1) hA.isHermitian.eq
  apply Complex.ext
  · simp only [doubledWirtingerBar, doubledWirtinger, beltramiCoefficient, Complex.mul_re,
      Complex.div_ofReal_re, Complex.div_ofReal_im, streamCovector_zero, streamCovector_one,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsym]
    field_simp [hden]
    linear_combination -2 * du 0 * hd
  · simp only [doubledWirtingerBar, doubledWirtinger, beltramiCoefficient, Complex.mul_im,
      Complex.div_ofReal_re, Complex.div_ofReal_im, streamCovector_zero, streamCovector_one,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsym]
    field_simp [hden]
    linear_combination -2 * du 1 * hd

theorem norm_sq_beltramiCoefficient {A : Mat₂} (hA : A.PosDef) (hdet : A.det = 1) :
    ‖beltramiCoefficient A‖ ^ (2 : ℕ) = (A 0 0 + A 1 1 - 2) / (A 0 0 + A 1 1 + 2) := by
  have hd := normalizedDensity_det_entry hA hdet
  have hden := (normalizedDensity_denominator_pos hA).ne'
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, beltramiCoefficient, Complex.div_ofReal_re, Complex.div_ofReal_im]
  field_simp [hden]
  linear_combination -4 * hd

/-- Every positive determinant-one density gives a strict complex dilation. -/
theorem norm_beltramiCoefficient_lt_one {A : Mat₂} (hA : A.PosDef) (hdet : A.det = 1) :
    ‖beltramiCoefficient A‖ < 1 := by
  have h : ‖beltramiCoefficient A‖ ^ (2 : ℕ) < 1 := by
    rw [norm_sq_beltramiCoefficient hA hdet, div_lt_one (normalizedDensity_denominator_pos hA)]
    linarith
  nlinarith only [h, norm_nonneg (beltramiCoefficient A)]

theorem norm_beltramiCoefficient_normalized_lt_one {C : Mat₂} (hC : C.PosDef) :
    ‖beltramiCoefficient (normalizedDensity C)‖ < 1 :=
  norm_beltramiCoefficient_lt_one (hC.smul (inv_pos.mpr (Real.sqrt_pos.mpr hC.det_pos)))
    (normalizedDensity_det hC)

/-- The Beltrami equation determines the imaginary differential uniquely
from the real differential. -/
theorem streamCovector_eq_of_wirtinger_eq {A : Mat₂} (hA : A.PosDef) (hdet : A.det = 1)
    {du dv : Covector} (h : doubledWirtingerBar du dv =
      beltramiCoefficient A * doubledWirtinger du dv) :
    dv = streamCovector A du := by
  let b := dv - streamCovector A du
  let w := doubledWirtinger 0 b
  have hbase := streamCovector_wirtinger_eq hA hdet du
  have hz : doubledWirtingerBar 0 b = beltramiCoefficient A * w := by
    have hBar : doubledWirtingerBar 0 b =
        doubledWirtingerBar du dv - doubledWirtingerBar du (streamCovector A du) := by
      apply Complex.ext <;> simp [b, doubledWirtingerBar]
    have hHol : w =
        doubledWirtinger du dv - doubledWirtinger du (streamCovector A du) := by
      apply Complex.ext <;> simp [w, b, doubledWirtinger]
    rw [hBar, h, hbase, hHol, mul_sub]
  have hConj : doubledWirtingerBar 0 b = -star w := by
    apply Complex.ext <;> simp [w, doubledWirtingerBar, doubledWirtinger]
  have hn : ‖w‖ = ‖beltramiCoefficient A‖ * ‖w‖ := by
    rw [hConj] at hz
    simpa only [norm_neg, norm_star, norm_mul] using congrArg norm hz
  have hzero : w = 0 := by
    by_contra hw
    have hl := mul_lt_mul_of_pos_right (norm_beltramiCoefficient_lt_one hA hdet) (norm_pos_iff.mpr hw)
    rw [one_mul, ← hn] at hl
    exact (lt_irrefl _) hl
  have hb : b = 0 := by
    have h0 := congrArg Complex.im hzero
    have h1 := congrArg Complex.re hzero
    ext j
    fin_cases j
    · simpa [w, doubledWirtinger] using h0
    · simpa [w, doubledWirtinger] using h1
  exact sub_eq_zero.mp hb

/-- The rows of the Jacobian of a potential and its conductivity stream. -/
def streamJacobian (A : Mat₂) (du : Covector) : Mat₂ :=
  ![du, streamCovector A du]

theorem det_streamJacobian (A : Mat₂) (du : Covector) :
    (streamJacobian A du).det = du ⬝ᵥ A *ᵥ du := by
  rw [det_fin_two]
  simp [streamJacobian, streamCovector, dotProduct, Fin.sum_univ_two]

/-- A noncritical real potential and its stream preserve orientation for a
positive conductivity. -/
theorem det_streamJacobian_pos {A : Mat₂} (hA : A.PosDef) {du : Covector} (hdu : du ≠ 0) :
    0 < (streamJacobian A du).det := by
  rw [det_streamJacobian]
  simpa using hA.dotProduct_mulVec_pos hdu

/-- The Jacobian of a potential and its stream sends the determinant-one
density to the identity density at every noncritical point. -/
theorem streamJacobian_push_normalizedDensity {A : Mat₂} (hA : A.PosDef) (hdet : A.det = 1)
    (du : Covector) :
    let P := streamJacobian A du
    P * A * Pᵀ = P.det • (1 : Mat₂) := by
  dsimp only
  rw [det_streamJacobian]
  have hsym : A 1 0 = A 0 1 := by
    simpa using congrArg (fun B : Mat₂ => B 0 1) hA.isHermitian.eq
  have hd := normalizedDensity_det_entry hA hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two] <;>
    simp [streamJacobian, streamCovector, dotProduct, mulVec, Fin.sum_univ_two, hsym]
  · ring
  · ring
  · ring
  · linear_combination (du 0 * (A 0 0 * du 0 + A 0 1 * du 1) +
        du 1 * (A 0 1 * du 0 + A 1 1 * du 1)) * hd

theorem streamJacobian_push_density {A : Mat₂} (hA : A.PosDef) (hdet : A.det = 1)
    {du : Covector} (hdu : du ≠ 0) :
    let P := streamJacobian A du
    P.det⁻¹ • (P * A * Pᵀ) = 1 := by
  dsimp only
  rw [streamJacobian_push_normalizedDensity hA hdet, smul_smul,
    inv_mul_cancel₀ (det_streamJacobian_pos hA hdu).ne', one_smul]

/-- An invertible derivative solving the density Beltrami equation
preserves orientation and sends the normalized density to the identity. -/
theorem beltramiDerivative_push_density {A P : Mat₂} (hA : A.PosDef) (hdet : A.det = 1)
    (hP : P.det ≠ 0) (h : doubledWirtingerBar (P 0) (P 1) =
      beltramiCoefficient A * doubledWirtinger (P 0) (P 1)) :
    0 < P.det ∧ P.det⁻¹ • (P * A * Pᵀ) = 1 := by
  have hs := streamCovector_eq_of_wirtinger_eq hA hdet h
  have hEq : P = streamJacobian A (P 0) := by
    ext i j
    fin_cases i
    · rfl
    · exact congrFun hs j
  have hn : P 0 ≠ 0 := by
    intro hz
    apply hP
    rw [hEq, det_streamJacobian, hz, zero_dotProduct]
  exact ⟨hEq ▸ det_streamJacobian_pos hA hn, hEq ▸ streamJacobian_push_density hA hdet hn⟩

/-- The determinant-one conductivity density of a metric is its inverse
multiplied by the metric volume factor. -/
theorem normalizedDensity_inv_eq_metricDensity (G : Mat₂) :
    normalizedDensity G⁻¹ = Real.sqrt G.det • G⁻¹ := by
  simp [normalizedDensity, det_nonsing_inv, Ring.inverse_eq_inv, Real.sqrt_inv]

/-- An orientation-preserving chart with identity metric density has metric
equal to the Euclidean metric times the transformed volume density. -/
theorem transformedMetric_eq_smul_one_of_normalizedDensity {P G : Mat₂}
    (hP : 0 < P.det) (hG : G.PosDef)
    (h : P.det⁻¹ • (P * normalizedDensity G⁻¹ * Pᵀ) = 1) :
    P⁻¹ᵀ * G * P⁻¹ = (Real.sqrt G.det / P.det) • (1 : Mat₂) := by
  have hscale : (Real.sqrt G.det / P.det) • (P * G⁻¹ * Pᵀ) = 1 := by
    simpa only [normalizedDensity_inv_eq_metricDensity, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, div_eq_mul_inv, mul_comm] using h
  have hPu := isUnit_iff_ne_zero.mpr hP.ne'
  have hGu := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  have hPt : Pᵀ * P⁻¹ᵀ = 1 := by
    rw [← transpose_mul, P.nonsing_inv_mul hPu, transpose_one]
  have hprod : (P * G⁻¹ * Pᵀ) * (P⁻¹ᵀ * G * P⁻¹) = 1 := by
    simp only [mul_assoc]
    rw [← mul_assoc Pᵀ P⁻¹ᵀ, hPt, one_mul, ← mul_assoc G⁻¹ G,
      G.nonsing_inv_mul hGu, one_mul, P.mul_nonsing_inv hPu]
  calc
    P⁻¹ᵀ * G * P⁻¹ = (1 : Mat₂) * (P⁻¹ᵀ * G * P⁻¹) := by rw [one_mul]
    _ = ((Real.sqrt G.det / P.det) • (P * G⁻¹ * Pᵀ)) * (P⁻¹ᵀ * G * P⁻¹) := by rw [hscale]
    _ = (Real.sqrt G.det / P.det) • (1 : Mat₂) := by rw [smul_mul, hprod]

end PLaplaceGenus

#print axioms PLaplaceGenus.streamCovector_wirtinger_eq
#print axioms PLaplaceGenus.norm_sq_beltramiCoefficient
#print axioms PLaplaceGenus.norm_beltramiCoefficient_normalized_lt_one
#print axioms PLaplaceGenus.beltramiDerivative_push_density
#print axioms PLaplaceGenus.streamJacobian_push_density
#print axioms PLaplaceGenus.transformedMetric_eq_smul_one_of_normalizedDensity
