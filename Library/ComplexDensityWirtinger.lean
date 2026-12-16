import BeltramiDensity
import ComplexRealJacobian
import TauCeti.Analysis.Complex.Wirtinger.Basic

noncomputable section

set_option maxHeartbeats 2400000

open Complex Filter Function Matrix Metric Set TauCeti
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

theorem complexRealJacobian_eq_toMatrix (D : ℂ →L[ℝ] ℂ) :
    complexRealJacobian D = LinearMap.toMatrix Complex.basisOneI Complex.basisOneI D.toLinearMap := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexRealJacobian, LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]

theorem doubledWirtinger_complexRealJacobian (f : ℂ → ℂ) (z : ℂ) :
    let P := complexRealJacobian (fderiv ℝ f z)
    doubledWirtinger (P 0) (P 1) = 2 * wirtingerDeriv f z 1 := by
  intro P
  rw [wirtingerDeriv_apply]
  simp only [smul_eq_mul, mul_one, ← mul_assoc]
  rw [mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
  apply Complex.ext <;> simp [P, complexRealJacobian, doubledWirtinger, mul_re, mul_im]

theorem doubledWirtingerBar_complexRealJacobian (f : ℂ → ℂ) (z : ℂ) :
    let P := complexRealJacobian (fderiv ℝ f z)
    doubledWirtingerBar (P 0) (P 1) = 2 * conjWirtingerDeriv f z 1 := by
  intro P
  rw [conjWirtingerDeriv_apply]
  simp only [smul_eq_mul, mul_one, ← mul_assoc]
  rw [mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
  apply Complex.ext <;> simp [P, complexRealJacobian, doubledWirtingerBar, mul_re, mul_im, sub_eq_add_neg]

end PLaplaceGenus
