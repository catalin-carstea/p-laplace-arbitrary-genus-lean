import MorseHessianDeterminant
import Proof.LinearizedCriticalWinding
import Mathlib.LinearAlgebra.Complex.Module

noncomputable section

open Set TauCeti unitInterval
open scoped ContDiff Gradient

namespace PLaplaceGenus

theorem complexRealJacobian_det_eq_linearMap (D : ℂ →L[ℝ] ℂ) :
    (complexRealJacobian D).det = D.toLinearMap.det := by
  have hm : complexRealJacobian D = LinearMap.toMatrix Complex.basisOneI Complex.basisOneI D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [complexRealJacobian, LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  rw [hm, LinearMap.det_toMatrix]

/-- The local winding of the ordinary gradient at a nondegenerate
critical point is the sign of its Morse index parity. -/
theorem exists_gradient_circleWinding_eq_morseSign {f : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hcrit : IsNondegenerateCriticalPoint f 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
      let F : C(I, ℂ) := ⟨fun t => ∇ f (r • (circleTurn 1 t : ℂ)),
        (continuous_iff_continuousAt.mpr fun z =>
          (hf.contDiffAt.hasFDerivAt_gradient (x := z)).continuousAt).comp
            ((continuous_subtype_val.comp (circleTurn 1).continuous).const_smul r)⟩
      ∃ (hF : F 0 = F 1) (hn : ∀ t, F t ≠ 0),
        circleWinding (normalizedComplexLoop F hF hn) =
          (-1 : ℤ) ^ morseIndex f 0 := by
  let D := hessianOperator f (0 : ℂ)
  have hD : HasFDerivAt (∇ f) D 0 := hf.contDiffAt.hasFDerivAt_gradient
  have hcont : Continuous (∇ f) := continuous_iff_continuousAt.mpr fun z =>
    (hf.contDiffAt.hasFDerivAt_gradient (x := z)).continuousAt
  obtain ⟨e, he⟩ := hcrit.isInvertible_hessianOperator
  have hd₀ : D.toLinearMap.det ≠ 0 := by
    have he' : e.toContinuousLinearMap = D := he
    rw [← he']
    exact e.toLinearEquiv.isUnit_det'.ne_zero
  have hdet : (complexRealJacobian D).det ≠ 0 := by rwa [complexRealJacobian_det_eq_linearMap]
  have hsign : (if 0 < (complexRealJacobian D).det then (1 : ℤ) else -1) =
      (-1 : ℤ)^morseIndex f 0 := by
    rw [complexRealJacobian_det_eq_linearMap]
    have hm : D.toLinearMap.det = (-1 : ℝ)^morseIndex f 0 * |D.toLinearMap.det| :=
      hessianOperator_det_eq_morseIndex_sign_mul_abs hf.contDiffAt
    have ha := abs_pos.mpr hd₀
    rcases Nat.even_or_odd (morseIndex f 0) with h | h
    · rw [h.neg_one_pow, one_mul] at hm
      have hn : 0 < D.toLinearMap.det := hm.symm ▸ ha
      simp [hn,h.neg_one_pow]
    · rw [h.neg_one_pow, neg_one_mul] at hm
      have hn : ¬ 0 < D.toLinearMap.det := by rw [hm]; linarith
      simp [hn,h.neg_one_pow]
  obtain ⟨R,hR,hW⟩ := exists_linearizedCritical_winding hcont hcrit.gradient_eq_zero hD hdet
  refine ⟨R,hR,fun r hr hrR => ?_⟩
  obtain ⟨hF,hn,hw⟩ := hW r hr hrR
  exact ⟨hF,hn,hw.trans hsign⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_gradient_circleWinding_eq_morseSign
