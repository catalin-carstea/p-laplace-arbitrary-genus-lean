import Proof.WolffAdaptedPrincipalDifference

noncomputable section

open Matrix
open scoped Matrix

namespace PLaplaceGenus.Wolff

/-- Replacing the developing functions by \(x+h b_0,y+h\theta_0\)
before the basic adapted coordinate change yields the product Jacobian
in the manuscript. -/
theorem hasFDerivAt_modulatedAdaptedCoordinates {p h : ℝ} (hp : 1 < p) (hh : h ≠ 0)
    (m : Covector → Covector) (z : Covector) (D : Mat₂)
    (hm : HasFDerivAt m D.mulVecLin.toContinuousLinearMap z) :
    let F (x : Covector) := x + h • m x
    let P₀ := adaptedLeadingJacobian p (phase hp (F z 1 / h))
    let P := P₀ * (1 + h • D)
    HasFDerivAt (adaptedCoordinates hp h ∘ F) P.mulVecLin.toContinuousLinearMap z ∧
      P - P₀ = h • (P₀ * D) := by
  intro F P₀ P
  have h₁ := (hasFDerivAt_id (𝕜 := ℝ) z).add (hm.const_smul h)
  have hM :
      (ContinuousLinearMap.id ℝ Covector + h • D.mulVecLin.toContinuousLinearMap) =
        (1 + h • D : Mat₂).mulVecLin.toContinuousLinearMap := by
    ext w i
    change w i + h * (D *ᵥ w) i = ((1 + h • D : Mat₂) *ᵥ w) i
    rw [add_mulVec, one_mulVec, smul_mulVec]
    rfl
  have hF : HasFDerivAt F (1 + h • D : Mat₂).mulVecLin.toContinuousLinearMap z := hM ▸ h₁
  have hDerivative := hasFDerivAt_adaptedCoordinates_comp hp hh hF
  have hP :
      P₀.mulVecLin.toContinuousLinearMap.comp (1 + h • D : Mat₂).mulVecLin.toContinuousLinearMap =
        P.mulVecLin.toContinuousLinearMap := by
    ext w i
    change (P₀ *ᵥ ((1 + h • D : Mat₂) *ᵥ w)) i = (P *ᵥ w) i
    rw [mulVec_mulVec]
  refine ⟨hP ▸ hDerivative,?_⟩
  change P₀ * (1 + h • D) - P₀ = _
  rw [mul_add, mul_one, Matrix.mul_smul, add_sub_cancel_left]

/-- On a fixed set of bounded slow first derivatives, the Jacobian of
the preliminary modulation is uniformly positive at small wavelength. -/
theorem det_slowModulation_ge_half (D : Mat₂) {h M : ℝ} (hh : 0 ≤ h) (h₁ : h ≤ 1)
    (htrace : |D 0 0 + D 1 1| ≤ M) (hdet : |D.det| ≤ M)
    (hsmall : 2 * h * M ≤ 1/2) :
    1/2 ≤ (1 + h • D : Mat₂).det := by
  have hd : (1 + h • D : Mat₂).det = 1 + h * (D 0 0 + D 1 1) + h^2 * D.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      ite_true, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ite_false, zero_add]
    ring
  have hm : 0 ≤ M := (abs_nonneg _).trans hdet
  have htr := mul_le_mul_of_nonneg_left ((abs_le.mp htrace).1) hh
  have hde := mul_le_mul_of_nonneg_left ((abs_le.mp hdet).1) (sq_nonneg h)
  have hM : h^2*M ≤ h*M := mul_le_mul_of_nonneg_right
    (by simpa [pow_two] using mul_le_mul_of_nonneg_right h₁ hh) hm
  rw [hd]
  linarith only [hsmall,htr,hde,hM]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.hasFDerivAt_modulatedAdaptedCoordinates
#print axioms PLaplaceGenus.Wolff.det_slowModulation_ge_half
