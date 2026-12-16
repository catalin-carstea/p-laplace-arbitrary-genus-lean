import MorseLocalCriticalWinding

noncomputable section

open Set TauCeti unitInterval
open scoped ContDiff Gradient

namespace PLaplaceGenus

private theorem windingJacobian_det (D : ℂ →L[ℝ] ℂ) :
    (complexRealJacobian D).det = D.toLinearMap.det := by
  have hm : complexRealJacobian D = LinearMap.toMatrix Complex.basisOneI Complex.basisOneI D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [complexRealJacobian, LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  rw [hm, LinearMap.det_toMatrix]

/-- Reading a Morse gradient in a varying orientation-preserving
linear frame does not change its local winding. -/
theorem exists_metricGradient_circleWinding_eq_morseSign
    {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hcrit : IsNondegenerateCriticalPoint f 0)
    (A : ℂ → ℂ →L[ℝ] ℂ) (hA : ContDiff ℝ 1 A) (hApos : 0 < (A 0).toLinearMap.det) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
      ∃ F : C(I, ℂ), (∀ t, F t = A (r • (circleTurn 1 t : ℂ)) (∇ f (r • (circleTurn 1 t : ℂ)))) ∧
        ∃ (hF : F 0 = F 1) (hn : ∀ t, F t ≠ 0),
          circleWinding (normalizedComplexLoop F hF hn) = (-1 : ℤ) ^ morseIndex f 0 := by
  let U (z : ℂ) := A z (∇ f z)
  let H := hessianOperator f (0 : ℂ)
  let D := (A 0).comp H
  have hH : HasFDerivAt (∇ f) H 0 := hf.contDiffAt.hasFDerivAt_gradient
  have hA' := (hA.differentiable (by simp) 0).hasFDerivAt
  have hU : HasFDerivAt U D 0 := by
    have h := hA'.clm_apply hH
    simpa only [U,D,hcrit.gradient_eq_zero,map_zero,add_zero] using h
  have hGrad : Continuous (∇ f) := continuous_iff_continuousAt.mpr fun z =>
    (hf.contDiffAt.hasFDerivAt_gradient (x := z)).continuousAt
  have hcont : Continuous U := hA.continuous.clm_apply hGrad
  obtain ⟨e,he⟩ := hcrit.isInvertible_hessianOperator
  have hHdet : H.toLinearMap.det ≠ 0 := by
    have he' : e.toContinuousLinearMap = H := he
    rw [← he']
    exact e.toLinearEquiv.isUnit_det'.ne_zero
  have hdet : (complexRealJacobian D).det = (A 0).toLinearMap.det * H.toLinearMap.det := by
    rw [windingJacobian_det]
    exact LinearMap.det_comp ..
  have hdet₀ : (complexRealJacobian D).det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero hApos.ne' hHdet
  have hsign : (if 0 < (complexRealJacobian D).det then (1 : ℤ) else -1) =
      (-1 : ℤ) ^ morseIndex f 0 := by
    simp only [hdet, mul_pos_iff_of_pos_left hApos]
    have hh : H.toLinearMap.det = (-1 : ℝ)^morseIndex f 0 * |H.toLinearMap.det| :=
      hessianOperator_det_eq_morseIndex_sign_mul_abs hf.contDiffAt
    rcases Nat.even_or_odd (morseIndex f 0) with h | h
    · have hp : 0 < H.toLinearMap.det := by
        rw [hh,h.neg_one_pow,one_mul]
        exact abs_pos.mpr hHdet
      simp [hp,h.neg_one_pow]
    · have hp : ¬ 0 < H.toLinearMap.det := by
        rw [hh,h.neg_one_pow,neg_one_mul]
        exact not_lt_of_ge (neg_nonpos.mpr (abs_nonneg _))
      simp [hp,h.neg_one_pow]
  have hU₀ : U 0 = 0 := by simp [U,hcrit.gradient_eq_zero]
  obtain ⟨R,hR,hW⟩ := exists_linearizedCritical_winding hcont hU₀ hU hdet₀
  refine ⟨R,hR,fun r hr hrR => ?_⟩
  obtain ⟨hF,hn,hw⟩ := hW r hr hrR
  exact ⟨_,fun _ => rfl,hF,hn,hw.trans hsign⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_metricGradient_circleWinding_eq_morseSign
