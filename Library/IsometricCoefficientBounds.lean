import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Operator.NormedSpace
import WkpTwoIsometryTransfer

open ContinuousLinearMap
open scoped ContDiff

noncomputable section

namespace PLaplaceGenus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private def conjugateCoefficientL (i : E ≃ₗᵢ[ℝ] F) : (E →L[ℝ] E) →L[ℝ] (F →L[ℝ] F) :=
  ((ContinuousLinearMap.compL ℝ F E F) i.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ F E E).flip i.symm.toContinuousLinearMap)

private theorem norm_conjugateCoefficientL (i : E ≃ₗᵢ[ℝ] F) (C : E →L[ℝ] E) :
    ‖conjugateCoefficientL i C‖ = ‖C‖ :=
  (opNorm_linearIsometryEquiv_comp i _).trans (opNorm_comp_linearIsometryEquiv C i.symm)

set_option maxHeartbeats 950000 in
/-- Orthogonal conjugation preserves the smoothness, coercivity and
first-derivative bound of the factor used for the weighted p-current. -/
theorem isometric_coefficient_bounds
    (i : E ≃ₗᵢ[ℝ] F) {A : E → E →L[ℝ] E} (hA : ContDiff ℝ ∞ A)
    {m M L : ℝ} (hL : 0 ≤ L)
    (hUpper : ∀ x, ‖A x‖ ≤ M) (hLower : ∀ x v, m * ‖v‖ ≤ ‖A x v‖)
    (hDer : ∀ x, ‖fderiv ℝ A x‖ ≤ L) :
    let B := fun x : F => i.toContinuousLinearMap ∘L A (i.symm x) ∘L i.symm.toContinuousLinearMap
    ContDiff ℝ ∞ B ∧ (∀ x, ‖B x‖ ≤ M) ∧
      (∀ x v, m * ‖v‖ ≤ ‖B x v‖) ∧ (∀ x, ‖fderiv ℝ B x‖ ≤ L) := by
  intro B
  let K := conjugateCoefficientL i
  have hEq : B = K ∘ A ∘ i.symm.toContinuousLinearMap := rfl
  rw [hEq]
  refine ⟨K.contDiff.comp (hA.comp i.symm.toContinuousLinearMap.contDiff),
    fun x => (norm_conjugateCoefficientL i (A (i.symm x))).le.trans (hUpper (i.symm x)), ?_, ?_⟩
  · intro x v
    change m * ‖v‖ ≤ ‖i (A (i.symm x) (i.symm v))‖
    simpa only [LinearIsometryEquiv.norm_map] using hLower (i.symm x) (i.symm v)
  · intro x
    have hA' : HasFDerivAt A (fderiv ℝ A (i.symm x)) (i.symm x) :=
      ((hA.differentiable (by simp)) (i.symm x)).hasFDerivAt
    have hAux : HasFDerivAt (A ∘ i.symm.toContinuousLinearMap)
        ((fderiv ℝ A (i.symm x)) ∘L i.symm.toContinuousLinearMap) x :=
      hA'.comp x i.symm.toContinuousLinearMap.hasFDerivAt
    have h := K.hasFDerivAt.comp x hAux
    rw [h.fderiv]
    apply opNorm_le_bound _ hL
    intro v
    change ‖K (fderiv ℝ A (i.symm x) (i.symm v))‖ ≤ L * ‖v‖
    rw [show ‖K (fderiv ℝ A (i.symm x) (i.symm v))‖ = ‖fderiv ℝ A (i.symm x) (i.symm v)‖
      from norm_conjugateCoefficientL i _]
    exact ((fderiv ℝ A (i.symm x)).le_opNorm (i.symm v)).trans
      (by rw [i.symm.norm_map]; exact mul_le_mul_of_nonneg_right (hDer _) (norm_nonneg _))

end PLaplaceGenus

#print axioms PLaplaceGenus.isometric_coefficient_bounds
