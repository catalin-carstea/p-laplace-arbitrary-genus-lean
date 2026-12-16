import RegularizedRadialDerivativeWeight
import RegularizedFactoredFluxBounds

open Filter Function InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The derivative with respect to one spatial coordinate, keeping the
gradient argument fixed. The viscosity term is constant in this derivative. -/
theorem hasDerivAt_regularizedFactoredFlux_position
    {s ε δ t : ℝ} (hε : 0 < ε) {A : ℝ → E →L[ℝ] E} {B : E →L[ℝ] E}
    (hA : HasDerivAt A B t) (a : E) :
    let R := regularizedRadialFlux (E := E) s ε
    HasDerivAt (fun x => regularizedFactoredFlux s ε δ (A x) a)
      (B.adjoint (R (A t a)) + (A t).adjoint (fderiv ℝ R (A t a) (B a))) t := by
  intro R
  let J : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (adjoint (𝕜 := ℝ) (E := E) (F := E)).toContinuousLinearEquiv.toContinuousLinearMap
  have hAdj : HasDerivAt (fun x => (A x).adjoint) B.adjoint t :=
    J.hasFDerivAt.comp_hasDerivAt t hA
  have hEval : HasDerivAt (fun x => A x a) (B a) t :=
    (ContinuousLinearMap.apply ℝ E a).hasFDerivAt.comp_hasDerivAt t hA
  have hDR : HasFDerivAt R (fderiv ℝ R (A t a)) (A t a) :=
    (hasFDerivAt_regularizedRadialFlux hε (A t a) (s := s)).differentiableAt.hasFDerivAt
  have hRad : HasDerivAt (fun x => R (A x a)) (fderiv ℝ R (A t a) (B a)) t :=
    hDR.comp_hasDerivAt_of_eq t hEval rfl
  simpa only [regularizedFactoredFlux, add_comm] using (hAdj.clm_apply hRad).add_const (δ • a)

/-- After division by the radial weight, the spatial term in the
nondivergence equation is controlled linearly by the ordinary gradient. -/
theorem norm_regularizedFactoredFlux_positionDeriv_le
    {s ε δ t : ℝ} (hε : 0 < ε) {A : ℝ → E →L[ℝ] E} {B : E →L[ℝ] E}
    (hA : HasDerivAt A B t) (a : E) :
    ‖deriv (fun x => regularizedFactoredFlux s ε δ (A x) a) t‖ ≤
      ((ε + ‖A t a‖ ^ 2) ^ s) * ((2 + 2 * |s|) * ‖A t‖ * ‖B‖ * ‖a‖) := by
  let R := regularizedRadialFlux (E := E) s ε
  let w := (ε + ‖A t a‖ ^ 2) ^ s
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hR : ‖R (A t a)‖ ≤ w * (‖A t‖ * ‖a‖) := by
    change ‖w • A t a‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left ((A t).le_opNorm a) hw
  have hDR : ‖fderiv ℝ R (A t a) (B a)‖ ≤ (1 + 2 * |s|) * w * (‖B‖ * ‖a‖) :=
    ((fderiv ℝ R (A t a)).le_opNorm (B a)).trans
      (mul_le_mul (regularizedRadialFlux_fderiv_norm_le_weight hε (A t a))
        (B.le_opNorm a) (norm_nonneg _) (by positivity))
  rw [(hasDerivAt_regularizedFactoredFlux_position hε hA a).deriv]
  change ‖B.adjoint (R (A t a)) + (A t).adjoint (fderiv ℝ R (A t a) (B a))‖ ≤ _
  have h₁ := B.adjoint.le_opNorm (R (A t a))
  have h₂ := (A t).adjoint.le_opNorm (fderiv ℝ R (A t a) (B a))
  rw [LinearIsometryEquiv.norm_map] at h₁ h₂
  calc
    _ ≤ ‖B.adjoint (R (A t a))‖ + ‖(A t).adjoint (fderiv ℝ R (A t a) (B a))‖ := norm_add_le _ _
    _ ≤ ‖B‖ * (w * (‖A t‖ * ‖a‖)) + ‖A t‖ * ((1 + 2 * |s|) * w * (‖B‖ * ‖a‖)) :=
      add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hR (norm_nonneg _)))
        (h₂.trans (mul_le_mul_of_nonneg_left hDR (norm_nonneg _)))
    _ = _ := by dsimp only [w]; ring

end PLaplaceGenus

#print axioms PLaplaceGenus.norm_regularizedFactoredFlux_positionDeriv_le
