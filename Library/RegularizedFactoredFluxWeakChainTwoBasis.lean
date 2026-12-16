import WeakSmoothCoefficientTwoBasis
import RegularizedFactoredFluxBounds
import WeakDerivativeBoundedChain

open Filter Function MeasureTheory TopologicalSpace TauCeti InnerProductSpace ContinuousLinearMap
open scoped NNReal ContDiff InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contDiff_regularizedRadialFlux_twoBasis {s ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (regularizedRadialFlux (E := E) s ε) := by
  have hSq : ContDiff ℝ ∞ (fun x : E => ε + ‖x‖ ^ 2) := contDiff_const.add (contDiff_norm_sq ℝ)
  have hP : ContDiff ℝ ∞ (fun x : E => (ε + ‖x‖ ^ 2) ^ s) :=
    hSq.rpow_const_of_ne (fun x => ne_of_gt (by positivity))
  exact hP.smul contDiff_id

set_option maxHeartbeats 2650000 in
/-- Chain rule for the actual factored, positively regularized current of
a weakly differentiable gradient, with the geometric and Hessian terms explicit. -/
theorem twoBasis_hasWeakFDerivOn_regularizedFactoredFlux
    (e : OrthonormalBasis (Fin 2) ℝ E)
    {U : Opens E} {u : E → E} {H : E → E →L[ℝ] E}
    (hu : HasWeakFDerivOn volume U u H)
    {A : E → E →L[ℝ] E} (hA : ContDiff ℝ ∞ A)
    {s ε δ : ℝ} (hε : 0 < ε) (hs : s ≤ 0) :
    let R := regularizedRadialFlux (E := E) s ε
    let B := fun x => (A x).adjoint
    let S := fun x => fderiv ℝ R (A x (u x))
    HasWeakFDerivOn volume U (fun x => regularizedFactoredFlux s ε δ (A x) (u x))
      (fun x => ((B x ∘L S x ∘L A x) + δ • ContinuousLinearMap.id ℝ E) ∘L H x +
        (B x ∘L S x ∘L (ContinuousLinearMap.apply ℝ E (u x)).comp (fderiv ℝ A x) +
          (ContinuousLinearMap.apply ℝ E (R (A x (u x)))).comp (fderiv ℝ B x))) := by
  intro R B S
  let K := (1 + 2 * |s|) * ε ^ s
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let J : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (adjoint (𝕜 := ℝ) (E := E) (F := E)).toContinuousLinearEquiv.toContinuousLinearMap
  have hB : ContDiff ℝ ∞ B := J.contDiff.comp hA
  have hAu := twoBasis_hasWeakFDerivOn_smooth_coefficient e hu hA
  have hR := hasWeakFDerivOn_contDiff_comp_of_bounded_fderiv hAu
    ((contDiff_regularizedRadialFlux_twoBasis (s := s) hε).of_le (by simp))
    (M := K.toNNReal) (fun x => by
      change ‖fderiv ℝ R x‖₊ ≤ K.toNNReal
      exact_mod_cast (show ‖fderiv ℝ R x‖ ≤ (K.toNNReal : ℝ) from
        (Real.coe_toNNReal K hK).symm ▸ regularizedRadialFlux_fderiv_norm_le hε hs x))
  have hJ := (twoBasis_hasWeakFDerivOn_smooth_coefficient e hR hB).add (hu.const_smul δ)
  refine hJ.congr_ae_deriv (Eventually.of_forall fun x => ?_)
  apply ContinuousLinearMap.ext
  intro v
  change B x (S x (A x (H x v) + fderiv ℝ A x v (u x))) +
      fderiv ℝ B x v (R (A x (u x))) + δ • H x v =
    (B x (S x (A x (H x v))) + δ • H x v) +
      (B x (S x (fderiv ℝ A x v (u x))) + fderiv ℝ B x v (R (A x (u x))))
  rw [(S x).map_add, (B x).map_add]
  abel

end PLaplaceGenus

#print axioms PLaplaceGenus.twoBasis_hasWeakFDerivOn_regularizedFactoredFlux
