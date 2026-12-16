import RegularizedFactoredFluxPositionDerivative
import TauCeti.Analysis.InnerProductSpace.Trace.OpNorm

open TauCeti InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The differentiated coefficient part of the regularized weak equation
has linear gradient growth after division by the radial weight. -/
theorem norm_trace_regularizedFactoredFlux_geometry_le
    {s ε : ℝ} (hε : 0 < ε) {A : E → E →L[ℝ] E} {x a : E}
    (hA : DifferentiableAt ℝ A x) :
    let B := fun y => (A y).adjoint
    let R := regularizedRadialFlux (E := E) s ε
    let S := fderiv ℝ R (A x a)
    let Q := ((B x ∘L S) ∘L (ContinuousLinearMap.apply ℝ E a).comp (fderiv ℝ A x)) +
      (ContinuousLinearMap.apply ℝ E (R (A x a))).comp (fderiv ℝ B x)
    let w := (ε + ‖A x a‖ ^ 2) ^ s
    |traceCLM ℝ E Q| ≤
      w * (Module.finrank ℝ E * ((2 + 2 * |s|) * ‖A x‖ * ‖fderiv ℝ A x‖ * ‖a‖)) := by
  intro B R S Q w
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hB (v : E) : fderiv ℝ B x v = (fderiv ℝ A x v).adjoint := by
    let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
      (adjoint (𝕜 := ℝ) (E := E) (F := E)).toContinuousLinearEquiv.toContinuousLinearMap
    have hL : HasFDerivAt B (L ∘L fderiv ℝ A x) x := L.hasFDerivAt.comp x hA.hasFDerivAt
    rw [hL.fderiv]
    rfl
  have hOp (v : E) :
      ‖Q v‖ ≤ w * ((2 + 2 * |s|) * ‖A x‖ * ‖fderiv ℝ A x‖ * ‖a‖) * ‖v‖ := by
    let U (t : ℝ) := A (x + t • v)
    let C := fderiv ℝ A x v
    have hp : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hu₀ : U 0 = A x := by simp [U]
    have hU : HasDerivAt U C 0 := hA.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
    have hDer := hasDerivAt_regularizedFactoredFlux_position (δ := 0) (s := s) hε hU a
    have hQ : Q v = deriv (fun u => regularizedFactoredFlux s ε 0 (U u) a) 0 := by
      rw [hDer.deriv]
      change (A x).adjoint (S ((fderiv ℝ A x v) a)) + fderiv ℝ B x v (R (A x a)) =
        C.adjoint (R (U 0 a)) + (U 0).adjoint (fderiv ℝ R (U 0 a) (C a))
      rw [hB, hu₀, add_comm]
    have hC := (fderiv ℝ A x).le_opNorm v
    have hb := norm_regularizedFactoredFlux_positionDeriv_le (δ := 0) (s := s) hε hU a
    rw [← hQ, hu₀] at hb
    calc
      _ ≤ _ := hb
      _ ≤ w * ((2 + 2 * |s|) * ‖A x‖ * (‖fderiv ℝ A x‖ * ‖v‖) * ‖a‖) := by
        apply mul_le_mul_of_nonneg_left _ hw
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by positivity))
          (norm_nonneg _)
      _ = _ := by ring
  have hNorm := ContinuousLinearMap.opNorm_le_bound Q
    (show 0 ≤ w * ((2 + 2 * |s|) * ‖A x‖ * ‖fderiv ℝ A x‖ * ‖a‖) by positivity) hOp
  calc
    |traceCLM ℝ E Q| = ‖traceCLM ℝ E Q‖ := (Real.norm_eq_abs _).symm
    _ ≤ (Module.finrank ℝ E) * ‖Q‖ := ContinuousLinearMap.norm_traceCLM_le Q
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hNorm (show (0 : ℝ) ≤ Module.finrank ℝ E by positivity)
      convert h using 1; ring

end PLaplaceGenus

#print axioms PLaplaceGenus.norm_trace_regularizedFactoredFlux_geometry_le
