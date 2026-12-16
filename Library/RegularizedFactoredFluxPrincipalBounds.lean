import RegularizedRadialDerivativeLower
import RegularizedRadialDerivativeWeight
import RegularizedFactoredFluxBounds

open InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The normalized principal operator before adding scalar viscosity. -/
def regularizedFactoredPrincipal (s ε : ℝ) (A : E →L[ℝ] E) (a : E) : E →L[ℝ] E :=
  ((ε + ‖A a‖ ^ 2) ^ s)⁻¹ •
    (A.adjoint ∘L fderiv ℝ (regularizedRadialFlux s ε) (A a) ∘L A)

/-- Uniform ellipticity of the gradient-dependent principal operator. -/
theorem regularizedFactoredPrincipal_lower
    {s ε m : ℝ} (hε : 0 < ε) (hs₀ : -(1 / 2 : ℝ) ≤ s) (hs₁ : s ≤ 0)
    (hm : 0 ≤ m) (A : E →L[ℝ] E) (hA : ∀ v, m * ‖v‖ ≤ ‖A v‖) (a v : E) :
    (1 + 2 * s) * m ^ 2 * ‖v‖ ^ 2 ≤
      inner ℝ (regularizedFactoredPrincipal s ε A a v) v := by
  let w := (ε + ‖A a‖ ^ 2) ^ s
  have hw : 0 < w := by dsimp [w]; positivity
  change _ ≤ inner ℝ (w⁻¹ • A.adjoint (fderiv ℝ (regularizedRadialFlux s ε) (A a) (A v))) v
  rw [real_inner_smul_left, adjoint_inner_left]
  have h₀ := regularizedRadialFlux_fderiv_lower_weight hε hs₁ (A a) (A v)
  have h₁ : 0 ≤ 1 + 2 * s := by linarith
  have hsquare := (sq_le_sq₀ (mul_nonneg hm (norm_nonneg v)) (norm_nonneg (A v))).2 (hA v)
  calc
    _ = (1 + 2 * s) * (m * ‖v‖) ^ 2 := by ring
    _ ≤ (1 + 2 * s) * ‖A v‖ ^ 2 := mul_le_mul_of_nonneg_left hsquare h₁
    _ = w⁻¹ * ((1 + 2 * s) * w * ‖A v‖ ^ 2) := by
      field_simp [hw.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left h₀ (inv_nonneg.mpr hw.le)

/-- A uniform upper operator-norm bound for the normalized principal part. -/
theorem regularizedFactoredPrincipal_norm_le
    {s ε : ℝ} (hε : 0 < ε) (A : E →L[ℝ] E) (a : E) :
    ‖regularizedFactoredPrincipal s ε A a‖ ≤ (1 + 2 * |s|) * ‖A‖ ^ 2 := by
  let w := (ε + ‖A a‖ ^ 2) ^ s
  let D := fderiv ℝ (regularizedRadialFlux s ε) (A a)
  have hw : 0 < w := by dsimp [w]; positivity
  have hD : ‖D‖ ≤ (1 + 2 * |s|) * w :=
    regularizedRadialFlux_fderiv_norm_le_weight hε (A a)
  change ‖w⁻¹ • (A.adjoint ∘L D ∘L A)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw.le)]
  calc
    _ ≤ w⁻¹ * (‖A.adjoint‖ * ‖D ∘L A‖) :=
      mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (inv_nonneg.mpr hw.le)
    _ ≤ w⁻¹ * (‖A‖ * (((1 + 2 * |s|) * w) * ‖A‖)) := by
      rw [LinearIsometryEquiv.norm_map]
      gcongr
      exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg A))
    _ = _ := by field_simp [hw.ne']

end PLaplaceGenus

#print axioms PLaplaceGenus.regularizedFactoredPrincipal_lower
#print axioms PLaplaceGenus.regularizedFactoredPrincipal_norm_le
