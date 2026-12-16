import SurfacePiola
import WolffPhysicalDisplacement

noncomputable section

open Matrix
open scoped Matrix InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The metric flux in an orthonormal coframe is the radial flux used in
the local Sobolev estimate. -/
theorem fluxVector_one_eq_radialPFlux (p : ℝ) (v : E) :
    fluxVector p 1 (WithLp.ofLp v) = WithLp.ofLp (radialPFlux p v) := by
  have hlength : lengthSq 1 (WithLp.ofLp v) = ‖v‖ ^ 2 := by
    rw [lengthSq, inv_one, one_mulVec, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  unfold fluxVector radialPFlux
  rw [WithLp.ofLp_smul, hlength, det_one, Real.sqrt_one, one_mul, inv_one, one_mulVec]
  have hpower : (‖v‖ ^ (2 : ℕ)) ^ ((p - 2) / 2) = ‖v‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  rw [hpower]

/-- The adapted metric p-flux is the Piola transform of the radial flux
from the original orthonormal coframe. -/
theorem fluxVector_adapted_eq_piola_radial {p : ℝ} (hp : 1 < p)
    {P : Mat₂} (hP : 0 < P.det) (v : E) :
    fluxVector p (P⁻¹ᵀ * P⁻¹) (P⁻¹ᵀ *ᵥ WithLp.ofLp v) =
      P.det⁻¹ • (P *ᵥ WithLp.ofLp (radialPFlux p v)) := by
  have h := fluxVector_change_coordinates hp (Matrix.PosDef.one : (1 : Mat₂).PosDef)
    hP (WithLp.ofLp v)
  simpa only [mul_one, fluxVector_one_eq_radialPFlux] using h

/-- Scaling before taking the radial flux yields the physical exponential
weight after one application of the p-flux. -/
theorem radialPFlux_positive_smul (p : ℝ) {b : ℝ} (hb : 0 < b) (v : E) :
    radialPFlux p (b • v) = b ^ (p - 1) • radialPFlux p v := by
  rw [radialPFlux, norm_smul, Real.norm_of_nonneg hb.le, Real.mul_rpow hb.le (norm_nonneg _),
    smul_smul, radialPFlux, smul_smul]
  have hPow : b ^ (p - 1) = b ^ (p - 2) * b := by
    rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hb, Real.rpow_one]
  rw [hPow]
  congr 1
  ring

/-- At a fixed point the full weighted metric flux remainder is the
radial remainder followed by the physical Piola matrix and exponential
scale. This uses the derivative of the same flux as the nonlinear term. -/
theorem nonlinearRemainder_adapted_eq_piola_radial {p : ℝ} (hp : 1 < p)
    {P : Mat₂} (hP : 0 < P.det) {b : ℝ} (hb : 0 < b) (σ : ℝ) {a : E} (z : E)
    (ha : DifferentiableAt ℝ (radialPFlux p) a) :
    nonlinearRemainder
        (fun v : E => σ • fluxVector p (P⁻¹ᵀ * P⁻¹) (P⁻¹ᵀ *ᵥ WithLp.ofLp (b • v))) a z =
      (σ * P.det⁻¹ * b ^ (p - 1)) •
        (P *ᵥ WithLp.ofLp (nonlinearRemainder (radialPFlux p) a z)) := by
  let E₀ := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  let T : E →L[ℝ] Covector :=
    (σ * P.det⁻¹ * b ^ (p - 1)) • (P.mulVecLin.toContinuousLinearMap.comp E₀.toContinuousLinearMap)
  have hT (v : E) : T v = (σ * P.det⁻¹ * b ^ (p - 1)) • (P *ᵥ WithLp.ofLp v) := rfl
  have hd :
      (fun v : E => σ • fluxVector p (P⁻¹ᵀ * P⁻¹) (P⁻¹ᵀ *ᵥ WithLp.ofLp (b • v))) =
        T ∘ radialPFlux p := by
    funext v
    rw [Function.comp_apply, hT, fluxVector_adapted_eq_piola_radial hp hP,
      radialPFlux_positive_smul p hb, WithLp.ofLp_smul, Matrix.mulVec_smul,
      smul_smul, smul_smul]
  have hTD : fderiv ℝ (T ∘ radialPFlux p) a = T.comp (fderiv ℝ (radialPFlux p) a) :=
    (T.hasFDerivAt.comp a ha.hasFDerivAt).fderiv
  rw [hd, ← hT]
  simp only [nonlinearRemainder, hTD, Function.comp_apply, ContinuousLinearMap.comp_apply, map_sub]

#print axioms nonlinearRemainder_adapted_eq_piola_radial
#print axioms fluxVector_adapted_eq_piola_radial
#print axioms radialPFlux_positive_smul
end PLaplaceGenus.Wolff
