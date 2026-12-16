import WolffAdaptedLinearFluxDivergence
import Proof.WolffSymmetricPrincipalRead

noncomputable section

open Function Set Matrix ContinuousLinearMap
open scoped ContDiff Matrix Topology BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual linear flux coefficient in adapted coordinates contains
the exact positive Piola and Wolff weight factors. -/
theorem wolffAdaptedLinearFluxCoefficient_eq_piola
    {p h : ℝ} (hp : 1 < p) (hh : 0 < h) (γ : E → ℝ)
    (Q : E → Mat₂) (a : E → E) {x : E}
    (hQ : 0 < (Q x).det) (ha : DifferentiableAt ℝ (radialPFlux p) (a x))
    (i j : Fin 2) :
    wolffAdaptedLinearFluxCoefficient p h γ Q a i j x =
      (γ x * physicalWolffFluxWeight p h x / (Q x).det) *
        (Q x * euclideanJacobian (fderiv ℝ (radialPFlux p) (a x)) * (Q x)ᵀ) i j := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  let s := γ x * physicalWolffFluxWeight p h x / (Q x).det
  let T : E →L[ℝ] Covector :=
    s • ((Q x).mulVecLin.toContinuousLinearMap.comp L.toContinuousLinearMap)
  have hT (v : E) : T v = s • (Q x *ᵥ WithLp.ofLp v) := rfl
  have hFlux : wolffMetricFluxAt p h (γ x) (Q x) x = T ∘ radialPFlux p := by
    funext v
    change _ = T (radialPFlux p v)
    rw [wolffMetricFluxAt, hT, fluxVector_adapted_eq_piola_radial hp hQ,
      radialPFlux_positive_smul p (mul_pos (inv_pos.mpr hh) (Real.exp_pos _)),
      WithLp.ofLp_smul, Matrix.mulVec_smul, rpow_exp_over_wavelength p h hh,
      smul_smul, smul_smul]
    congr 1
    simp only [s, div_eq_mul_inv]
    ring
  rw [wolffAdaptedLinearFluxCoefficient_apply, hFlux,
    (T.hasFDerivAt.comp (a x) ha.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, hT]
  let D := fderiv ℝ (radialPFlux p) (a x)
  have hD (v : E) : WithLp.ofLp (D v) = euclideanJacobian D *ᵥ WithLp.ofLp v :=
    (LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis D.toLinearMap v).symm
  change (s • (Q x *ᵥ WithLp.ofLp (D (WithLp.toLp 2 ((Q x)ᵀ *ᵥ WithLp.ofLp (chartAxis j)))))) i = _
  rw [hD, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hAxis : WithLp.ofLp (chartAxis j) = Pi.single j (1 : ℝ) := by
    rw [chartAxis, EuclideanSpace.basisFun_apply]
    rfl
  rw [hAxis, Matrix.mulVec_single_one]
  rfl

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.wolffAdaptedLinearFluxCoefficient_eq_piola
