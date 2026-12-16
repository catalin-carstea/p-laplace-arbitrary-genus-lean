import Proof.WolffAdaptedMatrix
import Proof.WolffCellFluxDerivative
import WeakGradientCoordinates

noncomputable section

open Filter Set Matrix
open scoped ContDiff Topology Matrix InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The unit covector in the phase of the unmodulated Wolff profile. -/
def unitFastProfileVector {p : ℝ} (hp : 1 < p) (s : ℝ) : E :=
  (amplitude hp s)⁻¹ • fastProfileVector hp s

theorem norm_unitFastProfileVector {p : ℝ} (hp : 1 < p) (s : ℝ) :
    ‖unitFastProfileVector hp s‖ = 1 := by
  rw [unitFastProfileVector, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (amplitude_pos hp s).le),
    norm_fastProfileVector, inv_mul_cancel₀ (amplitude_pos hp s).ne']

theorem unitFastProfileVector_components {p : ℝ} (hp : 1 < p) (s : ℝ) :
    unitFastProfileVector hp s 0 = Real.cos (phase hp s) ∧
      unitFastProfileVector hp s 1 = Real.sin (phase hp s) := by
  have ha := (amplitude_pos hp s).ne'
  constructor
  · change (amplitude hp s)⁻¹ * (amplitude hp s * Real.cos (phase hp s)) = _
    rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  · change (amplitude hp s)⁻¹ * (amplitude hp s * Real.sin (phase hp s)) = _
    rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]

/-- At the unit polar covector the physical flux derivative is exactly
the leading adapted principal matrix. -/
theorem jacobian_radialPFlux_unitFastProfileVector {p : ℝ} (hp : 1 < p) (s : ℝ) :
    euclideanJacobian (fderiv ℝ (radialPFlux p) (unitFastProfileVector hp s)) =
      adaptedPrincipal p (phase hp s) := by
  let a := unitFastProfileVector hp s
  have ha : a ≠ 0 := by
    intro hz
    have hu := norm_unitFastProfileVector hp s
    change ‖a‖ = 1 at hu
    rw [hz, norm_zero] at hu
    exact zero_ne_one hu
  have huv : ‖a‖ = 1 := norm_unitFastProfileVector hp s
  have hcomp := unitFastProfileVector_components hp s
  have hj (i j : Fin 2) :
      euclideanJacobian (fderiv ℝ (radialPFlux p) a) i j =
        ((fderiv ℝ (radialPFlux p) a) (EuclideanSpace.single j 1)) i := by
    simp [euclideanJacobian, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  have hentry (i j : Fin 2) :
      euclideanJacobian (fderiv ℝ (radialPFlux p) a) i j =
        (EuclideanSpace.single j (1 : ℝ)) i + (p-2) * a j * a i := by
    rw [hj, (hasFDerivAt_radialPFlux_ne_zero p ha).fderiv, huv]
    have hInner : ⟪a, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = a j := by
      simp [PiLp.inner_apply]
    change (1 ^ (p-2) * (EuclideanSpace.single j (1 : ℝ)) i +
      (p-2) * 1 ^ (p-2-2) * ⟪a,EuclideanSpace.single j (1 : ℝ)⟫_ℝ * a i) = _
    simp only [Real.one_rpow, one_mul, mul_one, hInner]
  apply Matrix.ext
  intro i j
  change euclideanJacobian (fderiv ℝ (radialPFlux p) a) i j = _
  rw [hentry]
  have htrig := Real.sin_sq_add_cos_sq (phase hp s)
  fin_cases i <;> fin_cases j <;>
    simp [a, hcomp.1, hcomp.2, adaptedPrincipal, denom, pow_two] <;> nlinarith

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.jacobian_radialPFlux_unitFastProfileVector
