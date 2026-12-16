import Proof.WolffActualPrincipalJets

noncomputable section

open Filter Function Matrix
open scoped ContDiff InnerProductSpace Matrix Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The derivative of the actual radial flux is symmetric off zero. -/
theorem transpose_euclideanJacobian_radialPFlux (p : ℝ) {a : E} (ha : a ≠ 0) :
    (euclideanJacobian (fderiv ℝ (radialPFlux p) a))ᵀ =
      euclideanJacobian (fderiv ℝ (radialPFlux p) a) := by
  have hEntry (i j : Fin 2) : euclideanJacobian (fderiv ℝ (radialPFlux p) a) i j =
      ‖a‖ ^ (p-2) * (EuclideanSpace.single j (1 : ℝ)) i +
        ((p-2) * ‖a‖ ^ (p-2-2)) * a j * a i := by
    rw [euclideanJacobian_apply_axis,(hasFDerivAt_radialPFlux_ne_zero p ha).fderiv]
    have hInner : ⟪a, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = a j := by
      simp [PiLp.inner_apply]
    change _ + ((p-2) * ‖a‖ ^ (p-2-2)) *
      ⟪a,EuclideanSpace.single j (1 : ℝ)⟫_ℝ * a i = _
    rw [hInner]
    rfl
  ext i j
  rw [transpose_apply,hEntry,hEntry]
  have hAxis : (EuclideanSpace.single i (1 : ℝ)) j = (EuclideanSpace.single j (1 : ℝ)) i := by
    simp [EuclideanSpace.single,PiLp.single_apply,eq_comm]
  rw [hAxis]
  ring

/-- Symmetrize a globally smooth extension of the flux derivative.
Where the extension reads the radial flux, the principal matrix is
the exact normalized congruence. -/
def symmetricNormalizedPrincipal (κ : ℝ) (J : E → E) (Q : Mat₂) (a : E) : Mat₂ :=
  let A := euclideanJacobian (fderiv ℝ J a)
  (κ * Q.det)⁻¹ • (Q * (((1 / 2 : ℝ)) • (A + Aᵀ)) * Qᵀ)

theorem transpose_symmetricNormalizedPrincipal (κ : ℝ) (J : E → E) (Q : Mat₂) (a : E) :
    (symmetricNormalizedPrincipal κ J Q a)ᵀ = symmetricNormalizedPrincipal κ J Q a := by
  simp only [symmetricNormalizedPrincipal,transpose_smul,transpose_mul,transpose_add,
    transpose_transpose]
  rw [add_comm (euclideanJacobian (fderiv ℝ J a))ᵀ,Matrix.mul_assoc]

theorem symmetricNormalizedPrincipal_eq_radial {p κ : ℝ} {J : E → E} (Q : Mat₂) {a : E}
    (ha : a ≠ 0) (hJ : J =ᶠ[𝓝 a] radialPFlux p) :
    symmetricNormalizedPrincipal κ J Q a =
      (κ * Q.det)⁻¹ • (Q * euclideanJacobian (fderiv ℝ (radialPFlux p) a) * Qᵀ) := by
  simp only [symmetricNormalizedPrincipal,hJ.fderiv_eq,transpose_euclideanJacobian_radialPFlux p ha]
  have hHalf (A : Mat₂) : (1 / 2 : ℝ) • (A + A) = A := by
    ext i j
    simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    ring
  rw [hHalf]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.transpose_euclideanJacobian_radialPFlux
#print axioms PLaplaceGenus.Wolff.transpose_symmetricNormalizedPrincipal
#print axioms PLaplaceGenus.Wolff.symmetricNormalizedPrincipal_eq_radial
