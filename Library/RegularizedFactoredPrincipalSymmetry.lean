import RegularizedFactoredFluxPrincipalBounds

open InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem regularizedRadialFlux_fderiv_inner_comm {s ε : ℝ} (hε : 0 < ε) (x v z : E) :
    ⟪fderiv ℝ (regularizedRadialFlux s ε) x v, z⟫_ℝ =
      ⟪fderiv ℝ (regularizedRadialFlux s ε) x z, v⟫_ℝ := by
  let r := ε + ‖x‖ ^ 2
  rw [(hasFDerivAt_regularizedRadialFlux hε x (s := s)).fderiv]
  change ⟪r ^ s • v + ((2 * s * r ^ (s - 1)) * ⟪x, v⟫_ℝ) • x, z⟫_ℝ =
    ⟪r ^ s • z + ((2 * s * r ^ (s - 1)) * ⟪x, z⟫_ℝ) • x, v⟫_ℝ
  simp only [inner_add_left, real_inner_smul_left, show ⟪v, z⟫_ℝ = ⟪z, v⟫_ℝ from real_inner_comm _ _]
  ring

variable [CompleteSpace E]

theorem regularizedFactoredPrincipal_inner_comm {s ε : ℝ} (hε : 0 < ε)
    (A : E →L[ℝ] E) (a v z : E) :
    ⟪regularizedFactoredPrincipal s ε A a v, z⟫_ℝ =
      ⟪regularizedFactoredPrincipal s ε A a z, v⟫_ℝ := by
  let w := (ε + ‖A a‖ ^ 2) ^ s
  let D := fderiv ℝ (regularizedRadialFlux s ε) (A a)
  change ⟪w⁻¹ • A.adjoint (D (A v)), z⟫_ℝ =
    ⟪w⁻¹ • A.adjoint (D (A z)), v⟫_ℝ
  simp only [real_inner_smul_left, adjoint_inner_left]
  rw [regularizedRadialFlux_fderiv_inner_comm hε (A a) (A v) (A z)]

end PLaplaceGenus

#print axioms PLaplaceGenus.regularizedFactoredPrincipal_inner_comm
