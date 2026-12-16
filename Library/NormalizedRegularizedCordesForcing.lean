import FlatFacePrincipalMatrix
import NormalPlaneOperatorPairing
import CordesScaleUpper
import RegularizedFactoredFluxGeometryBound

open Matrix TauCeti InnerProductSpace ContinuousLinearMap
open scoped Matrix.Norms.Frobenius InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev E := NormalPlane
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
private abbrev b := normalPlaneBasis

/-- Normalized principal operator including scalar viscosity, with its
Cordes scaling built into the operator. -/
def normalizedRegularizedPrincipal (s ε δ : ℝ) (A : E →L[ℝ] E) (a : E) : E →L[ℝ] E :=
  let w := (ε + ‖A a‖ ^ 2) ^ s
  let P := regularizedFactoredPrincipal s ε A a
  let γ := planarCordesScale (normalPlaneOperatorMatrixL P)
  (γ / (1 + (δ / w) * γ)) • (P + (δ / w) • ContinuousLinearMap.id ℝ E)

/-- The coefficient field has one strict Cordes constant for all positive
regularizations and all nonnegative viscosities. -/
theorem exists_normalizedRegularizedPrincipal_uniform
    {s M m : ℝ} (hs₀ : -(1 / 2 : ℝ) < s) (hs₁ : s ≤ 0) (hM : 0 ≤ M) (hm : 0 < m)
    {A : E → E →L[ℝ] E} (hUpper : ∀ x, ‖A x‖ ≤ M)
    (hLower : ∀ x v, m * ‖v‖ ≤ ‖A x v‖) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x a ε, 0 < ε → ∀ δ ≥ (0 : ℝ),
      ‖(1 : Mat) - normalPlaneOperatorMatrixL (normalizedRegularizedPrincipal s ε δ (A x) a)‖ ≤ q := by
  obtain ⟨q, hq, hq₁, h⟩ := normalPlane_principal_matrix_cordes hs₀ hs₁ hM hm hUpper hLower
  refine ⟨q, hq, hq₁, fun x a ε hε δ hδ => ?_⟩
  let w := (ε + ‖A x a‖ ^ 2) ^ s
  have hw : 0 < w := by dsimp [w]; positivity
  have ha := h x a ε hε (δ / w) (div_nonneg hδ hw.le)
  simpa only [normalizedRegularizedPrincipal, map_smul, map_add, normalPlaneOperatorMatrix_id] using ha

/-- The mixed equation for the zero-trace remainder has an explicit source
from the geometry and smooth lift, uniformly bounded by gradient growth. -/
theorem normalized_regularized_remainder_equation
    {s ε δ m : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hs₀ : -(1 / 2 : ℝ) < s) (hs₁ : s ≤ 0) (hm : 0 < m)
    (A : E →L[ℝ] E) (hLower : ∀ v, m * ‖v‖ ≤ ‖A v‖) (a : E)
    (H Hlift Q : E →L[ℝ] E) {L q : ℝ} :
    let w := (ε + ‖A a‖ ^ 2) ^ s
    let D := (A.adjoint ∘L fderiv ℝ (regularizedRadialFlux s ε) (A a) ∘L A) +
      δ • ContinuousLinearMap.id ℝ E
    let P := regularizedFactoredPrincipal s ε A a
    let γ := planarCordesScale (normalPlaneOperatorMatrixL P)
    let γ' := γ / (1 + (δ / w) * γ)
    let B := normalizedRegularizedPrincipal s ε δ A a
    let M := normalPlaneOperatorMatrixL B
    let S := (γ' / w) * traceCLM ℝ E Q + traceCLM ℝ E (B ∘L Hlift)
    traceCLM ℝ E (D ∘L (H + Hlift)) + traceCLM ℝ E Q = 0 →
    |traceCLM ℝ E Q| ≤ w * L →
    ‖(1 : Mat) - M‖ ≤ q →
      (∑ i, ∑ j, M i j * normalPlaneOperatorMatrixL H i j) + S = 0 ∧
      |S| ≤ ((1 + 2 * s) * m ^ 2)⁻¹ * L + (‖(1 : Mat)‖ + q) * ‖normalPlaneOperatorMatrixL Hlift‖ := by
  intro w D P γ γ' B M S hEq hQ hDef
  let l := (1 + 2 * s) * m ^ 2
  have hl : 0 < l := mul_pos (by linarith) (pow_pos hm _)
  have hw : 0 < w := by dsimp [w]; positivity
  have hLowerDiag (i : Fin 2) : l ≤ normalPlaneOperatorMatrixL P i i := by
    have h := regularizedFactoredPrincipal_lower hε hs₀.le hs₁ hm.le A hLower a (b i)
    rw [OrthonormalBasis.norm_eq_one, one_pow, mul_one] at h
    change l ≤ inner ℝ (b i) (P (b i))
    exact h.trans_eq (real_inner_comm _ _)
  obtain ⟨hγ', hγ'le⟩ := nonneg_and_le_inv_adjustedCordesScale_of_diagonal_lower
    (normalPlaneOperatorMatrixL P) hl (div_nonneg hδ hw.le) (hLowerDiag 0) (hLowerDiag 1)
  change 0 ≤ γ' at hγ'
  change γ' ≤ l⁻¹ at hγ'le
  have hB : B = (γ' / w) • D := by
    change γ' • (w⁻¹ • (A.adjoint ∘L fderiv ℝ (regularizedRadialFlux s ε) (A a) ∘L A) +
      (δ / w) • ContinuousLinearMap.id ℝ E) = _
    dsimp only [D]
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    rw [← div_eq_mul_inv, show γ' * (δ / w) = (γ' / w) * δ by ring]
  have hSymP (v z : E) : ⟪P v, z⟫_ℝ = ⟪P z, v⟫_ℝ :=
    regularizedFactoredPrincipal_inner_comm hε A a v z
  have hSym (i j : Fin 2) : M j i = M i j := by
    change ⟪b j, γ' • (P (b i) + (δ / w) • b i)⟫_ℝ =
      ⟪b i, γ' • (P (b j) + (δ / w) • b j)⟫_ℝ
    simp only [real_inner_smul_right, inner_add_right]
    rw [show ⟪b j, P (b i)⟫_ℝ = ⟪P (b i), b j⟫_ℝ from real_inner_comm _ _,
      hSymP (b i) (b j), show ⟪P (b j), b i⟫_ℝ = ⟪b i, P (b j)⟫_ℝ from real_inner_comm _ _,
      show ⟪b j, b i⟫_ℝ = ⟪b i, b j⟫_ℝ from real_inner_comm _ _]
  have hSNo : |(γ' / w) * traceCLM ℝ E Q| ≤ l⁻¹ * L := by
    have hL : 0 ≤ L := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hQ) hw
    rw [abs_mul, abs_of_nonneg (div_nonneg hγ' hw.le)]
    calc
      _ ≤ (γ' / w) * (w * L) := mul_le_mul_of_nonneg_left hQ (div_nonneg hγ' hw.le)
      _ = γ' * L := by field_simp [hw.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hγ'le hL
  constructor
  · rw [← trace_comp_eq_sum_normalPlaneOperatorPairing B H hSym]
    change traceCLM ℝ E (B ∘L H) + ((γ' / w) * traceCLM ℝ E Q + traceCLM ℝ E (B ∘L Hlift)) = 0
    have h : traceCLM ℝ E (B ∘L (H + Hlift)) + (γ' / w) * traceCLM ℝ E Q = 0 := by
      rw [hB, smul_comp, map_smul, smul_eq_mul, ← mul_add, hEq, mul_zero]
    rw [comp_add, map_add] at h
    linarith only [h]
  · have hN : ‖M‖ ≤ ‖(1 : Mat)‖ + q := by
      have h := norm_sub_le (1 : Mat) ((1 : Mat) - M)
      rw [sub_sub_cancel] at h
      exact h.trans (add_le_add (le_refl _) hDef)
    change |(γ' / w) * traceCLM ℝ E Q + traceCLM ℝ E (B ∘L Hlift)| ≤ _
    exact (abs_add_le _ _).trans (add_le_add hSNo (by
      rw [trace_comp_eq_sum_normalPlaneOperatorPairing B Hlift hSym]
      exact (abs_planar_hessian_pairing_le M (normalPlaneOperatorMatrixL Hlift)).trans
        (mul_le_mul_of_nonneg_right hN (norm_nonneg _))))

end PLaplaceGenus

#print axioms PLaplaceGenus.normalized_regularized_remainder_equation

#print axioms PLaplaceGenus.exists_normalizedRegularizedPrincipal_uniform
