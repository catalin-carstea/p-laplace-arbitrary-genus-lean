import MetricSupport.MetricFactor
import ConductivityContinuity
import ConductivityEllipticity
import Mathlib.Algebra.Order.Star.Real

open Matrix Set
open scoped NNReal InnerProductSpace

namespace PLaplaceGenus

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The upper Cholesky factor of the linearized conductivity at a covector. -/
noncomputable def conductivityFactor (p : ℝ) (G : Mat₂) (a : Covector) : Mat₂ :=
  cholesky₂ (conductivity p G a)

/-- The coordinate inverse of the conductivity factor on Euclidean covectors. -/
noncomputable def conductivityFactorInvCLM (p : ℝ) (G : Mat₂) (a : Covector) :
    Plane →L[ℝ] Plane :=
  (Matrix.toEuclideanLin (conductivityFactor p G a)⁻¹).toContinuousLinearMap

/-- The transpose of the inverse, acting on the linear functional coefficient. -/
noncomputable def conductivityFactorInvTransposeCLM (p : ℝ) (G : Mat₂) (a : Covector) :
    Plane →L[ℝ] Plane :=
  (Matrix.toEuclideanLin ((conductivityFactor p G a)⁻¹)ᵀ).toContinuousLinearMap

theorem conductivityFactor_det_ne_zero {p : ℝ} (hp : 1 < p)
    {G : Mat₂} (hG : G.PosDef) {a : Covector} (ha : a ≠ 0) :
    (conductivityFactor p G a).det ≠ 0 := by
  let B := conductivityFactor p G a
  have hC := conductivity_posDef hp hG ha
  have h := congrArg Matrix.det (show Bᵀ * B = conductivity p G a from cholesky₂_transpose_mul hC)
  rw [det_mul, det_transpose] at h
  intro hz
  change B.det = 0 at hz
  rw [hz, zero_mul] at h
  exact hC.det_pos.ne' h.symm

/-- The inverses depend continuously on the noncritical background. -/
theorem continuousOn_conductivityFactor_inverses {p : ℝ} (hp : 1 < p)
    {G : Mat₂} (hG : G.PosDef) :
    ContinuousOn (conductivityFactorInvCLM p G) {a | a ≠ 0} ∧
      ContinuousOn (conductivityFactorInvTransposeCLM p G) {a | a ≠ 0} := by
  have hC : ContinuousOn (conductivity p G) {a | a ≠ 0} :=
    continuousOn_conductivity_comp p continuous_const.continuousOn continuous_id.continuousOn
      (fun _ _ => hG) (fun _ ha => ha)
  have hB : ContinuousOn (conductivityFactor p G) {a | a ≠ 0} :=
    cholesky₂_continuousOn.comp hC (fun _ ha => Or.inl (conductivity_posDef hp hG ha))
  have hBInv : ContinuousOn (fun a => (conductivityFactor p G a)⁻¹) {a | a ≠ 0} := by
    intro a ha
    have hInv : ContinuousAt Inv.inv (conductivityFactor p G a) := by
      apply continuousAt_matrix_inv
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (conductivityFactor_det_ne_zero hp hG ha)
    exact hInv.comp_continuousWithinAt (hB a ha)
  let equiv : Mat₂ ≃ₗ[ℝ] (Plane →L[ℝ] Plane) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  have hequiv : Continuous equiv := equiv.toLinearMap.continuous_of_finiteDimensional
  have htr : Continuous (Matrix.transpose : Mat₂ → Mat₂) := continuous_id.matrix_transpose
  exact ⟨hequiv.comp_continuousOn hBInv, (hequiv.comp htr).comp_continuousOn hBInv⟩

/-- The inverse and inverse transpose have a common operator norm bound on a
closed annulus separated from the zero differential. -/
theorem exists_annulus_conductivityFactor_inverse_bound {p : ℝ} (hp : 1 < p)
    {G : Mat₂} (hG : G.PosDef) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ M : ℝ≥0, ∀ a : Plane, δ ≤ ‖a‖ → ‖a‖ ≤ R →
      ‖conductivityFactorInvCLM p G (WithLp.ofLp a)‖ ≤ M ∧
        ‖conductivityFactorInvTransposeCLM p G (WithLp.ofLp a)‖ ≤ M := by
  let K : Set Plane := {a | δ ≤ ‖a‖} ∩ Metric.closedBall 0 R
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : Plane) R).inter_left (isClosed_le continuous_const continuous_norm)
  have hmaps : MapsTo (WithLp.ofLp : Plane → Covector) K {a | a ≠ 0} := by
    intro a ha
    change WithLp.ofLp a ≠ 0
    intro hz
    have ha0 : a = 0 := WithLp.ofLp_injective 2 hz
    have hn : δ ≤ ‖a‖ := ha.1
    rw [ha0, norm_zero] at hn
    exact (not_le_of_gt hδ) hn
  have hφ : ContinuousOn (WithLp.ofLp : Plane → Covector) K := (PiLp.continuous_ofLp 2 _).continuousOn
  obtain ⟨h₁, h₂⟩ := continuousOn_conductivityFactor_inverses hp hG
  obtain ⟨b₁, hb₁⟩ := hK.bddAbove_image (h₁.comp hφ hmaps).norm
  obtain ⟨b₂, hb₂⟩ := hK.bddAbove_image (h₂.comp hφ hmaps).norm
  refine ⟨(max b₁ b₂).toNNReal, fun a ha hR => ?_⟩
  have haK : a ∈ K := ⟨ha, by simpa only [Metric.mem_closedBall, dist_zero_right] using hR⟩
  exact ⟨(hb₁ ⟨a, haK, rfl⟩).trans ((le_max_left _ _).trans (Real.le_coe_toNNReal _)),
    (hb₂ ⟨a, haK, rfl⟩).trans ((le_max_right _ _).trans (Real.le_coe_toNNReal _))⟩

/-- Applying the inverse transpose to the conductivity of an inverse-factor
variation recovers the original weighted covector. -/
theorem conductivityFactor_invTranspose_mul_conductivity_mul_inv {p : ℝ} (hp : 1 < p)
    {G : Mat₂} (hG : G.PosDef) {a : Covector} (ha : a ≠ 0) (x : Covector) :
    let B := conductivityFactor p G a
    (B⁻¹)ᵀ *ᵥ (conductivity p G a *ᵥ (B⁻¹ *ᵥ x)) = x := by
  intro B
  have hdet : IsUnit B.det := isUnit_iff_ne_zero.mpr (conductivityFactor_det_ne_zero hp hG ha)
  have hB : Bᵀ * B = conductivity p G a := cholesky₂_transpose_mul (conductivity_posDef hp hG ha)
  have hT : (B⁻¹)ᵀ * Bᵀ = 1 := by
    rw [← transpose_mul, B.mul_nonsing_inv hdet, transpose_one]
  rw [← hB, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc Bᵀ B B⁻¹, B.mul_nonsing_inv hdet,
    Matrix.mul_one, hT, one_mulVec]

/-- Pairing an ordinary direction with a coefficient transported by the inverse
transpose equals pairing that coefficient with the weighted direction. -/
theorem conductivityFactor_pair_invTranspose {p : ℝ} (hp : 1 < p)
    {G : Mat₂} (hG : G.PosDef) {a : Covector} (ha : a ≠ 0) (u v : Covector) :
    let B := conductivityFactor p G a
    ((B *ᵥ u) ⬝ᵥ ((B⁻¹)ᵀ *ᵥ v)) = u ⬝ᵥ v := by
  intro B
  have hdet : IsUnit B.det := isUnit_iff_ne_zero.mpr (conductivityFactor_det_ne_zero hp hG ha)
  nth_rw 1 [dotProduct_comm]
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    ← transpose_mul, B.nonsing_inv_mul hdet, transpose_one, one_mulVec, dotProduct_comm]

end PLaplaceGenus

#print axioms PLaplaceGenus.conductivityFactor_det_ne_zero
#print axioms PLaplaceGenus.continuousOn_conductivityFactor_inverses
#print axioms PLaplaceGenus.exists_annulus_conductivityFactor_inverse_bound
#print axioms PLaplaceGenus.conductivityFactor_invTranspose_mul_conductivity_mul_inv
#print axioms PLaplaceGenus.conductivityFactor_pair_invTranspose
