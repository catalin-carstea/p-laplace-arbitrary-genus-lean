import WolffClosedH4Jet
import WolffAffineDiscGeometry
import Proof.FoundationSupplement.TauCeti.Analysis.Complex.Euclidean.Plane
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic

noncomputable section
set_option maxHeartbeats 900000

open MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped NNReal ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem exists_closedH4Jet_of_lipschitz_model {Ω : Opens E}
    (e : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ)) {L : ℝ≥0}
    (hΩ : (e '' (Ω : Set E)).IsLipschitzDomainWith L) (hbd : Bornology.IsBounded (Ω : Set E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ChartH Ω 4, ∃ J : ClosedH4Jet Ω u,
      ∀ x, ‖J.value x‖ + ∑ j, ‖J.axisDerivative j x‖ ≤ C * ‖u‖ := by
  have hfin : Module.finrank ℝ E = 2 := by simp
  have hq : (Module.finrank ℝ E : ℝ≥0) < 4 := by rw [hfin]; norm_num
  have hq₁ : (2 : ℝ≥0∞)⁻¹ ≤ (4 : ℝ≥0∞)⁻¹ + 1 * (Module.finrank ℝ E : ℝ≥0∞)⁻¹ := by
    rw [hfin, Nat.cast_ofNat, one_mul]
    exact self_le_add_left _ _
  have hq₂ : (4 : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr (by norm_num)
  have hT := Wkp.exists_morreyEmbeddingL_of_isLipschitzDomainWith_image
    (p := 2) (q := 4) e hΩ hbd 1 hq
    (by simpa only [ENNReal.coe_ofNat, Nat.cast_one] using hq₁)
    (by simpa only [ENNReal.coe_ofNat] using hq₂)
  exact exists_closedH4Jet_of_morrey hT.choose hT.choose_spec

/-- The same closed first-jet bound applies to both fixed rescaled
disc and half-disc models. -/
theorem exists_discHalfDisc_closedH4Jet (axis : Fin 2) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ boundary (u : ChartH (discHalfDiscModel axis r boundary) 4),
      ∃ J : ClosedH4Jet (discHalfDiscModel axis r boundary) u,
        ∀ x, ‖J.value x‖ + ∑ j, ‖J.axisDerivative j x‖ ≤ C * ‖u‖ := by
  let e : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) :=
    Complex.orthonormalBasisOneI.repr.symm.trans Complex.equivRealProdL2
  have hB : (e '' (discHalfDiscModel axis r false : Set E)).IsLipschitzDomainWith 1 := by
    change (e '' ball (0 : E) r).IsLipschitzDomainWith 1
    rw [e.image_ball]
    exact isLipschitzDomainWith_ball (e 0) hr one_pos
  obtain ⟨C₀, hC₀, hJ₀⟩ := exists_closedH4Jet_of_lipschitz_model e hB
    (show Bornology.IsBounded (ball (0 : E) r) from isBounded_ball)
  obtain ⟨e', L, hH⟩ := exists_model_flatHalfBall axis r
  have hbd : Bornology.IsBounded (coordinateHalfBall axis r : Set E) := by
    rw [coe_coordinateHalfBall]
    exact (isBounded_ball : Bornology.IsBounded (ball (0 : E) r)).subset inter_subset_left
  obtain ⟨C₁, hC₁, hJ₁⟩ := exists_closedH4Jet_of_lipschitz_model e' hH hbd
  refine ⟨C₀ + C₁, add_nonneg hC₀ hC₁, ?_⟩
  intro boundary u
  cases boundary
  · obtain ⟨J, hJ⟩ := hJ₀ u
    exact ⟨J, fun x => (hJ x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁) (norm_nonneg _))⟩
  · obtain ⟨J, hJ⟩ := hJ₁ u
    exact ⟨J, fun x => (hJ x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) (norm_nonneg _))⟩

#print axioms exists_discHalfDisc_closedH4Jet
end PLaplaceGenus.Wolff
