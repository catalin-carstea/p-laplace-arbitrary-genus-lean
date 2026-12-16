import RegularizedFactoredEnergyLp
import MidpointCoerciveMinimization
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open MeasureTheory TopologicalSpace TauCeti Set
open scoped NNReal ENNReal

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
attribute [local instance] W1p0.instNormedAddCommGroup

set_option maxHeartbeats 2400000 in
/-- Attainment of the doubled regularization on a bounded flat chart with
prescribed Sobolev Dirichlet lift. The midpoint deficit and Poincaré
inequality give strong compactness of a minimizing sequence. -/
theorem exists_regularizedFactored_dirichlet_minimizer
    {Ω : Opens E} {c : E} {R : ℝ≥0} (hΩ : (Ω : Set E) ⊆ Metric.ball c (R : ℝ))
    (lift : W1p Vol Ω 2)
    {s ε δ M : ℝ} (hε : 0 < ε) (hs₀ : -(1 / 2 : ℝ) ≤ s) (hs₁ : s ≤ 0)
    (hδ : 0 < δ) (hM : 0 ≤ M)
    {A : E → E →L[ℝ] E} (hA : AEStronglyMeasurable A ((Vol).restrict (Ω : Set E)))
    (hMA : ∀ x, ‖A x‖ ≤ M) :
    ∃ z : W1p0 Vol Ω 2, ∀ w : W1p0 Vol Ω 2,
      (∫ x in (Ω : Set E), regularizedFactoredEnergy s ε δ (A x)
        (W1p.gradient (lift + (z : W1p Vol Ω 2)) x)) ≤
      ∫ x in (Ω : Set E), regularizedFactoredEnergy s ε δ (A x)
        (W1p.gradient (lift + (w : W1p Vol Ω 2)) x) := by
  let μ := (Vol).restrict (Ω : Set E)
  let B := W1p0 Vol Ω 2
  let G := W1p.gradientL (mu := Vol) (Omega := Ω) (p := 2)
  let D : B →L[ℝ] Lp E 2 μ := G.comp (w1p0Submodule Vol Ω 2).toSubmodule.subtypeL
  let g := G lift
  let P (z : B) := g + D z
  let F (a : Lp E 2 μ) := ∫ x, regularizedFactoredEnergy s ε δ (A x) (a x) ∂μ
  let Ψ := F ∘ P
  let K : ℝ := 2 * R + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hs : -1 < s := by linarith
  have hPoincare (z : B) : ‖z‖ ≤ K * ‖D z‖ := by
    have hv := W1p.norm_value_le_mul_norm_gradient_of_subset_ball hΩ z.property
    have hn := W1p.norm_le_norm_value_add_norm_gradient z.val
    change ‖z.val‖ ≤ K * ‖W1p.gradient z.val‖
    dsimp only [K]
    nlinarith only [hv, hn]
  have hC : Continuous Ψ :=
    (continuous_integral_regularizedFactoredEnergy (δ := δ) hε hs hs₁ hδ.le hM hA hMA).comp
      (continuous_const.add D.continuous)
  have hLower : BddBelow (Ψ '' (univ : Set B)) := by
    refine ⟨0, ?_⟩
    rintro y ⟨z, _, rfl⟩
    exact integral_regularizedFactoredEnergy_nonneg hε.le hs hs₁ hδ.le A (P z)
  have hΨ (z w : B) :
      Ψ ((1 / 2 : ℝ) • (z + w)) + (δ / (8 * K ^ 2)) * dist z w ^ 2 ≤ (Ψ z + Ψ w) / 2 := by
    have hP : P ((1 / 2 : ℝ) • (z + w)) = (1 / 2 : ℝ) • (P z + P w) := by
      dsimp only [P]
      rw [map_smul, map_add]
      module
    have hD : P z - P w = D (z - w) := by
      dsimp only [P]
      rw [map_sub]
      abel
    have hdist : dist z w ≤ K * dist (P z) (P w) := by
      rw [dist_eq_norm, dist_eq_norm, hD]
      exact hPoincare (z - w)
    have hSq := (sq_le_sq₀ dist_nonneg (mul_nonneg hK.le dist_nonneg)).2 hdist
    rw [mul_pow] at hSq
    have hS : (δ / (8 * K ^ 2)) * dist z w ^ 2 ≤ (δ / 8) * dist (P z) (P w) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hSq (by positivity : 0 ≤ δ / (8 * K ^ 2))
      refine h.trans_eq ?_
      field_simp [hK.ne']
    have hm := integral_regularizedFactoredEnergy_midpoint hε hs₀ hs₁ hδ.le hM hA hMA (P z) (P w)
    change F ((1 / 2 : ℝ) • (P z + P w)) + (δ / 8) * dist (P z) (P w) ^ 2 ≤
      (F (P z) + F (P w)) / 2 at hm
    change F (P ((1 / 2 : ℝ) • (z + w))) + _ ≤ _
    rw [hP]
    exact (add_le_add (le_refl _) hS).trans hm
  obtain ⟨z, _, hz⟩ := exists_minimizer_of_midpoint_deficit
    (S := (univ : Set B)) univ_nonempty isComplete_univ
    (fun _ _ _ _ => mem_univ _) hC.continuousOn hLower (by positivity) (fun z _ w _ => hΨ z w)
  refine ⟨z, fun w => ?_⟩
  have hRead (t : B) : W1p.gradient (lift + (t : W1p Vol Ω 2)) = P t := map_add G lift t.val
  rw [hRead z, hRead w]
  exact hz w (mem_univ _)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_regularizedFactored_dirichlet_minimizer
