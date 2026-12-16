import RegularizedFactoredEnergy

open Set InnerProductSpace
open scoped InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A fixed regularization has a locally quadratic energy with a global
difference bound in terms of the two gradient arguments. -/
theorem norm_regularizedFactoredEnergy_sub_le
    {s ε δ M : ℝ} (hε : 0 < ε) (hs₀ : -1 < s) (hs₁ : s ≤ 0) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (A : E →L[ℝ] E) (hA : ‖A‖ ≤ M) (x y : E) :
    ‖regularizedFactoredEnergy s ε δ A y - regularizedFactoredEnergy s ε δ A x‖ ≤
      ((M ^ 2 * ((1 + 2 * |s|) * ε ^ s) + δ) * (‖x‖ + ‖y‖)) * ‖y - x‖ := by
  let d := y - x
  let C := M ^ 2 * ((1 + 2 * |s|) * ε ^ s) + δ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let p (t : ℝ) := x + t • d
  let Eψ := regularizedFactoredEnergy s ε δ A
  let F := Eψ ∘ p
  let J := regularizedFactoredFlux s ε δ A
  have hp (t : ℝ) : HasDerivAt p d t := by
    simpa only [p, id_eq, one_smul] using ((hasDerivAt_id t).smul_const d).const_add x
  have hF (t : ℝ) : HasDerivAt F ⟪J (p t), d⟫_ℝ t :=
    (hasFDerivAt_regularizedFactoredEnergy hε hs₀ A (p t) (δ := δ)).comp_hasDerivAt t (hp t)
  have hJ (z : E) : ‖J z‖ ≤ C * ‖z‖ := by
    have hb := regularizedFactoredFlux_norm_sub_le hε hs₁ hδ hM A hA 0 z
    have hz : J 0 = 0 := by simp [J, regularizedFactoredFlux, regularizedRadialFlux]
    change ‖J z - J 0‖ ≤ C * ‖z - 0‖ at hb
    rwa [hz, sub_zero, sub_zero] at hb
  have H : ‖F 1 - F 0‖ ≤ C * (‖x‖ + ‖y‖) * ‖d‖ :=
    norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t _ => (hF t).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs]
        have hpEq : p t = (1 - t) • x + t • y := by dsimp [p, d]; module
        have hpNorm : ‖p t‖ ≤ ‖x‖ + ‖y‖ := by
          rw [hpEq]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le),
            Real.norm_of_nonneg ht.1]
          exact add_le_add ((mul_le_mul_of_nonneg_right (by linarith [ht.1]) (norm_nonneg x)).trans_eq (one_mul _))
            ((mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg y)).trans_eq (one_mul _))
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          ((hJ (p t)).trans (mul_le_mul_of_nonneg_left hpNorm hC)) (norm_nonneg _)))
  have h₀ : p 0 = x := by simp [p]
  have h₁ : p 1 = y := by dsimp [p, d]; rw [one_smul]; abel
  change ‖Eψ (p 1) - Eψ (p 0)‖ ≤ _ at H
  rwa [h₁, h₀] at H

end PLaplaceGenus

#print axioms PLaplaceGenus.norm_regularizedFactoredEnergy_sub_le
