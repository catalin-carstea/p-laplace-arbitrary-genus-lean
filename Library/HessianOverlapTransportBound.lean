import BilinearJetPrecomp

noncomputable section

set_option maxHeartbeats 2100000

open Function

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "G" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] E →L[ℝ] ℝ
local notation "J" => E →L[ℝ] E →L[ℝ] E

/-- The two terms of the Hessian chain rule, bundled as a continuous bilinear form. -/
def composeHessianReading (L : E →L[ℝ] E) (P : J) (D : G) (Q : H) : H :=
  bilinearJetPrecomp L Q + (ContinuousLinearMap.compL ℝ E E ℝ D).comp P

@[simp] theorem composeHessianReading_apply (L : E →L[ℝ] E) (P : J) (D : G) (Q : H)
    (a b : E) : composeHessianReading L P D Q a b = Q (L a) (L b) + D (P a b) := by
  simp [composeHessianReading]

/-- A quantitative Hessian chain rule with compact remainders. Only the
first term uses the Hessian difference. The other terms use the size
of the first and second jets and the smooth coordinate transition. -/
theorem norm_composeHessianReading_sub_le
    (L₁ L₂ : E →L[ℝ] E) (P₁ P₂ : J) (D₁ D₂ : G) (Q₁ Q₂ : H)
    {a b M N : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (ha₁ : ‖L₁‖ ≤ a) (ha₂ : ‖L₂‖ ≤ a) (hb₁ : ‖P₁‖ ≤ b)
    (hQ₂ : ‖Q₂‖ ≤ M) (hD₂ : ‖D₂‖ ≤ N) :
    ‖composeHessianReading L₁ P₁ D₁ Q₁ - composeHessianReading L₂ P₂ D₂ Q₂‖ ≤
      a ^ 2 * ‖Q₁ - Q₂‖ + 2 * M * a * ‖L₁ - L₂‖ + b * ‖D₁ - D₂‖ + N * ‖P₁ - P₂‖ := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro x y
  have hL₁ (z : E) : ‖L₁ z‖ ≤ a * ‖z‖ :=
    (L₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right ha₁ (norm_nonneg _))
  have hL₂ (z : E) : ‖L₂ z‖ ≤ a * ‖z‖ :=
    (L₂.le_opNorm _).trans (mul_le_mul_of_nonneg_right ha₂ (norm_nonneg _))
  have he : (composeHessianReading L₁ P₁ D₁ Q₁ - composeHessianReading L₂ P₂ D₂ Q₂) x y =
      ((Q₁ - Q₂) (L₁ x) (L₁ y)) +
      Q₂ ((L₁ - L₂) x) (L₁ y) + Q₂ (L₂ x) ((L₁ - L₂) y) +
      (D₁ - D₂) (P₁ x y) + D₂ ((P₁ - P₂) x y) := by
    simp only [sub_apply, composeHessianReading_apply, map_sub]
    ring
  rw [he]
  have h1 : ‖(Q₁ - Q₂) (L₁ x) (L₁ y)‖ ≤ ‖Q₁ - Q₂‖ * (a * ‖x‖) * (a * ‖y‖) :=
    (ContinuousLinearMap.le_opNorm₂ (Q₁ - Q₂) _ _).trans (by gcongr <;> exact hL₁ _)
  have h2 : ‖Q₂ ((L₁ - L₂) x) (L₁ y)‖ ≤ M * (‖L₁ - L₂‖ * ‖x‖) * (a * ‖y‖) :=
    (Q₂.le_opNorm₂ _ _).trans (by gcongr; exacts [(L₁ - L₂).le_opNorm _, hL₁ _])
  have h3 : ‖Q₂ (L₂ x) ((L₁ - L₂) y)‖ ≤ M * (a * ‖x‖) * (‖L₁ - L₂‖ * ‖y‖) :=
    (Q₂.le_opNorm₂ _ _).trans (by gcongr; exacts [hL₂ _, (L₁ - L₂).le_opNorm _])
  have h4 : ‖(D₁ - D₂) (P₁ x y)‖ ≤ ‖D₁ - D₂‖ * (b * ‖x‖ * ‖y‖) :=
    ((D₁ - D₂).le_opNorm _).trans (by gcongr; exact (P₁.le_opNorm₂ _ _).trans (by gcongr))
  have h5 : ‖D₂ ((P₁ - P₂) x y)‖ ≤ N * (‖P₁ - P₂‖ * ‖x‖ * ‖y‖) :=
    (D₂.le_opNorm _).trans (by gcongr; exact (P₁ - P₂).le_opNorm₂ _ _)
  calc
    _ ≤ ‖(Q₁ - Q₂) (L₁ x) (L₁ y)‖ + ‖Q₂ ((L₁ - L₂) x) (L₁ y)‖ +
        ‖Q₂ (L₂ x) ((L₁ - L₂) y)‖ + ‖(D₁ - D₂) (P₁ x y)‖ +
        ‖D₂ ((P₁ - P₂) x y)‖ := by
      exact (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)

    _ ≤ ‖Q₁ - Q₂‖ * (a * ‖x‖) * (a * ‖y‖) + M * (‖L₁ - L₂‖ * ‖x‖) * (a * ‖y‖) +
        M * (a * ‖x‖) * (‖L₁ - L₂‖ * ‖y‖) + ‖D₁ - D₂‖ * (b * ‖x‖ * ‖y‖) +
        N * (‖P₁ - P₂‖ * ‖x‖ * ‖y‖) := add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5
    _ = _ := by ring

end PLaplaceGenus

#print axioms PLaplaceGenus.norm_composeHessianReading_sub_le
