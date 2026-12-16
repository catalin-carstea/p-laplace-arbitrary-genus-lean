import Proof.WolffCompositionJet

noncomputable section

open Function Set
open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A common family of rescaled derivative bounds through order three
is retained by the actual inverse-chart composition. -/
theorem scaled_threeJet_comp_inverseChart_le
    {β : E → F} {g : F → G} {S : Set E} {T : Set F} {x : E}
    (hβ : ContDiffOn ℝ 3 β S) (hg : ContDiffOn ℝ 3 g T)
    (hS : IsOpen S) (hT : IsOpen T) (hmap : MapsTo β S T) (hx : x ∈ S)
    {h A C : ℝ} (hh : 0 < h) (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hb₁ : ‖iteratedFDeriv ℝ 1 β x‖ ≤ A)
    (hb₂ : h * ‖iteratedFDeriv ℝ 2 β x‖ ≤ A)
    (hb₃ : h^2 * ‖iteratedFDeriv ℝ 3 β x‖ ≤ A)
    (hG : ∀ n ≤ 3, h^n * ‖iteratedFDeriv ℝ n g (β x)‖ ≤ C)
    {n : ℕ} (hn : n ≤ 3) :
    h^n * ‖iteratedFDeriv ℝ n (g ∘ β) x‖ ≤ C*(A + 3*A^2 + A^3) := by
  have hp := norm_iteratedFDerivWithin_comp_three hβ hg hS.uniqueDiffOn hT.uniqueDiffOn hmap hx
  simp only [iteratedFDerivWithin_of_isOpen _ hS hx, iteratedFDerivWithin_of_isOpen _ hT (hmap hx)] at hp
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hG₁ := hG 1 (by decide)
  rw [pow_one] at hG₁
  have hbound₁ : C*A ≤ C*(A + 3*A^2 + A^3) := by
    apply mul_le_mul_of_nonneg_left _ hC
    exact le_add_of_nonneg_right (by positivity) |>.trans (le_add_of_nonneg_right (by positivity))
  interval_cases n
  · simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Function.comp_apply] at ⊢
    have h := hG 0 (by decide)
    simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left hA hC |>.trans hbound₁)
  · rw [pow_one]
    calc
      _ ≤ h * (‖iteratedFDeriv ℝ 1 g (β x)‖ * ‖iteratedFDeriv ℝ 1 β x‖) :=
        mul_le_mul_of_nonneg_left hp.1 hh.le
      _ = (h * ‖iteratedFDeriv ℝ 1 g (β x)‖) * ‖iteratedFDeriv ℝ 1 β x‖ := by ring
      _ ≤ C*A := mul_le_mul hG₁ hb₁ (norm_nonneg _) hC
      _ ≤ _ := hbound₁
  · calc
      _ ≤ h^2 * (‖iteratedFDeriv ℝ 1 g (β x)‖ * ‖iteratedFDeriv ℝ 2 β x‖ +
          ‖iteratedFDeriv ℝ 2 g (β x)‖ * ‖iteratedFDeriv ℝ 1 β x‖^2) :=
        mul_le_mul_of_nonneg_left hp.2.1 (sq_nonneg _)
      _ = (h * ‖iteratedFDeriv ℝ 1 g (β x)‖) * (h * ‖iteratedFDeriv ℝ 2 β x‖) +
          (h^2 * ‖iteratedFDeriv ℝ 2 g (β x)‖) * ‖iteratedFDeriv ℝ 1 β x‖^2 := by ring
      _ ≤ C*A + C*A^2 := add_le_add (mul_le_mul hG₁ hb₂ (by positivity) hC)
        (mul_le_mul (hG 2 (by decide)) (pow_le_pow_left₀ (norm_nonneg _) hb₁ 2) (by positivity) hC)
      _ ≤ _ := by
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ hC
        nlinarith [pow_nonneg hA₀ 3, sq_nonneg A]
  · calc
      _ ≤ h^3 * (‖iteratedFDeriv ℝ 1 g (β x)‖ * ‖iteratedFDeriv ℝ 3 β x‖ +
          3 * ‖iteratedFDeriv ℝ 2 g (β x)‖ * ‖iteratedFDeriv ℝ 2 β x‖ * ‖iteratedFDeriv ℝ 1 β x‖ +
          ‖iteratedFDeriv ℝ 3 g (β x)‖ * ‖iteratedFDeriv ℝ 1 β x‖^3) :=
        mul_le_mul_of_nonneg_left hp.2.2 (pow_nonneg hh.le _)
      _ = (h * ‖iteratedFDeriv ℝ 1 g (β x)‖) * (h^2 * ‖iteratedFDeriv ℝ 3 β x‖) +
          3 * (h^2 * ‖iteratedFDeriv ℝ 2 g (β x)‖) * (h * ‖iteratedFDeriv ℝ 2 β x‖) *
            ‖iteratedFDeriv ℝ 1 β x‖ +
          (h^3 * ‖iteratedFDeriv ℝ 3 g (β x)‖) * ‖iteratedFDeriv ℝ 1 β x‖^3 := by ring
      _ ≤ C*A + 3*C*A*A + C*A^3 := by
        have hFirst := mul_le_mul hG₁ hb₃ (by positivity) hC
        have hSecond := mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left (hG 2 (by decide)) (by norm_num : 0 ≤ (3:ℝ)))
            hb₂ (by positivity) (by positivity))
          hb₁ (norm_nonneg _) (by positivity)
        have hThird := mul_le_mul (hG 3 le_rfl)
          (pow_le_pow_left₀ (norm_nonneg _) hb₁ 3) (by positivity) hC
        exact add_le_add (add_le_add hFirst hSecond) hThird
      _ = _ := by ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.scaled_threeJet_comp_inverseChart_le
