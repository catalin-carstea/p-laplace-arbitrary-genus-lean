import Proof.WolffCompositionJet

noncomputable section

open Function Set
open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A slow scalar log weight retains a bounded unscaled gradient in adapted
coordinates, including a uniform bound on its semiclassically differentiated
gradient. -/
theorem inverseChart_logWeightJet_bounds
    {f : E → F} {g : F → ℝ} {S : Set E} {T : Set F} {x : E}
    (hf : ContDiffOn ℝ 3 f S) (hg : ContDiffOn ℝ 3 g T)
    (hS : IsOpen S) (hT : IsOpen T) (hmap : MapsTo f S T) (hx : x ∈ S)
    {h A D : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hD : 0 ≤ D)
    (hf₁ : ‖iteratedFDeriv ℝ 1 f x‖ ≤ A)
    (hf₂ : h * ‖iteratedFDeriv ℝ 2 f x‖ ≤ A)
    (hg₁ : ‖iteratedFDeriv ℝ 1 g (f x)‖ ≤ D)
    (hg₂ : ‖iteratedFDeriv ℝ 2 g (f x)‖ ≤ D) :
    ‖fderiv ℝ (g ∘ f) x‖ ≤ D * A ∧
      h * ‖fderiv ℝ (fderiv ℝ (g ∘ f)) x‖ ≤ D * (A + A^2) := by
  have hr := norm_iteratedFDerivWithin_comp_three hf hg hS.uniqueDiffOn hT.uniqueDiffOn hmap hx
  simp only [iteratedFDerivWithin_of_isOpen _ hS hx, iteratedFDerivWithin_of_isOpen _ hT (hmap hx)] at hr
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := g ∘ f) (x := x)]
  have hnorm : ‖fderiv ℝ (fderiv ℝ (g ∘ f)) x‖ = ‖iteratedFDeriv ℝ 2 (g ∘ f) x‖ := by
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  rw [hnorm]
  refine ⟨hr.1.trans (mul_le_mul hg₁ hf₁ (norm_nonneg _) hD),?_⟩
  calc
    _ ≤ h * (‖iteratedFDeriv ℝ 1 g (f x)‖ * ‖iteratedFDeriv ℝ 2 f x‖ +
        ‖iteratedFDeriv ℝ 2 g (f x)‖ * ‖iteratedFDeriv ℝ 1 f x‖^2) :=
      mul_le_mul_of_nonneg_left hr.2.1 hh.le
    _ = ‖iteratedFDeriv ℝ 1 g (f x)‖ * (h * ‖iteratedFDeriv ℝ 2 f x‖) +
        (h * ‖iteratedFDeriv ℝ 2 g (f x)‖) * ‖iteratedFDeriv ℝ 1 f x‖^2 := by ring
    _ ≤ D * A + D * A^2 := by
      refine add_le_add (mul_le_mul hg₁ hf₂ (mul_nonneg hh.le (norm_nonneg _)) hD)
        (mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) hf₁ 2) (sq_nonneg _) hD)
      exact (mul_le_mul_of_nonneg_right hh₁ (norm_nonneg _)).trans (by simpa using hg₂)
    _ = _ := (mul_add ..).symm

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.inverseChart_logWeightJet_bounds
