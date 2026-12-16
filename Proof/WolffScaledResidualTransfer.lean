import Proof.WolffCompositionJet
import Mathlib.Data.Nat.Choose.Sum

noncomputable section

open Function Set
open scoped BigOperators ContDiff

namespace PLaplaceGenus.Wolff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The first two residual derivatives retain their order under the inverse
adapted coordinates when the first derivative and the scaled second
derivative of that inverse are uniformly bounded. -/
theorem scaled_jet_comp_inverseChart_le
    {f : E → F} {g : F → ℝ} {S : Set E} {T : Set F} {x : E}
    (hf : ContDiffOn ℝ 3 f S) (hg : ContDiffOn ℝ 3 g T)
    (hS : IsOpen S) (hT : IsOpen T) (hmap : MapsTo f S T) (hx : x ∈ S)
    {h A D : ℝ} (hh : 0 < h) (hA : 1 ≤ A) (hD : 0 ≤ D)
    (hf₁ : ‖iteratedFDeriv ℝ 1 f x‖ ≤ A)
    (hf₂ : h * ‖iteratedFDeriv ℝ 2 f x‖ ≤ A)
    (hjet : ∀ i ≤ 2, h^i * ‖iteratedFDeriv ℝ i g (f x)‖ ≤ D)
    (i : ℕ) (hi : i ≤ 2) :
    h^i * ‖iteratedFDeriv ℝ i (g ∘ f) x‖ ≤ D * (A + A^2) := by
  have hr := norm_iteratedFDerivWithin_comp_three hf hg hS.uniqueDiffOn hT.uniqueDiffOn hmap hx
  simp only [iteratedFDerivWithin_of_isOpen _ hS hx, iteratedFDerivWithin_of_isOpen _ hT (hmap hx)] at hr
  have hA₂ : 0 ≤ A^2 := sq_nonneg _
  have hb₁ := hjet 1 (by decide)
  have hb₂ := hjet 2 le_rfl
  interval_cases i
  · simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,comp_apply] using
      (hjet 0 (by decide)).trans (le_mul_of_one_le_right hD (by linarith))
  · rw [pow_one] at hb₁ ⊢
    calc
      _ ≤ (h * ‖iteratedFDeriv ℝ 1 g (f x)‖) * ‖iteratedFDeriv ℝ 1 f x‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hr.1 hh.le
      _ ≤ D * A := mul_le_mul hb₁ hf₁ (norm_nonneg _) hD
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hA₂) hD
  · calc
      _ ≤ h^2 * (‖iteratedFDeriv ℝ 1 g (f x)‖ * ‖iteratedFDeriv ℝ 2 f x‖ +
          ‖iteratedFDeriv ℝ 2 g (f x)‖ * ‖iteratedFDeriv ℝ 1 f x‖^2) :=
        mul_le_mul_of_nonneg_left hr.2.1 (sq_nonneg _)
      _ = (h * ‖iteratedFDeriv ℝ 1 g (f x)‖) * (h * ‖iteratedFDeriv ℝ 2 f x‖) +
          (h^2 * ‖iteratedFDeriv ℝ 2 g (f x)‖) * ‖iteratedFDeriv ℝ 1 f x‖^2 := by ring
      _ ≤ D * A + D * A^2 := by
        apply add_le_add
        · exact mul_le_mul (by simpa only [pow_one] using hb₁) hf₂
            (mul_nonneg hh.le (norm_nonneg _)) hD
        · exact mul_le_mul hb₂ (pow_le_pow_left₀ (norm_nonneg _) hf₁ 2) (sq_nonneg _) hD
      _ = _ := (mul_add ..).symm

/-- A uniformly bounded semiclassical multiplier preserves residual order
in every product derivative for which both scaled jet bounds are available. -/
theorem scaled_jet_mul_le
    {f g : E → ℝ} {S : Set E} {x : E} {i : ℕ}
    (hf : ContDiffOn ℝ i f S) (hg : ContDiffOn ℝ i g S) (hS : IsOpen S) (hx : x ∈ S)
    {h A D : ℝ} (hh : 0 < h)
    (hfA : ∀ j ≤ i, h^j * ‖iteratedFDeriv ℝ j f x‖ ≤ A)
    (hgD : ∀ j ≤ i, h^j * ‖iteratedFDeriv ℝ j g x‖ ≤ D) :
    h^i * ‖iteratedFDeriv ℝ i (f * g) x‖ ≤ (2 : ℝ)^i * (A * D) := by
  have hmul := norm_iteratedFDerivWithin_mul_le hf hg hS.uniqueDiffOn hx le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ hS hx] at hmul
  calc
    _ ≤ h^i * ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j f x‖ * ‖iteratedFDeriv ℝ (i-j) g x‖ :=
      mul_le_mul_of_nonneg_left hmul (pow_nonneg hh.le _)
    _ = ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ) *
        ((h^j * ‖iteratedFDeriv ℝ j f x‖) * (h^(i-j) * ‖iteratedFDeriv ℝ (i-j) g x‖)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hji := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hp : h^i = h^j * h^(i-j) := by rw [← pow_add, Nat.add_sub_of_le hji]
      rw [hp]
      ring
    _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ) * (A * D) := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hfA j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          (hgD (i-j) (Nat.sub_le ..)) (mul_nonneg (pow_nonneg hh.le _) (norm_nonneg _))
          ((mul_nonneg (pow_nonneg hh.le _) (norm_nonneg _)).trans (hfA j
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))) (by positivity)
    _ = _ := by rw [← Finset.sum_mul]; exact congrArg (· * (A * D)) (by exact_mod_cast Nat.sum_range_choose i)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.scaled_jet_comp_inverseChart_le
#print axioms PLaplaceGenus.Wolff.scaled_jet_mul_le
