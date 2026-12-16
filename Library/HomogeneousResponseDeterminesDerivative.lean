import HomogeneousSecondResponse

namespace PLaplaceGenus

open Filter
open scoped Topology

/-- The difference of the two radially shifted responses recovers the derivative
in the original direction, provided the homogeneity exponent is not one. -/
theorem tendsto_symmetricSecondQuotient_recover_derivative
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {E : X → ℝ}
    {f k : X} {L : X →L[ℝ] ℝ} {p S : ℝ}
    (hE : HasStrictFDerivAt E L f)
    (hhom : ∀ (a : ℝ), 0 < a → ∀ x : X, E (a • x) = a ^ p * E x)
    (hS : Tendsto (symmetricSecondQuotient E f k) (𝓝[≠] 0) (𝓝 S)) :
    Tendsto (fun t : ℝ => symmetricSecondQuotient E f (k + f) t -
      symmetricSecondQuotient E f (k - f) t) (𝓝[≠] 0)
      (𝓝 (4 * (p - 1) * L k)) := by
  have h := (tendsto_symmetricSecondQuotient_add_smul hE hhom hS 1).sub
    (tendsto_symmetricSecondQuotient_add_smul hE hhom hS (-1))
  convert h using 1
  · simp [sub_eq_add_neg]
  · congr 1
    ring

/-- Equality of the existing symmetric responses on a dense space of directions
determines the derivative when the background belongs to that space. -/
theorem strictFDeriv_eq_of_symmetricSecondQuotient
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {E₁ E₂ : X → ℝ}
    {f : X} {L₁ L₂ : X →L[ℝ] ℝ} {p : ℝ} (hp : p ≠ 1)
    (hE₁ : HasStrictFDerivAt E₁ L₁ f) (hE₂ : HasStrictFDerivAt E₂ L₂ f)
    (hh₁ : ∀ (a : ℝ), 0 < a → ∀ x : X, E₁ (a • x) = a ^ p * E₁ x)
    (hh₂ : ∀ (a : ℝ), 0 < a → ∀ x : X, E₂ (a • x) = a ^ p * E₂ x)
    (directions : Submodule ℝ X) (hdense : Dense (directions : Set X)) (hf : f ∈ directions)
    (hS : ∀ k ∈ directions, ∃ S : ℝ,
      Tendsto (symmetricSecondQuotient E₁ f k) (𝓝[≠] 0) (𝓝 S) ∧
      Tendsto (symmetricSecondQuotient E₂ f k) (𝓝[≠] 0) (𝓝 S)) :
    L₁ = L₂ := by
  apply DFunLike.ext'
  apply L₁.continuous.ext_on hdense L₂.continuous
  intro k hk
  obtain ⟨S, hS₁, hS₂⟩ := hS k hk
  obtain ⟨Spos, hp₁, hp₂⟩ := hS (k + f) (directions.add_mem hk hf)
  obtain ⟨Sneg, hn₁, hn₂⟩ := hS (k - f) (directions.sub_mem hk hf)
  have h₁ := tendsto_nhds_unique
    (tendsto_symmetricSecondQuotient_recover_derivative hE₁ hh₁ hS₁) (hp₁.sub hn₁)
  have h₂ := tendsto_nhds_unique
    (tendsto_symmetricSecondQuotient_recover_derivative hE₂ hh₂ hS₂) (hp₂.sub hn₂)
  exact mul_left_cancel₀ (by exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hp))
    (h₁.trans h₂.symm)

end PLaplaceGenus

#print axioms PLaplaceGenus.strictFDeriv_eq_of_symmetricSecondQuotient
