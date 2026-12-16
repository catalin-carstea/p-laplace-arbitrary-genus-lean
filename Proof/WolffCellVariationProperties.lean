import Proof.WolffCellNormalizedEstimate

open Filter Set MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

theorem variationSolution_regular_periodic_solution {p : ℝ} (hp : 1 < p) (F : ℝ → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hper : Function.Periodic F (period p))
    (horth₁ : ∫ s in (0 : ℝ)..period p, cellWeight hp s * profile hp s * F s = 0)
    (horth₂ : ∫ s in (0 : ℝ)..period p, cellWeight hp s * velocity hp s * F s = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (variationSolution hp F) ∧
    Function.Periodic (variationSolution hp F) (period p) ∧
    ∀ s, cellOperator hp (variationSolution hp F) s = F s := by
  let g₁ : ℝ → ℝ := fun s => cellWeight hp s * velocity hp s * F s / (p - 1)
  let g₂ : ℝ → ℝ := fun s => -(cellWeight hp s * profile hp s * F s) / (p - 1)
  have hg₁ : Continuous g₁ := (((cellWeight_smooth hp).continuous.mul (velocity_smooth hp).continuous).mul hF.continuous).div_const _
  have hg₂ : Continuous g₂ := ((((cellWeight_smooth hp).continuous.mul (profile_smooth hp).continuous).mul hF.continuous).neg).div_const _
  have hp₁ : Function.Periodic g₁ (period p) := fun s => by
    simp only [g₁, cellWeight_periodic hp, velocity_periodic hp, hper s]
  have hp₂ : Function.Periodic g₂ (period p) := fun s => by
    simp only [g₂, cellWeight_periodic hp, profile_periodic hp, hper s]
  have hz₁ : ∫ t in (0 : ℝ)..period p, g₁ t = 0 := by
    dsimp [g₁]
    rw [intervalIntegral.integral_div, horth₂, zero_div]
  have hz₂ : ∫ t in (0 : ℝ)..period p, g₂ t = 0 := by
    dsimp [g₂]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_neg, horth₁, neg_zero, zero_div]
  let A₁ : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, g₁ t
  let A₂ : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, g₂ t
  have hA₁ : ∀ s, HasDerivAt A₁ (cellWeight hp s * velocity hp s * F s / (p - 1)) s := primitive_hasDerivAt hg₁
  have hA₂ : ∀ s, HasDerivAt A₂ (-(cellWeight hp s * profile hp s * F s) / (p - 1)) s := primitive_hasDerivAt hg₂
  have hgs₁ : ContDiff ℝ (⊤ : ℕ∞) g₁ :=
    ((((cellWeight_smooth hp).of_le le_top).mul ((velocity_smooth hp).of_le le_top)).mul hF).div_const _
  have hgs₂ : ContDiff ℝ (⊤ : ℕ∞) g₂ :=
    (((((cellWeight_smooth hp).of_le le_top).mul ((profile_smooth hp).of_le le_top)).mul hF).neg).div_const _
  have hAs₁ : ContDiff ℝ (⊤ : ℕ∞) A₁ := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun s => (hA₁ s).differentiableAt, ?_⟩
    have he : deriv A₁ = g₁ := funext fun s => (hA₁ s).deriv
    rw [he]
    exact hgs₁
  have hAs₂ : ContDiff ℝ (⊤ : ℕ∞) A₂ := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun s => (hA₂ s).differentiableAt, ?_⟩
    have he : deriv A₂ = g₂ := funext fun s => (hA₂ s).deriv
    rw [he]
    exact hgs₂
  have hAp₁ : Function.Periodic A₁ (period p) := periodic_primitive hg₁ hp₁ hz₁
  have hAp₂ : Function.Periodic A₂ (period p) := periodic_primitive hg₂ hp₂ hz₂
  have hv : variationSolution hp F = fun s => A₁ s * profile hp s + A₂ s * velocity hp s := by
    funext s
    dsimp [variationSolution, A₁, A₂, g₁, g₂]
    congr 2 <;> apply intervalIntegral.integral_congr <;> intro t ht <;> ring
  rw [hv]
  refine ⟨?_, ?_, cellOperator_variation hp F A₁ A₂ hA₁ hA₂⟩
  · exact (hAs₁.mul ((profile_smooth hp).of_le le_top)).add (hAs₂.mul ((velocity_smooth hp).of_le le_top))
  · intro s
    change A₁ (s + period p) * profile hp (s + period p) + A₂ (s + period p) * velocity hp (s + period p) = A₁ s * profile hp s + A₂ s * velocity hp s
    rw [hAp₁ s, hAp₂ s, profile_periodic hp, velocity_periodic hp]


#print axioms variationSolution_regular_periodic_solution
end PLaplaceGenus.Wolff
