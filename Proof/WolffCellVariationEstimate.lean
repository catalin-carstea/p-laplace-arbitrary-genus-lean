import Proof.WolffCellPrimitiveEstimate

open Filter Set MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

noncomputable def variationSolution {p : ℝ} (hp : 1 < p) (F : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..s, (cellWeight hp t * velocity hp t / (p - 1)) * F t) * profile hp s +
  (∫ t in (0 : ℝ)..s, (-(cellWeight hp t * profile hp t) / (p - 1)) * F t) * velocity hp s

/-- Cancellation in the variation formula eliminates the forcing terms from its derivative. -/
theorem variationSolution_hasDerivAt {p : ℝ} (hp : 1 < p) (F : ℝ → ℝ) (hF : Continuous F) (s : ℝ) :
    HasDerivAt (variationSolution hp F)
      ((∫ t in (0 : ℝ)..s, (cellWeight hp t * velocity hp t / (p - 1)) * F t) * velocity hp s +
       (∫ t in (0 : ℝ)..s, (-(cellWeight hp t * profile hp t) / (p - 1)) * F t) * acceleration hp s) s := by
  let g₁ : ℝ → ℝ := fun t => (cellWeight hp t * velocity hp t / (p - 1)) * F t
  let g₂ : ℝ → ℝ := fun t => (-(cellWeight hp t * profile hp t) / (p - 1)) * F t
  have hg₁ : Continuous g₁ := (((cellWeight_smooth hp).continuous.mul (velocity_smooth hp).continuous).div_const _).mul hF
  have hg₂ : Continuous g₂ := (((cellWeight_smooth hp).continuous.mul (profile_smooth hp).continuous).neg.div_const _).mul hF
  have h := ((primitive_hasDerivAt hg₁ s).mul (profile_hasDerivAt hp s)).add
    ((primitive_hasDerivAt hg₂ s).mul (velocity_hasDerivAt hp s))
  have he : g₁ s * profile hp s + (∫ t in (0 : ℝ)..s, g₁ t) * velocity hp s +
      (g₂ s * velocity hp s + (∫ t in (0 : ℝ)..s, g₂ t) * acceleration hp s) =
      (∫ t in (0 : ℝ)..s, g₁ t) * velocity hp s + (∫ t in (0 : ℝ)..s, g₂ t) * acceleration hp s := by
    dsimp [g₁, g₂]
    ring
  change HasDerivAt (variationSolution hp F) _ s at h
  rw [he] at h
  exact h

/-- The uncorrected solution and its first derivative obey a common L¹ forcing bound. -/
theorem variationSolution_C1_bound {p : ℝ} (hp : 1 < p) :
    ∃ C ≥ 0, ∀ (F : ℝ → ℝ), Continuous F → ∀ s ∈ Icc 0 (period p),
      |variationSolution hp F s| ≤ C * ∫ t in (0 : ℝ)..(period p), |F t| ∧
      |deriv (variationSolution hp F) s| ≤ C * ∫ t in (0 : ℝ)..(period p), |F t| := by
  have ha : Continuous (acceleration hp) := by
    have he : deriv (velocity hp) = acceleration hp := funext fun s => (velocity_hasDerivAt hp s).deriv
    rw [← he]
    exact (contDiff_infty_iff_deriv.mp ((velocity_smooth hp).of_le le_top)).2.continuous
  let k₁ : ℝ → ℝ := fun t => cellWeight hp t * velocity hp t / (p - 1)
  let k₂ : ℝ → ℝ := fun t => -(cellWeight hp t * profile hp t) / (p - 1)
  have hk₁ : Continuous k₁ := ((cellWeight_smooth hp).continuous.mul (velocity_smooth hp).continuous).div_const _
  have hk₂ : Continuous k₂ := ((cellWeight_smooth hp).continuous.mul (profile_smooth hp).continuous).neg.div_const _
  obtain ⟨C₁, hC₁, hb₁⟩ := wolff_variation_uniform_bound hp
  obtain ⟨C₂, hC₂, hb₂⟩ := variation_expression_uniform_bound (period p) (period_pos hp).le k₁ k₂ (velocity hp) (acceleration hp) hk₁ hk₂ (velocity_smooth hp).continuous ha
  refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), fun F hF s hs => ?_⟩
  have hL : 0 ≤ ∫ t in (0 : ℝ)..(period p), |F t| := intervalIntegral.integral_nonneg (period_pos hp).le (fun _ _ => abs_nonneg _)
  constructor
  · exact (hb₁ F hF s hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL)
  · rw [(variationSolution_hasDerivAt hp F hF s).deriv]
    exact (hb₂ F hF s hs).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hL)

#print axioms variationSolution_hasDerivAt
#print axioms variationSolution_C1_bound
end PLaplaceGenus.Wolff
