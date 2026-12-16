import Proof.WolffCellVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Filter Set MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

lemma periodic_primitive {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (hper : Function.Periodic g T)
    (hzero : ∫ t in (0 : ℝ)..T, g t = 0) :
    Function.Periodic (fun s => ∫ t in (0 : ℝ)..s, g t) T := by
  intro s
  change (∫ t in (0 : ℝ)..s + T, g t) = ∫ t in (0 : ℝ)..s, g t
  rw [hper.intervalIntegral_add_eq_add 0 s (fun a b => hg.intervalIntegrable a b)]
  simp [hzero]

lemma primitive_hasDerivAt {g : ℝ → ℝ} (hg : Continuous g) (s : ℝ) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, g t) (g s) s := by
  exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

/-- The unnormalized periodic solution obtained by the manuscript's explicit
variation of parameters. The two hypotheses are the weighted orthogonality conditions. -/
theorem exists_periodic_cell_solution {p : ℝ} (hp : 1 < p) (F : ℝ → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hper : Function.Periodic F (period p))
    (horth₁ : ∫ s in (0 : ℝ)..period p, cellWeight hp s * profile hp s * F s = 0)
    (horth₂ : ∫ s in (0 : ℝ)..period p, cellWeight hp s * velocity hp s * F s = 0) :
    ∃ v : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧ Function.Periodic v (period p) ∧ ∀ s, cellOperator hp v s = F s := by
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
  refine ⟨fun s => A₁ s * profile hp s + A₂ s * velocity hp s, ?_, ?_, cellOperator_variation hp F A₁ A₂ hA₁ hA₂⟩
  · exact (hAs₁.mul ((profile_smooth hp).of_le le_top)).add (hAs₂.mul ((velocity_smooth hp).of_le le_top))
  · intro s
    change A₁ (s + period p) * profile hp (s + period p) + A₂ (s + period p) * velocity hp (s + period p) = A₁ s * profile hp s + A₂ s * velocity hp s
    rw [hAp₁ s, hAp₂ s, profile_periodic hp, velocity_periodic hp]

#print axioms exists_periodic_cell_solution
end PLaplaceGenus.Wolff
