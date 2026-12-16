import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Set
open scoped BigOperators

namespace PLaplaceGenus

/-- Integrate a finite decomposition of a weight supported on measurable pieces. -/
theorem integral_finite_partition {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (U : Set X) (S : ι → Set X) (χ : ι → X → ℝ) (f weight : X → ℝ)
    (hS : ∀ j, MeasurableSet (S j)) (hsub : ∀ j, S j ⊆ U)
    (hpart : ∀ᵐ x ∂μ.restrict U, ∑ j, (S j).indicator (χ j) x = weight x)
    (hint : ∀ j, IntegrableOn (fun x => χ j x * f x) (S j) μ) :
    IntegrableOn (fun x => weight x * f x) U μ ∧
      (∫ x in U, weight x * f x ∂μ) = ∑ j, ∫ x in S j, χ j x * f x ∂μ := by
  classical
  have hi : ∀ j, Integrable ((S j).indicator (fun x => χ j x * f x)) (μ.restrict U) := by
    intro j
    apply (integrable_indicator_iff (hS j)).2
    simpa only [IntegrableOn, Measure.restrict_restrict_of_subset (hsub j)] using hint j
  have heq : (fun x => weight x * f x) =ᵐ[μ.restrict U]
      fun x => ∑ j, (S j).indicator (fun x => χ j x * f x) x := by
    filter_upwards [hpart] with x hx
    simp only [Set.indicator_mul_left, ← Finset.sum_mul, hx]
  refine ⟨(integrable_finsetSum Finset.univ (by simp [hi])).congr heq.symm, ?_⟩
  calc
    ∫ x in U, weight x * f x ∂μ = ∫ x, ∑ j, (S j).indicator (fun x => χ j x * f x) x ∂μ.restrict U :=
      integral_congr_ae heq
    _ = ∑ j, ∫ x, (S j).indicator (fun x => χ j x * f x) x ∂μ.restrict U := by
      exact integral_finsetSum _ (by simp [hi])
    _ = ∑ j, ∫ x in S j, χ j x * f x ∂μ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [integral_indicator (hS j), Measure.restrict_restrict_of_subset (hsub j)]

end PLaplaceGenus
