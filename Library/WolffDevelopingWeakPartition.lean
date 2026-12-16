import WolffDevelopingChartTestLift

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal BigOperators Distributions

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A subordinate partition combines the physical weak readings on the
developing sheets. The chart read of each cut-off test retains the
product rule. -/
theorem developingAtlas_weak_test_of_subordinate_partition
    {M ι : Type*} [MeasurableSpace M] [Fintype ι] {μ : Measure M} {Ω : ι → Opens E}
    (A : DevelopingScalarAtlas μ Ω) (φ Q : M → ℝ) (ρ dρ : ι → M → ℝ)
    (hρ : ∀ᵐ y ∂μ, ∑ i, ρ i y = 1)
    (hdρ : ∀ᵐ y ∂μ, ∑ i, dρ i y = 0)
    (hSupport : ∀ i, ∀ᵐ y ∂μ, y ∉ A.patch i → ρ i y = 0 ∧ dρ i y = 0)
    (hMeas : ∀ i, Measurable (fun y => ρ i y * Q y + φ y * dρ i y))
    (hInt : ∀ i, Integrable (fun y => ρ i y * Q y + φ y * dρ i y) μ)
    (f : ∀ i, 𝓓(Ω i, ℝ)) (F : ι → E → E)
    (hRead : ∀ i, (fun x => ρ i (A.read i x) * Q (A.read i x) + φ (A.read i x) * dρ i (A.read i x))
      =ᵐ[(volume : Measure E).restrict (Ω i)]
      fun x => fderiv ℝ (f i : E → ℝ) x (F i x))
    (hTest : ∀ i, (∫ x in (Ω i : Set E), fderiv ℝ (f i : E → ℝ) x (F i x)) = 0) :
    (∫ y, Q y ∂μ) = 0 := by
  let V (i : ι) (y : M) := ρ i y * Q y + φ y * dρ i y
  have hTerm (i : ι) : (∫ y, V i y ∂μ) = 0 := by
    calc
      _ = ∫ y, (A.patch i).indicator (V i) y ∂μ := by
        apply integral_congr_ae
        filter_upwards [hSupport i] with y hy
        by_cases hp : y ∈ A.patch i
        · exact (indicator_of_mem hp _).symm
        · simp [V, hp, (hy hp).1, (hy hp).2]
      _ = ∫ y in A.patch i, V i y ∂μ := integral_indicator (A.measurable_patch i)
      _ = ∫ x in (Ω i : Set E), V i (A.read i x) := by
        rw [← (A.chartMeasure i).map_eq]
        exact integral_map (A.chartMeasure i).aemeasurable (hMeas i).aestronglyMeasurable
      _ = 0 := (integral_congr_ae (hRead i)).trans (hTest i)
  have hsum : Q =ᵐ[μ] fun y => ∑ i, V i y := by
    filter_upwards [hρ, hdρ] with y hy hdy
    simp [V, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hy, hdy]
  rw [integral_congr_ae hsum, integral_finsetSum _ (fun i _ => hInt i)]
  exact Finset.sum_eq_zero fun i _ => hTerm i

#print axioms developingAtlas_weak_test_of_subordinate_partition
end PLaplaceGenus.Wolff
