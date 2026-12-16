import SurfaceDevelopingChartReadL2

noncomputable section

open Set Filter MeasureTheory
open scoped Manifold ContDiff BigOperators

namespace PLaplaceGenus

variable {M α : Type*} [TopologicalSpace M] [MeasurableSpace M] [Fintype α]
  [ChartedSpace (EuclideanHalfSpace 2) M]

/-- A family of local forcings that agree with the partition multiples
of the source reconstructs the given section almost everywhere. -/
theorem ae_sum_forcing_eq_of_smoothPartition
    {D₁ S : Set M} (hD₁ : MeasurableSet D₁) (hsub : D₁ ⊆ S)
    (χ : SmoothPartitionOfUnity α (𝓡∂ 2) M S) {μ : Measure M}
    (f : M → ℝ) (F : α → M → ℝ)
    (hF : ∀ i, F i =ᵐ[μ.restrict D₁] fun x => χ i x * f x) :
    (fun x => ∑ i, F i x) =ᵐ[μ.restrict D₁] f := by
  filter_upwards [Filter.eventually_all.2 hF, ae_restrict_mem hD₁] with x hx hxD
  have hs : ∑ i, χ i x = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact χ.sum_eq_one (hsub hxD)
  simp_rw [hx]
  rw [← Finset.sum_mul, hs, one_mul]

end PLaplaceGenus

#print axioms PLaplaceGenus.ae_sum_forcing_eq_of_smoothPartition
