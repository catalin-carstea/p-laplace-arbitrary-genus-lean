import WolffDevelopingChartTestCompatibility

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal Distributions

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem developingChart_memLp_of_physical_read
    {M ι : Type*} [MeasurableSpace M] {μ : Measure M} {Ω : ι → Opens E}
    (A : DevelopingScalarAtlas μ Ω) (i : ι) (u : Lp ℝ 2 μ) (f : E → ℝ)
    (hRead : (u : M → ℝ) ∘ A.read i =ᵐ[(volume : Measure E).restrict (Ω i)] f) :
    MemLp f 2 ((volume : Measure E).restrict (Ω i)) :=
  (((Lp.memLp u).mono_measure Measure.restrict_le_self).comp_measurePreserving (A.chartMeasure i)).ae_eq hRead

/-- A physical transpose supported on one sheet admits a measurable chart
representative even when its pointwise formula is specified only on that
chart. Choosing the representative preserves both its local weak pairing
and its physical L² class. -/
theorem exists_measurable_developingChartTestLp_of_read_and_support
    {M ι : Type*} [MeasurableSpace M] {μ : Measure M} {Ω : ι → Opens E}
    (A : DevelopingScalarAtlas μ Ω) (i : ι) (u : Lp ℝ 2 μ) (f : E → ℝ)
    (hRead : (u : M → ℝ) ∘ A.read i =ᵐ[(volume : Measure E).restrict (Ω i)] f)
    (hSupport : ∀ᵐ y ∂μ, y ∉ A.patch i → u y = 0) :
    ∃ (g : E → ℝ) (hg : Measurable g) (h2 : MemLp g 2 ((volume : Measure E).restrict (Ω i))),
      f =ᵐ[(volume : Measure E).restrict (Ω i)] g ∧ u = developingChartTestLp A i hg h2 := by
  have hm := developingChart_memLp_of_physical_read A i u f hRead
  let hf := hm.aestronglyMeasurable.aemeasurable
  exact ⟨hf.mk f, hf.measurable_mk, hm.ae_eq hf.ae_eq_mk, hf.ae_eq_mk,
    developingChartTestLp_eq_of_read_and_support A i u _ _ (hRead.trans hf.ae_eq_mk) hSupport⟩

#print axioms developingChart_memLp_of_physical_read
#print axioms exists_measurable_developingChartTestLp_of_read_and_support
end PLaplaceGenus.Wolff
