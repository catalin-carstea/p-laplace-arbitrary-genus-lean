import WolffDevelopingChartTestLift

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal Distributions

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {M ι : Type*} [MeasurableSpace M] {μ : Measure M} {Ω : ι → Opens E}

/-- To identify a physical test with the local zero extension, it is
enough to check its readout on that sheet and its exterior support. -/
theorem developingChartTestLp_eq_of_read_and_support
    (A : DevelopingScalarAtlas μ Ω) (i : ι) (u : Lp ℝ 2 μ) {f : E → ℝ} (hf : Measurable f)
    (hLp : MemLp f 2 ((volume : Measure E).restrict (Ω i)))
    (hRead : (u : M → ℝ) ∘ A.read i =ᵐ[(volume : Measure E).restrict (Ω i)] f)
    (hSupport : ∀ᵐ y ∂μ, y ∉ A.patch i → u y = 0) :
    u = developingChartTestLp A i hf hLp := by
  have hLoc : (u : M → ℝ) =ᵐ[μ.restrict (A.patch i)] f ∘ A.plane := by
    rw [← (A.chartMeasure i).map_eq]
    apply (ae_map_iff (A.chartMeasure i).aemeasurable
      (measurableSet_eq_fun (Lp.stronglyMeasurable u).measurable (hf.comp A.measurable_plane))).2
    exact hRead.trans ((A.inverse_ae i).fun_comp f).symm
  apply Lp.ext
  filter_upwards [(ae_restrict_iff' (A.measurable_patch i)).1 hLoc, hSupport,
    (developingChartTestExtension_memLp A i hf hLp).coeFn_toLp] with x hIn hOut hx
  change u x = ((developingChartTestExtension_memLp A i hf hLp).toLp _) x
  rw [hx]
  by_cases hp : x ∈ A.patch i
  · simpa [developingChartTestExtension, hp] using hIn hp
  · simpa [developingChartTestExtension, hp] using hOut hp

theorem developingCompactChartTestLp_eq_of_read_and_support
    (A : DevelopingScalarAtlas μ Ω) (i : ι) (u : Lp ℝ 2 μ) (f : 𝓓(Ω i, ℝ))
    (hRead : (u : M → ℝ) ∘ A.read i =ᵐ[(volume : Measure E).restrict (Ω i)] (f : E → ℝ))
    (hSupport : ∀ᵐ y ∂μ, y ∉ A.patch i → u y = 0) :
    u = developingCompactChartTestLp A i f :=
  developingChartTestLp_eq_of_read_and_support A i u _ _ hRead hSupport

#print axioms developingChartTestLp_eq_of_read_and_support
#print axioms developingCompactChartTestLp_eq_of_read_and_support
end PLaplaceGenus.Wolff
