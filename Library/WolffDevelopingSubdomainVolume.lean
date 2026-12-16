import WolffDevelopingSubdomainLp

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace PLaplaceGenus.Wolff

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]

theorem developingSubdomainMeasure_univ (μ : Measure M) (D : Opens M) :
    developingSubdomainMeasure μ D univ = μ D := by
  have h := (measurePreserving_developingSubdomain_val μ D).measure_preimage
    (s := univ) MeasurableSet.univ
  simpa only [preimage_univ,Measure.restrict_apply_univ] using h

theorem isFiniteMeasure_developingSubdomainMeasure (μ : Measure M) [IsFiniteMeasure μ]
    (D : Opens M) : IsFiniteMeasure (developingSubdomainMeasure μ D) := by
  refine ⟨?_⟩
  rw [developingSubdomainMeasure_univ]
  exact measure_lt_top _ _

/-- Uniform domination by the fixed developing area controls the total
area of every moving-atlas solving region. -/
theorem exists_uniform_developingSubdomainVolume
    (μ₀ : Measure M) [IsFiniteMeasure μ₀] (ν : ℝ → Measure M)
    (S : Set ℝ) (C : ℝ) (hDom : ∀ h ∈ S, ν h ≤ ENNReal.ofReal C • μ₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h ∈ S, ∀ D : Opens M,
      (developingSubdomainMeasure (ν h) D univ).toReal ^ (2⁻¹ : ℝ) ≤ B := by
  let m := ENNReal.ofReal C * μ₀ univ
  have hm : m < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₀ univ)
  refine ⟨m.toReal ^ (2⁻¹ : ℝ),Real.rpow_nonneg ENNReal.toReal_nonneg _,fun h hh D => ?_⟩
  have hLe : ν h D ≤ m := calc
    _ ≤ ν h univ := measure_mono (subset_univ _)
    _ ≤ m := hDom h hh univ
  rw [developingSubdomainMeasure_univ]
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hm.ne hLe) (by positivity)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.developingSubdomainMeasure_univ
#print axioms PLaplaceGenus.Wolff.isFiniteMeasure_developingSubdomainMeasure
#print axioms PLaplaceGenus.Wolff.exists_uniform_developingSubdomainVolume
