import WolffDevelopingScalarAtlas
import WolffUndoNormalizedTest
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal InnerProductSpace Distributions

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {M ι : Type*} [MeasurableSpace M] {μ : Measure M} {Ω : ι → Opens E}

/-- A local test extended by zero on the other physical sheets. -/
def developingChartTestExtension (A : DevelopingScalarAtlas μ Ω) (i : ι) (f : E → ℝ) : M → ℝ :=
  (A.patch i).indicator (f ∘ A.plane)

theorem developingChartTestExtension_memLp (A : DevelopingScalarAtlas μ Ω)
    (i : ι) {f : E → ℝ} (hf : Measurable f)
    (hLp : MemLp f 2 ((volume : Measure E).restrict (Ω i))) :
    MemLp (developingChartTestExtension A i f) 2 μ := by
  apply (memLp_indicator_iff_restrict (A.measurable_patch i).nullMeasurableSet).2
  rw [← (A.chartMeasure i).map_eq]
  apply (memLp_map_measure_iff (hf.comp A.measurable_plane).aestronglyMeasurable
    (A.chartMeasure i).aemeasurable).2
  exact hLp.ae_eq ((A.inverse_ae i).fun_comp f).symm

/-- Local chart tests lift to physical L² by the zero extension. -/
def developingChartTestLp (A : DevelopingScalarAtlas μ Ω)
    (i : ι) {f : E → ℝ} (hf : Measurable f)
    (hLp : MemLp f 2 ((volume : Measure E).restrict (Ω i))) : Lp ℝ 2 μ :=
  (developingChartTestExtension_memLp A i hf hLp).toLp _

theorem developingChartTestLp_inner (A : DevelopingScalarAtlas μ Ω) (i : ι)
    (u : Lp ℝ 2 μ) {f : E → ℝ} (hf : Measurable f)
    (hLp : MemLp f 2 ((volume : Measure E).restrict (Ω i))) :
    ⟪u, developingChartTestLp A i hf hLp⟫_ℝ =
      ∫ x in (Ω i : Set E), f x * u (A.read i x) := by
  rw [L2.inner_def]
  calc
    _ = ∫ y, (A.patch i).indicator (fun z => f (A.plane z) * u z) y ∂μ := by
      apply integral_congr_ae
      filter_upwards [(developingChartTestExtension_memLp A i hf hLp).coeFn_toLp] with y hy
      change ⟪u y, ((developingChartTestExtension_memLp A i hf hLp).toLp _) y⟫_ℝ = _
      rw [hy]
      by_cases hyP : y ∈ A.patch i <;> simp [developingChartTestExtension, hyP]
    _ = ∫ y in A.patch i, f (A.plane y) * u y ∂μ := integral_indicator (A.measurable_patch i)
    _ = ∫ x in (Ω i : Set E), f (A.plane (A.read i x)) * u (A.read i x) := by
      rw [← (A.chartMeasure i).map_eq]
      exact integral_map (A.chartMeasure i).aemeasurable
        ((hf.comp A.measurable_plane).mul (Lp.stronglyMeasurable u).measurable).aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [A.inverse_ae i] with x hx
      change A.plane (A.read i x) = x at hx
      rw [hx]

def developingCompactChartTestLp (A : DevelopingScalarAtlas μ Ω)
    (i : ι) (φ : 𝓓(Ω i, ℝ)) : Lp ℝ 2 μ :=
  developingChartTestLp A i φ.continuous.measurable
    ((φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).mono_measure Measure.restrict_le_self)

theorem developingCompactChartTestLp_inner (A : DevelopingScalarAtlas μ Ω) (i : ι)
    (u : Lp ℝ 2 μ) (φ : 𝓓(Ω i, ℝ)) :
    ⟪u, developingCompactChartTestLp A i φ⟫_ℝ =
      ∫ x in (Ω i : Set E), (φ : E → ℝ) x * u (A.read i x) :=
  developingChartTestLp_inner A i u _ _

#print axioms developingCompactChartTestLp_inner
end PLaplaceGenus.Wolff
