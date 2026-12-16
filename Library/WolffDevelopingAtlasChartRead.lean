import WolffDevelopingAtlasOfBranches
import WolffLpRestriction

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory
open scoped ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M ι : Type*} [MeasurableSpace M] {μ : Measure M} {Ω : ι → Opens E}

/-- The canonical chart L² read of a physical class on a developing
atlas uses that atlas's exact sheet restriction and area transport. -/
def developingAtlasChartReadL (A : DevelopingScalarAtlas μ Ω) (i : ι) :
    Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (A.read i) (A.chartMeasure i)).toContinuousLinearMap.comp
    (lpMeasureRestrictionL Measure.restrict_le_self)

theorem developingAtlasChartReadL_ae (A : DevelopingScalarAtlas μ Ω)
    (u : Lp ℝ 2 μ) (i : ι) :
    (developingAtlasChartReadL A i u : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (u : M → ℝ) ∘ A.read i := by
  let ur : Lp ℝ 2 (μ.restrict (A.patch i)) := lpMeasureRestrictionL Measure.restrict_le_self u
  have hu : (ur : M → ℝ) =ᵐ[μ.restrict (A.patch i)] (u : M → ℝ) :=
    lpMeasureRestrictionL_apply_ae Measure.restrict_le_self u
  exact (Lp.coeFn_compMeasurePreserving ur (A.chartMeasure i)).trans
    ((A.chartMeasure i).quasiMeasurePreserving.ae_eq_comp hu)

#print axioms developingAtlasChartReadL_ae
end PLaplaceGenus.Wolff
