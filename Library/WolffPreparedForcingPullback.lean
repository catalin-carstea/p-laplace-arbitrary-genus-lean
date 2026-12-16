import WolffExactAmbientChartRead
import WolffDevelopingSubdomainInverseTransport

noncomputable section

set_option maxHeartbeats 1000000

open Function MeasureTheory Set Topology TopologicalSpace TauCeti

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι]

/-- Express the actual ambient forcing on the original subdomain atlas.
The norm and every planar Sobolev class are preserved by this change in the
physical L² representation. -/
theorem exists_preparedForcingPullback
    (μ : Measure M) (D : Opens M) {Ω : ι → Opens E}
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω)
    (J : ∀ i, Lp ℝ 2 (μ.restrict D) →L[ℝ] ChartValue (Ω i))
    (hJ : J = developingAmbientChartReadL μ D A)
    (err : ChartSobolevGraph Ω 2 J) (f : ι → E → ℝ)
    (hf : ∀ i, (Wkp.value 2 (err.val.2 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)] f i)
    (h : ℝ) :
    ∃ err' : ChartSobolevGraph Ω 2 (developingSubdomainChartRead μ D (developingAmbientChartReadL μ D A)),
      (∀ i, (Wkp.value 2 (err'.val.2 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)] f i) ∧
      normalizedSurfaceGraphNorm h err' = normalizedSurfaceGraphNorm h err := by
  subst J
  let Q := developingSubdomainGraphEquiv μ D 2 (developingAmbientChartReadL μ D A)
  exact ⟨Q err,fun i => (hf i : _),developingSubdomainGraphEquiv_normalizedNorm μ D h _ err⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_preparedForcingPullback
