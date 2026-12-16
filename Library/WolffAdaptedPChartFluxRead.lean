import WolffCorrectedPhysicalFluxRead
import WeightedChartPCell

noncomputable section

open Matrix
open scoped Gradient

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Re-express the physical flux in the weighted coordinate coefficient
used by the local p-harmonic regularity theorems. -/
theorem wolffAdaptedPhysicalFlux_eq_pChartFlux {p : ℝ} (hp : 1 < p) (γ : E → ℝ)
    (metric : E → Mat₂) (u : E → ℝ) (x : E) (hγ : 0 < γ x) (hG : (metric x).PosDef) :
    wolffAdaptedPhysicalFlux p γ metric u x =
      WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p (γ x) (metric x))
        (WithLp.ofLp (gradient u x))) := by
  rw [pChartFlux_weightedPChartMatrix hp hγ hG]
  rfl

#print axioms wolffAdaptedPhysicalFlux_eq_pChartFlux
end PLaplaceGenus.Wolff
