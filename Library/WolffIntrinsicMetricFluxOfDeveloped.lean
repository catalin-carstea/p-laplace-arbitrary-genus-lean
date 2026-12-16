import WolffDevelopingGlobalWeakCorrection
import SurfaceDevelopingDualFields

noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 130000

open Filter Set Function TopologicalSpace MeasureTheory TauCeti Matrix
open scoped ContDiff Manifold ENNReal Distributions Matrix Gradient

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "Dκ" => mfderiv I 𝓘(ℝ, E)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The tangent vector corresponding to the weighted developing-coordinate
flux relative to the adapted area. Immersion makes this choice unique. -/
def developedIntrinsicMetricFlux (κ : M → E) (p : ℝ) (B : M → Mat₂)
    (σ : M → ℝ) (w : M → Covector) (x : M) : TangentSpace I x :=
  Function.invFun (Dκ κ x) (WithLp.toLp 2 (σ x • fluxVector p (B x) (w x)))

theorem developedIntrinsicMetricFlux_mfderiv (κ : M → E) (hImm : ∀ x, Injective (Dκ κ x))
    (p : ℝ) (B : M → Mat₂) (σ : M → ℝ) (w : M → Covector) (x : M) :
    Dκ κ x (developedIntrinsicMetricFlux κ p B σ w x) =
      WithLp.toLp 2 (σ x • fluxVector p (B x) (w x)) := by
  have hS : Surjective (Dκ κ x) := LinearMap.injective_iff_surjective.1 (hImm x)
  exact Function.rightInverse_invFun hS _

/-- A weighted chart flux from the corrected profile gives exactly the
developed coordinate read of the intrinsic tangent flux. -/
theorem weightedChartFlux_eq_intrinsicRead
    (κ : M → E) (hImm : ∀ x, Injective (Dκ κ x))
    (p : ℝ) (hp : 1 < p) (B : M → Mat₂) (σ : M → ℝ) (w : M → Covector)
    (y : M) (hσ : 0 < σ y) (hB : (B y).PosDef) :
    WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p (σ y) (B y)) (w y)) =
      Dκ κ y (developedIntrinsicMetricFlux κ p B σ w y) := by
  rw [developedIntrinsicMetricFlux_mfderiv κ hImm]
  exact congrArg (WithLp.toLp 2) (pChartFlux_weightedPChartMatrix hp hσ hB (w y))

#print axioms developedIntrinsicMetricFlux_mfderiv
#print axioms weightedChartFlux_eq_intrinsicRead
end PLaplaceGenus.Wolff
