import IntrinsicSurfaceMetric
import SurfaceEnergyData

open Bundle
open scoped Manifold ContDiff

namespace PLaplaceGenus

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- The chart energy coefficients of a continuous intrinsic Riemannian
metric, with covariance supplied by the chart chain rule. -/
noncomputable def SurfaceMetricInCharts.ofIntrinsic {ι : Type*}
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (g : IntrinsicMetric M) : SurfaceMetricInCharts c where
  coeff i := intrinsicChartPlaneMetric g (c i)
  continuousOn i := (intrinsicChartPlaneMetric_continuous_posDef g (c i) (hc i)).1
  posDef i := (intrinsicChartPlaneMetric_continuous_posDef g (c i) (hc i)).2
  change_coordinates i j _x hx :=
    intrinsicChartPlaneMetric_covariant g (c i) (c j) (hc i) (hc j) hx

end PLaplaceGenus

#print axioms PLaplaceGenus.SurfaceMetricInCharts.ofIntrinsic
