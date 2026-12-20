import MathlibOnly.Noncritical
import SurfaceCharts
import CoordinatePiola
import FluxFrechet

noncomputable section

open Matrix
open scoped Manifold

namespace PLaplaceGenus.MathlibOnly

variable {M : Type*} [TopologicalSpace M]

/-- Reuse the same chart, relative ball, and containment proof in the released interface. -/
abbrev RelativelyCompactSurfaceChart.toReleased (c : RelativelyCompactSurfaceChart M) :
    PLaplaceGenus.RelativelyCompactSurfaceChart M where
  chart := c.chart
  center := c.center
  radius := c.radius
  radius_pos := c.radius_pos
  closedBall_subset_target := c.closedBall_subset_target

theorem RelativelyCompactSurfaceChart.innerSource_eq (c : RelativelyCompactSurfaceChart M) :
    c.innerSource = c.toReleased.innerSource := rfl

theorem RelativelyCompactSurfaceChart.coordinateChange_eq
    (c d : RelativelyCompactSurfaceChart M) :
    c.coordinateChange d = c.toReleased.coordinateChange d.toReleased := rfl

theorem fluxVector_eq (p : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    fluxVector p G v = PLaplaceGenus.fluxVector p G v := rfl

theorem coordinateDivergence_eq (V : SurfacePlane → SurfacePlane) (x : SurfacePlane) :
    coordinateDivergence V x = PLaplaceGenus.coordinateDivergence V x :=
  (PLaplaceGenus.coordinateDivergence_eq_sum V x).symm

end PLaplaceGenus.MathlibOnly
