import SurfaceCharts
import SobolevOverlap
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace PLaplaceGenus
namespace RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M]

/-- The coordinate image of a compact topological support contained in the inner chart
admits a smooth cutoff with topological support compactly contained in the ambient inner ball. -/
theorem exists_innerAmbientCutoff (c : RelativelyCompactSurfaceChart M) (ρ : M → ℝ)
    (hρc : HasCompactSupport ρ) (hρ : tsupport ρ ⊆ c.innerSource) :
    ∃ χ : ChartPlane → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ ball c.center.val (c.radius / 2) ∧
      ∀ x ∈ tsupport ρ, χ (c.coordinates x) = 1 := by
  let K := c.coordinates '' tsupport ρ
  have hK : IsCompact K :=
    hρc.image_of_continuousOn <| c.chart.continuousOn_extend.mono fun _ hx => by
      simpa only [OpenPartialHomeomorph.extend_source] using (c.mem_innerSource_iff.mp (hρ hx)).1
  have hKball : K ⊆ ball c.center.val (c.radius / 2) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (c.mem_innerSource_iff.mp (hρ hx)).2
  obtain ⟨r, ⟨hr, hrlt⟩, hKr⟩ :=
    exists_pos_lt_subset_ball (half_pos c.radius_pos) hK.isClosed hKball
  obtain ⟨R, hrR, hR⟩ := exists_between hrlt
  let b : ContDiffBump c.center.val := ⟨r, R, hr, hrR⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_, ?_⟩
  · rw [b.tsupport_eq]
    exact closedBall_subset_ball hR
  · intro x hx
    exact b.one_of_mem_closedBall (ball_subset_closedBall (hKr (mem_image_of_mem _ hx)))

end RelativelyCompactSurfaceChart
end PLaplaceGenus
