import SurfacePartition
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.RCLike.Real

open Set Metric
open scoped Manifold ContDiff

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- The compact chart core equals the closure of the open domain used for the
Sobolev equation. This also identifies the points where a closed jet represents
the classical partial derivatives. -/
theorem coordinateClosure_eq_closure_domain (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) :
    c.coordinateClosure = closure (c.domain : Set _) := by
  let K := closedBall c.center.val c.radius ∩ range (𝓡∂ 2)
  have hKi : interior K = (c.domain : Set _) := by
    dsimp only [K]
    rw [interior_inter, interior_closedBall _ c.radius_pos.ne', interior_range_modelWithCornersEuclideanHalfSpace]
    rfl
  have hKconv : Convex ℝ K := (convex_closedBall _ _).inter (𝓡∂ 2).convex_range
  have hKcl : K ⊆ closure (c.domain : Set _) := by
    have hne : (interior K).Nonempty := hKi ▸ c.domain_nonempty
    rw [← hKi, hKconv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  have hCsub : c.coordinateClosure ⊆ K := by
    rintro _ ⟨x, hx, rfl⟩
    let L := (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) ⁻¹'
      closedBall c.center.val c.radius
    have hclosed : IsClosed (c.chart.symm '' L) := by
      have hL : IsCompact L := by
        have hhalf : IsClosed {q : EuclideanSpace ℝ (Fin 2) | 0 ≤ q 0} :=
          isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)
        exact hhalf.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall _ _)
      exact (hL.image_of_continuousOn
        (c.chart.symm.continuousOn.mono c.closedBall_subset_target)).isClosed
    have hx' := closure_minimal
      (show c.source ⊆ c.chart.symm '' L from
        image_mono fun _ hy => ball_subset_closedBall hy) hclosed hx
    obtain ⟨q, hq, rfl⟩ := hx'
    change (𝓡∂ 2) (c.chart (c.chart.symm q)) ∈ K
    rw [c.chart.right_inv (c.closedBall_subset_target hq)]
    exact ⟨hq, mem_range_self q⟩
  exact (hCsub.trans hKcl).antisymm
    (closure_minimal (c.domain_subset_coordinateClosure hc) c.isCompact_coordinateClosure.isClosed)

theorem interior_coordinateClosure_eq_domain (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) :
    interior c.coordinateClosure = (c.domain : Set _) := by
  rw [c.coordinateClosure_eq_closure_domain hc, c.convex_domain.interior_closure_eq_interior_of_nonempty_interior]
  · exact c.domain.isOpen.interior_eq
  · simpa only [c.domain.isOpen.interior_eq] using c.domain_nonempty

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.coordinateClosure_eq_closure_domain
#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.interior_coordinateClosure_eq_domain
