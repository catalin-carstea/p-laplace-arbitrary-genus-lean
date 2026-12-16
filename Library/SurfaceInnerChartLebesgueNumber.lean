import SurfaceCoordinateClosure
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

noncomputable section

set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Metric
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)

omit [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- A sufficiently short pair in a fixed compact chart core lands in one
shared inner source. Its coordinate distance in the shared chart can be
made small on any prescribed positive chart scale. -/
theorem exists_short_pair_shared_innerSource
    (hcover : (⋃ j, (c j).innerSource) = univ)
    (t : ι → ℝ) (ht : ∀ j, 0 < t j) (i : ι) :
    ∃ δ > 0, ∀ x y : (c i).coordinateClosure, dist x y ≤ δ →
      ∃ j, (c i).coordinates.symm x ∈ (c j).innerSource ∧
        (c i).coordinates.symm y ∈ (c j).innerSource ∧
        dist ((c j).coordinates ((c i).coordinates.symm x))
          ((c j).coordinates ((c i).coordinates.symm y)) ≤ t j := by
  let K := (c i).coordinateClosure
  let loc (x : K) := (c i).coordinates.symm x
  let E := EuclideanSpace ℝ (Fin 2)
  let U (j : ι) : Set K := loc ⁻¹' (c j).innerSource
  let coord (j : ι) (x : K) : E := (c j).coordinates (loc x)
  let W (z : K × ι) : Set K := U z.2 ∩ coord z.2 ⁻¹' ball (coord z.2 z.1) (t z.2 / 2)
  have hloc : Continuous loc :=
    continuousOn_iff_continuous_domRestrict.mp (c i).continuousOn_coordinateClosure_inverse
  have hopenU (j : ι) : IsOpen (U j) := (c j).isOpen_innerSource.preimage hloc
  have hcoord (j : ι) : ContinuousOn (coord j) (U j) := by
    have hC : ContinuousOn ((c j).coordinates : M → E) (c j).coordinates.source :=
      (c j).chart.continuousOn_extend
    refine hC.comp hloc.continuousOn ?_
    intro x hx
    have hx' : loc x ∈ (c j).chart.source :=
      (c j).source_subset ((c j).innerSource_subset_source hx)
    simpa only [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_source] using hx'
  have hopen (z : K × ι) : IsOpen (W z) :=
    (hcoord z.2).isOpen_inter_preimage (hopenU z.2) isOpen_ball
  have hcov : (univ : Set K) ⊆ ⋃ z, W z := by
    intro x _
    have hx : loc x ∈ ⋃ j, (c j).innerSource := hcover.symm ▸ mem_univ _
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    have hw : x ∈ W (x,j) := by
      change x ∈ U j ∩ coord j ⁻¹' ball (coord j x) (t j / 2)
      exact ⟨show x ∈ U j from hj, show coord j x ∈ ball (coord j x) (t j / 2) from
        mem_ball_self (half_pos (ht j))⟩
    exact mem_iUnion_of_mem (x,j) hw
  let : CompactSpace K := isCompact_iff_compactSpace.mp (c i).isCompact_coordinateClosure
  obtain ⟨δ, hδ, hδ'⟩ := lebesgue_number_lemma_of_metric
    (s := (univ : Set K)) (c := W) isCompact_univ hopen hcov
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro x y hxy
  obtain ⟨z, hz⟩ := hδ' x (mem_univ _)
  have hxW : x ∈ W z := hz (mem_ball_self hδ)
  have hyW : y ∈ W z := hz (mem_ball.mpr ((dist_comm y x ▸ hxy).trans_lt (half_lt_self hδ)))
  have hx' : dist (coord z.2 x) (coord z.2 z.1) < t z.2 / 2 := mem_ball.mp hxW.2
  have hy' : dist (coord z.2 y) (coord z.2 z.1) < t z.2 / 2 := mem_ball.mp hyW.2
  refine ⟨z.2, hxW.1, hyW.1, ?_⟩
  exact (dist_triangle_right (coord z.2 x) (coord z.2 y) (coord z.2 z.1)).trans (by linarith)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_short_pair_shared_innerSource
