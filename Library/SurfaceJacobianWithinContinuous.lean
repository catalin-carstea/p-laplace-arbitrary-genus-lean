import SurfaceTransitionWithinPos

/-!
# Continuity of the one-sided chart Jacobian

The one-sided chart Jacobian of a smooth diffeomorphism is continuous at every point of
the chart overlap, boundary points included.
-/

open Set Filter Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Topology

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

theorem continuousAt_surfaceMapJacobianWithin
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) {i j : ι} {x : M}
    (hxc : x ∈ (c i).chart.source) (hΦxc : Φ x ∈ (c j).chart.source) :
    ContinuousAt (fun y => surfaceMapJacobianWithin c Φ i j y) x := by
  let F := (c j).coordinates ∘ Φ ∘ (c i).coordinates.symm
  set z := (c i).coordinates x with hz
  have hzr : z ∈ range (𝓡∂ 2) := mem_range_self _
  have hF : ContDiffWithinAt ℝ ∞ F (range (𝓡∂ 2)) z :=
    ((contMDiffAt_iff_chartReading (hc i) (hc j) hxc hΦxc).1 (Φ.contMDiff x)).2
  have hJ : ContinuousWithinAt (fun w => euclideanJacobian (fderivWithin ℝ F (range (𝓡∂ 2)) w))
      (range (𝓡∂ 2)) z :=
    continuous_euclideanJacobian.continuousAt.comp_continuousWithinAt
      ((hF.fderivWithin_right (m := 0) (𝓡∂ 2).uniqueDiffOn (by simp) hzr).continuousWithinAt)
  have hco : ContinuousAt (c i).coordinates x := (c i).chart.continuousAt_extend hxc
  rw [← continuousWithinAt_univ]
  exact ContinuousWithinAt.comp
    (g := fun w => euclideanJacobian (fderivWithin ℝ F (range (𝓡∂ 2)) w))
    (f := ((c i).coordinates : M → EuclideanSpace ℝ (Fin 2))) (t := range (𝓡∂ 2))
    hJ hco.continuousWithinAt (fun y _ => mem_range_self _)

theorem continuousAt_surfaceMapJacobianWithin_det
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) {i j : ι} {x : M}
    (hxc : x ∈ (c i).chart.source) (hΦxc : Φ x ∈ (c j).chart.source) :
    ContinuousAt (fun y => (surfaceMapJacobianWithin c Φ i j y).det) x :=
  (continuous_id.matrix_det.continuousAt).comp
    (continuousAt_surfaceMapJacobianWithin hc Φ hxc hΦxc)

end PLaplaceGenus

#print axioms PLaplaceGenus.continuousAt_surfaceMapJacobianWithin
#print axioms PLaplaceGenus.continuousAt_surfaceMapJacobianWithin_det
