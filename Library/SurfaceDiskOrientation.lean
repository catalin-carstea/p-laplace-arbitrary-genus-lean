import SurfaceAngularDisks
noncomputable section
open Set Filter Metric TauCeti
open scoped Manifold Topology ContDiff
namespace PLaplaceGenus
variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

omit [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem InteriorCoordinateDisk.isPreconnected_openDisk {x : M} (d : InteriorCoordinateDisk x) :
    IsPreconnected d.openDisk := by
  apply (convex_ball _ _).isPreconnected.image
  exact d.chart.continuousOn_extend_symm.mono (ball_subset_closedBall.trans d.ball_target)

omit [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem InteriorCoordinateDisk.signAt_eq_center {x : M} (d : InteriorCoordinateDisk x)
    (hd : d.chart = chartAt (EuclideanHalfSpace 2) x)
    (l : Manifold.OrientationLift (𝓡∂ 2) M (Fin 2)) {y : M} (hy : y ∈ d.openDisk) :
    l.signAt x y = l.signAt x x := by
  apply d.isPreconnected_openDisk.constant
    ((l.continuousOn_signAt x).mono ?_) hy d.center_mem_openDisk
  simpa only [hd] using d.openDisk_subset_chartSource

-- The actual lift sign of a disk-supported form is the center sign.
omit [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem InteriorCoordinateDisk.chartIntegral_eq_center_sign {x : M}
    (d : InteriorCoordinateDisk x) (hd : d.chart = chartAt (EuclideanHalfSpace 2) x)
    (l : Manifold.OrientationLift (𝓡∂ 2) M (Fin 2))
    (β : RoughForm (𝓡∂ 2) M ℝ 2)
    (hβ : _root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ) β ⊆ d.openDisk) :
    l.chartIntegral β x =
      (_root_.Orientation.signBasis l.modelOrientation
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : ℝ) *
      (l.signAt x x : ℝ) * ∫ y, β.signedInChartAt
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis x (fun _ => 1) y := by
  rw [l.chartIntegral_eq_const_mul_unsigned β (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    x (l.signAt x x) (fun y hy => d.signAt_eq_center hd l (hβ hy))]
  rw [(EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume]

#print axioms InteriorCoordinateDisk.chartIntegral_eq_center_sign
#print axioms InteriorCoordinateDisk.signAt_eq_center
end PLaplaceGenus
