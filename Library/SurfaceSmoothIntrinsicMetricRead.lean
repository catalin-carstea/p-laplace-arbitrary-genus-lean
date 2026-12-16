import SurfaceIntrinsicMetric

noncomputable section

open Set Bundle Matrix
open scoped ContDiff Manifold Bundle Matrix.Norms.Elementwise RealInnerProductSpace

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

set_option backward.isDefEq.respectTransparency false in
/-- A constant model-space vector is a smooth section of the half-plane
tangent bundle, including at the boundary. -/
theorem contMDiff_tangent_halfSpace_const (w : SurfacePlane) :
    ContMDiff HS (HS).tangent ∞
      (fun x : H => TotalSpace.mk' SurfacePlane x (E := TangentSpace HS) w) := by
  intro x
  change ContMDiffAt HS ((HS).prod 𝓘(ℝ, SurfacePlane)) ∞
    (fun y : H => TotalSpace.mk' SurfacePlane y (E := TangentSpace HS)
      (show TangentSpace HS y from w)) x
  rw [contMDiffAt_section_iff]
  simpa only [trivializationAt_model_space_apply] using
    (contMDiffAt_const (I := HS) (I' := 𝓘(ℝ, SurfacePlane)) (c := w) (x := x))

/-- The actual smooth intrinsic metric has a smooth Euclidean chart read
on the entire extended chart target, up to the flat face. -/
theorem contDiffOn_intrinsicChartPlaneMetric_of_smooth
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _))
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas H M) :
    ContDiffOn ℝ ∞ (intrinsicChartPlaneMetric g.toContinuousRiemannianMetric c)
      c.coordinates.target := by
  let : RiemannianBundle (TangentSpace HS : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hvec (w : SurfacePlane) (y : H) (hy : y ∈ c.chart.target) :
      ContMDiffAt HS (HS).tangent ∞
        (fun z : H => TotalSpace.mk' SurfacePlane (c.chart.symm z)
          (intrinsicInverseChartDeriv c z w)) y := by
    have hcAt := ((contMDiffOn_symm_of_mem_maximalAtlas (I := HS) (n := ∞)
      (IsManifold.subset_maximalAtlas hc)) y hy).contMDiffAt (c.chart.open_target.mem_nhds hy)
    exact (hcAt.contMDiffAt_tangentMap (m := ∞) (by simp)).comp y
      ((contMDiff_tangent_halfSpace_const w).contMDiffAt)
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hChart : ContMDiffOn HS 𝓘(ℝ, ℝ) ∞ (fun y => intrinsicChartMetric
      g.toContinuousRiemannianMetric c y i j) c.chart.target := by
    intro y hy
    exact ((hvec (b i) y hy).inner_bundle (hvec (b j) y hy)).contMDiffWithinAt
  have ht : MapsTo (HS).symm c.coordinates.target c.chart.target := fun _ hy =>
    ((c.chart.extend_target (I := HS)) ▸ hy).1
  exact (hChart.comp ((HS).contMDiffOn_symm.mono
    (c.chart.extend_target_subset_range (I := HS))) ht).contDiffOn

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_intrinsicChartPlaneMetric_of_smooth
