import SurfaceFlatInducedMetric

noncomputable section

set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

open Function Set Matrix
open scoped ContDiff Manifold Matrix

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Injectivity of the manifold derivative, including at boundary points, gives
the full rank of the developing Jacobian on each closed chart core. -/
theorem surfaceDevelopingJacobian_det_ne_zero_of_injective_mfderiv
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {q : E} (hq : q ∈ c.coordinateClosure) :
    (surfaceDevelopingJacobian κ c q).det ≠ 0 := by
  let y := (𝓡∂ 2).symm q
  let x := c.chart.symm y
  let D : E →L[ℝ] E := (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x).comp (intrinsicInverseChartDeriv c y)
  have hyt : y ∈ c.chart.target := by
    obtain ⟨z, hz, rfl⟩ := hq
    have hz' := c.compact_closure_source.2 hz
    have ht := c.coordinates.map_source (show z ∈ c.coordinates.source by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using hz')
    exact ((c.chart.extend_target (I := 𝓡∂ 2)) ▸ ht).1
  have hs : Surjective (intrinsicInverseChartDeriv c y) :=
    (mdifferentiable_of_mem_atlas (I := 𝓡∂ 2) hc).symm.mfderiv_surjective hyt
  have hinj : Injective (intrinsicInverseChartDeriv c y) :=
    LinearMap.injective_iff_surjective.2 hs
  have hD : Injective D := (hImm x).comp hinj
  have heq : surfaceDevelopingJacobian κ c q = euclideanJacobian D := by
    ext i j
    let π : E →L[ℝ] ℝ := EuclideanSpace.proj i
    have hderiv := mfderiv_comp x π.differentiableAt.mdifferentiableAt ((hκ x).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, π.fderiv] at hderiv
    change surfaceChartDifferential (π ∘ κ) c q (e j) = euclideanJacobian D i j
    unfold surfaceChartDifferential
    change (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (π ∘ κ) x).comp (intrinsicInverseChartDeriv c y) (e j) = _
    rw [hderiv, euclideanJacobian, LinearMap.toMatrix_apply]
    rfl
  rw [heq]
  intro hzero
  have hzero' : D.toLinearMap.det = 0 := by simpa [euclideanJacobian] using hzero
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hzero') (LinearMap.ker_eq_bot.mpr hD)

/-- The pullback metric of a smooth immersion in the selected atlas. -/
def surfaceMetricInCharts_of_injectiveMfderiv
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
    (G₀ : Mat₂) (hG₀ : G₀.PosDef) : SurfaceMetricInCharts c :=
  surfaceMetricInCharts_of_flatImmersion c hc horient κ hκ G₀ hG₀
    (fun i q => surfaceDevelopingJacobian_det_ne_zero_of_injective_mfderiv κ hκ hImm (c i) (hc i) q.2)

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDevelopingJacobian_det_ne_zero_of_injective_mfderiv
