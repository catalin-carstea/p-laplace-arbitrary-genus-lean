import SurfaceDevelopingChartLaplacian

noncomputable section

open Filter Set Function
open scoped ContDiff Manifold Topology BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "SB" => (𝓡∂ 2)
local notation "SR" => (𝓘(ℝ, ℝ))

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SB ∞ M]

/-- The intrinsic coframe Laplacian takes the ordinary iterated chart
derivatives of any verified smooth interior representative. -/
theorem surfaceDevelopingLaplacian_eq_chart
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (κ : M → E) (hκ : ContMDiff SB 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv SB 𝓘(ℝ, E) κ x))
    {f : M → ℝ} (hf : ContMDiffOn SB SR ∞ f ((SB).interior M))
    (j : ι) {u : E → ℝ} (hu : EqOn (f ∘ (c j).coordinates.symm) u (c j).domain)
    {q : E} (hq : q ∈ (c j).domain) :
    surfaceDevelopingLaplacian κ f ((c j).coordinates.symm q) =
      ∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ u y
        (surfaceDevelopingDualChartVector κ (c j) i y)) q (surfaceDevelopingDualChartVector κ (c j) i q) := by
  let C := c j
  let D := surfaceDevelopingDualDerivative κ
  let B := surfaceDevelopingDualChartVector κ C
  have hO : IsOpen ((SB).interior M) := (SB).isOpen_interior (n := ∞) (by simp)
  have hDf (i : Fin 2) : ContMDiffOn SB SR ∞ (D i f) ((SB).interior M) :=
    contMDiffOn_surfaceDevelopingDualDerivative c hc hcover κ hκ hImm hO Subset.rfl hf i
  have hLoc (i : Fin 2) : (D i f ∘ C.coordinates.symm) =ᶠ[𝓝 q]
      fun y => fderiv ℝ u y (B i y) := by
    filter_upwards [C.domain.isOpen.mem_nhds hq] with y hy
    have he : (f ∘ C.coordinates.symm) =ᶠ[𝓝 y] u :=
      mem_of_superset (C.domain.isOpen.mem_nhds hy) fun _ hz => hu hz
    exact (surfaceDevelopingDualDerivative_read_fderiv_of_contMDiffOn_interior κ hκ hImm C
      (hc j) hf hy i).trans (congrArg (fun L : E →L[ℝ] ℝ => L (B i y)) he.fderiv_eq)
  have h₂ (i : Fin 2) :
      D i (D i f) (C.coordinates.symm q) = fderiv ℝ (fun y => fderiv ℝ u y (B i y)) q (B i q) := by
    change surfaceDevelopingDualDerivative κ i (D i f) (C.coordinates.symm q) = _
    rw [surfaceDevelopingDualDerivative_read_fderiv_of_contMDiffOn_interior κ hκ hImm C
      (hc j) (hDf i) hq i, (hLoc i).fderiv_eq]
  change D 0 (D 0 f) (C.coordinates.symm q) + D 1 (D 1 f) (C.coordinates.symm q) = _
  rw [h₂ 0, h₂ 1, Fin.sum_univ_two]

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDevelopingLaplacian_eq_chart
