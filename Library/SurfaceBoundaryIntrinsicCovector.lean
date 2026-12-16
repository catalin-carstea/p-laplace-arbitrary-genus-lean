import SurfaceBoundaryRegularityGluing
import SurfaceDifferentials

noncomputable section

open Set Filter Function TauCeti
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]

set_option maxHeartbeats 3500000 in
/-- On a chosen face patch, the ordinary covector of the Euclidean extension
is the intrinsic chart covector of any agreeing manifold function. -/
theorem surfaceChartCovector_eq_boundaryExtension
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {Q : Set ChartPlane} (hQ : IsOpen Q) {v : ChartPlane → ℝ} (hv : ContDiffOn ℝ 1 v Q)
    {f : M → ℝ} (hEq : EqOn f (v ∘ c.coordinates) (c.source ∩ c.coordinates ⁻¹' Q))
    {x : M} (hx : x ∈ c.source ∩ c.coordinates ⁻¹' Q) :
    surfaceChartCovector f c (c.coordinates x) = chartDifferential v (c.coordinates x) := by
  let I := 𝓡∂ 2
  let W := c.source ∩ c.coordinates ⁻¹' Q
  let w := c.chart x
  have hxChart := c.source_subset hx.1
  have hw : w ∈ c.chart.target := c.chart.map_source hxChart
  have hleft : c.chart.symm w = x := c.chart.left_inv hxChart
  have hcod : c.coordinates x = I w := rfl
  have hcoordCont : ContinuousOn c.coordinates c.source :=
    c.chart.continuousOn_extend.mono (fun _ hy => by
      simpa only [OpenPartialHomeomorph.extend_source] using c.source_subset hy)
  have hW : IsOpen W := hcoordCont.isOpen_inter_preimage c.isOpen_source hQ
  have hvAt : ContDiffAt ℝ 1 v (c.coordinates x) := (hv _ hx.2).contDiffAt (hQ.mem_nhds hx.2)
  have hchart : ContMDiffAt I 𝓘(ℝ, ChartPlane) 1 c.coordinates x :=
    c.chart.contMDiffAt_extend (IsManifold.subset_maximalAtlas hc) hxChart
  have hfAt : ContMDiffAt I 𝓘(ℝ, ℝ) 1 f x :=
    (hvAt.contMDiffAt.comp x hchart).congr_of_eventuallyEq (Filter.mem_of_superset (hW.mem_nhds hx) fun _ hy => hEq hy)
  have hQInv : MDifferentiableAt I I c.chart.symm w :=
    (mdifferentiable_of_mem_atlas (I := I) hc).symm.mdifferentiableAt hw
  have hchain := mfderiv_comp w
    (show MDifferentiableAt I 𝓘(ℝ, ℝ) f (c.chart.symm w) by
      rw [hleft]
      exact hfAt.mdifferentiableAt one_ne_zero) hQInv
  have hInvCont : ContinuousAt c.chart.symm w :=
    (c.chart.continuousOn_symm w hw).continuousAt (c.chart.open_target.mem_nhds hw)
  have he : (f ∘ c.chart.symm) =ᶠ[𝓝 w] (v ∘ I) := by
    have hx' : c.chart.symm w ∈ W := hleft.symm ▸ hx
    filter_upwards [hInvCont.preimage_mem_nhds (hW.mem_nhds hx'), c.chart.open_target.mem_nhds hw]
      with y hy hyt
    change f (c.chart.symm y) = v (I y)
    rw [hEq hy]
    change v (I (c.chart (c.chart.symm y))) = _
    rw [c.chart.right_inv hyt]
  have hI : MDifferentiableAt I 𝓘(ℝ, ChartPlane) I w :=
    (I.contMDiff (n := ∞) w).mdifferentiableAt (by simp)
  have hV := mfderiv_comp w
    (show MDifferentiableAt 𝓘(ℝ, ChartPlane) 𝓘(ℝ, ℝ) v (I w) by
      rw [← hcod]
      exact (hvAt.differentiableAt one_ne_zero).mdifferentiableAt) hI
  rw [mfderiv_eq_fderiv, mfderiv_surfaceModel] at hV
  change mfderiv I 𝓘(ℝ, ℝ) (v ∘ I) w =
    (fderiv ℝ v (I w)).comp (ContinuousLinearMap.id ℝ SurfacePlane) at hV
  rw [ContinuousLinearMap.comp_id] at hV
  funext k
  let t := EuclideanSpace.basisFun (Fin 2) ℝ k
  change surfaceChartDifferential f c (c.coordinates x) t = fderiv ℝ v (c.coordinates x) t
  rw [hcod]
  have hL : (surfaceChartDifferential f c (I w) t : ℝ) =
      (mfderiv I 𝓘(ℝ, ℝ) (f ∘ c.chart.symm) w t : ℝ) := by
    rw [hchain]
    unfold surfaceChartDifferential
    rw [I.left_inv]
    rfl
  have hM : (mfderiv I 𝓘(ℝ, ℝ) (f ∘ c.chart.symm) w t : ℝ) =
      (mfderiv I 𝓘(ℝ, ℝ) (v ∘ I) w t : ℝ) :=
    DFunLike.congr_fun (he.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ))) t
  have hR : (mfderiv I 𝓘(ℝ, ℝ) (v ∘ I) w t : ℝ) = fderiv ℝ v (I w) t :=
    DFunLike.congr_fun hV t
  exact hL.trans (hM.trans hR)

/-- Noncriticality of the chosen boundary extension is precisely
nonvanishing of the same manifold derivative. -/
theorem boundaryExtension_covector_eq_zero_iff
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {Q : Set ChartPlane} (hQ : IsOpen Q) {v : ChartPlane → ℝ} (hv : ContDiffOn ℝ 1 v Q)
    {f : M → ℝ} (hEq : EqOn f (v ∘ c.coordinates) (c.source ∩ c.coordinates ⁻¹' Q))
    {x : M} (hx : x ∈ c.source ∩ c.coordinates ⁻¹' Q) :
    chartDifferential v (c.coordinates x) = 0 ↔ mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f x = 0 := by
  let I := 𝓡∂ 2
  let w := c.chart x
  let D := mfderiv I 𝓘(ℝ, ℝ) f x
  let C := intrinsicInverseChartDeriv c w
  have hxChart := c.source_subset hx.1
  have hw : w ∈ c.chart.target := c.chart.map_source hxChart
  have hC : Surjective C :=
    (mdifferentiable_of_mem_atlas (I := I) hc).symm.mfderiv_surjective hw
  have hCov : chartDifferential v (c.coordinates x) = fun k =>
      D (C (EuclideanSpace.basisFun (Fin 2) ℝ k)) := by
    rw [← surfaceChartCovector_eq_boundaryExtension c hc hQ hv hEq hx]
    funext k
    change (mfderiv I 𝓘(ℝ, ℝ) f (c.chart.symm (I.symm (I w)))).comp
      (intrinsicInverseChartDeriv c (I.symm (I w))) (EuclideanSpace.basisFun (Fin 2) ℝ k) = _
    rw [I.left_inv, c.chart.left_inv hxChart]
    rfl
  change _ ↔ D = 0
  rw [hCov]
  constructor
  · intro h
    have hLin : (D.comp C).toLinearMap = (0 : ChartPlane →ₗ[ℝ] ℝ) := by
      apply (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext
      intro k
      exact congrFun h k
    ext t
    obtain ⟨y, rfl⟩ := hC t
    exact LinearMap.congr_fun hLin y
  · intro h
    rw [h]
    rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceChartCovector_eq_boundaryExtension

#print axioms PLaplaceGenus.boundaryExtension_covector_eq_zero_iff
