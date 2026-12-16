import SurfaceSmoothSections
import SurfaceDifferentials

open Function MeasureTheory Set TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Gradient

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

set_option backward.isDefEq.respectTransparency false in
theorem fderiv_coordinateWeight_eq_surfaceChartDifferential
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    {q : SurfacePlane} (hq : q ∈ c.domain) :
    fderiv ℝ (f ∘ c.coordinates.symm) q = surfaceChartDifferential f c q := by
  change q ∈ (c.domain : Set SurfacePlane) at hq
  rw [← c.coordinates_image_source_interior hc] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  have hsrc := c.source_subset hx.1
  have hxd := mdifferentiableAt_surfaceInverseChart c hc hsrc hx.2
  have hxs : x ∈ c.coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using hsrc
  have hfd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) f
      (c.coordinates.symm (c.coordinates x)) := (hf _).mdifferentiableAt (by decide)
  have hchain := mfderiv_comp (c.coordinates x) hfd hxd
  rw [mfderiv_eq_fderiv, c.coordinates.left_inv hxs] at hchain
  change fderiv ℝ (f ∘ c.coordinates.symm) (c.coordinates x) = _ at hchain
  rw [hchain]
  unfold surfaceChartDifferential
  change _ = (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f
      (c.chart.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (c.chart x))))).comp
        (intrinsicInverseChartDeriv c ((𝓡∂ 2).symm ((𝓡∂ 2) (c.chart x))))
  rw [(𝓡∂ 2).left_inv, c.chart.left_inv hsrc,
    intrinsicInverseChartDeriv_eq_extended c hc hsrc hx.2]

theorem ofLp_gradient_coordinateWeight_eq_surfaceChartCovector
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    {q : SurfacePlane} (hq : q ∈ c.domain) :
    WithLp.ofLp (∇ (f ∘ c.coordinates.symm) q) = surfaceChartCovector f c q := by
  funext i
  change _ = surfaceChartDifferential f c q (EuclideanSpace.basisFun (Fin 2) ℝ i)
  rw [← EuclideanSpace.inner_basisFun_real, ← c.fderiv_coordinateWeight_eq_surfaceChartDifferential hc hf hq]
  change ((InnerProductSpace.toDual ℝ SurfacePlane) _)
    (EuclideanSpace.basisFun (Fin 2) ℝ i) = _
  simp [gradient]

set_option maxHeartbeats 1400000 in
theorem gradient_smoothAtlasSection_ae
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (u : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop)
    (hu : ∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
        f ∘ (c i).coordinates.symm) :
    ∀ i, ∀ᵐ q ∂volume.restrict ((c i).domain : Set ChartPlane),
      WithLp.ofLp (W1p.gradient (u.1 i) q) = surfaceChartCovector f (c i) q := by
  intro i
  let d := c i
  let := SobolevChartFamily.isFiniteMeasure_restrict_chart d.bounded_domain
  let φ := f ∘ d.coordinates.symm
  let one : W1p volume d.domain p := W1p.const 1
  obtain ⟨hφ, B, hB, hbound⟩ := d.coordinateWeight_contDiffOn_bounds (hc i) hf
  let hφB (q : ChartPlane) (hq : q ∈ d.domain) := (hbound q hq).1
  let hgradB (q : ChartPlane) (hq : q ∈ d.domain) := (hbound q hq).2
  let v := W1p.contDiffOnSMul φ hφ hB hφB hgradB one
  have hone : W1p.value one =ᵐ[volume.restrict (d.domain : Set ChartPlane)] fun _ => 1 := by
    change W1p.value (W1p.const 1) =ᵐ[_] fun _ => 1
    rw [W1p.value_const]
    exact Lp.coeFn_const _ _ _
  have hv : W1p.value v =ᵐ[volume.restrict (d.domain : Set ChartPlane)] φ := by
    filter_upwards [W1p.value_contDiffOnSMul_ae hφ hB hφB hgradB one, hone] with q hq h1
    rw [hq, h1, smul_eq_mul, mul_one]
  have huv : u.1 i = v := W1p.ext_value (Lp.ext ((hu i).trans hv.symm))
  have hzero : (W1p.gradient one : ChartPlane → ChartPlane) =ᵐ[volume.restrict (d.domain : Set ChartPlane)]
      fun _ => 0 := by
    change W1p.gradient (W1p.const 1) =ᵐ[_] fun _ => 0
    rw [W1p.gradient_const]
    exact Lp.coeFn_zero _ _ _
  change ∀ᵐ q ∂volume.restrict (d.domain : Set ChartPlane),
    WithLp.ofLp (W1p.gradient (u.1 i) q) = surfaceChartCovector f d q
  rw [huv]
  filter_upwards [W1p.gradient_contDiffOnSMul_ae hφ hB hφB hgradB one, hone, hzero,
    ae_restrict_mem (μ := (volume : Measure ChartPlane)) d.domain.isOpen.measurableSet] with q hq h1 h0 hdom
  change W1p.gradient v q = _ at hq
  change WithLp.ofLp (W1p.gradient v q) = _
  rw [hq, h1, h0, smul_zero, zero_add, one_smul]
  exact d.ofLp_gradient_coordinateWeight_eq_surfaceChartCovector (hc i) hf hdom

#print axioms gradient_smoothAtlasSection_ae

end PLaplaceGenus.RelativelyCompactSurfaceChart
