import SurfaceGlobalBoundaryLift
import SurfaceDirichlet
import SurfaceChartAnchor

open Function MeasureTheory Set TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal BigOperators

namespace PLaplaceGenus

namespace RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem window_le_volume (c : RelativelyCompactSurfaceChart M) :
    (volume : Measure ℝ).restrict c.innerBoundaryWindow ≤ (1 : ℝ≥0∞) • volume := by
  simpa only [one_smul] using Measure.restrict_le_self

/-- The ordinary Lp value of the canonical chart trace restricted to
the inner boundary window. -/
noncomputable def chartTraceWindowL (c : RelativelyCompactSurfaceChart M)
    (hp : 1 < p) (hpTop : p ≠ ⊤) :
    W1p volume c.domain p →L[ℝ] Lp ℝ p ((volume : Measure ℝ).restrict c.innerBoundaryWindow) :=
  (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (window_le_volume c)).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp ((fractionalTraceGraph p).subtypeL.comp
      (c.chartFractionalTraceL hp hpTop)))

theorem coe_chartTraceWindowL_ae (c : RelativelyCompactSurfaceChart M)
    (hp : 1 < p) (hpTop : p ≠ ⊤) (u : W1p volume c.domain p) :
    (c.chartTraceWindowL hp hpTop u : ℝ → ℝ) =ᵐ[volume.restrict c.innerBoundaryWindow]
      (c.chartFractionalTraceL hp hpTop u).1.1 :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top (window_le_volume c)
    (c.chartFractionalTraceL hp hpTop u).1.1

end RelativelyCompactSurfaceChart

open RelativelyCompactSurfaceChart

private theorem existsUnique_min_on_fiber_of_kernel
    {E X : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup X] [Module ℝ X]
    (T : E →ₗ[ℝ] X) (lift : E) (energy : E → ℝ)
    (hmin : ∃! z : T.ker, ∀ w : T.ker, energy (lift + z.1) ≤ energy (lift + w.1)) :
    ∃! u, T u = T lift ∧ ∀ v, T v = T lift → energy u ≤ energy v := by
  obtain ⟨z, hz, hunique⟩ := hmin
  have hFiber (w : T.ker) : T (lift + w.1) = T lift := by
    rw [map_add, show T w.1 = 0 from w.2, add_zero]
  have hDiff (v : E) (hv : T v = T lift) : v - lift ∈ T.ker := by
    change T (v - lift) = 0
    rw [map_sub, hv, sub_self]
  have htranslate (v : E) : lift + (v - lift) = v := by
    rw [add_comm lift, sub_add_cancel]
  refine ⟨lift + z.1, ⟨hFiber z, ?_⟩, ?_⟩
  · intro v hv
    exact (hz ⟨v - lift, hDiff v hv⟩).trans_eq (congrArg energy (htranslate v))
  · intro v hv
    let w : T.ker := ⟨v - lift, hDiff v hv.1⟩
    have hw : ∀ q : T.ker, energy (lift + w.1) ≤ energy (lift + q.1) := by
      change ∀ q : T.ker, energy (lift + (v - lift)) ≤ energy (lift + q.1)
      rw [htranslate v]
      exact fun q => hv.2 (lift + q.1) (hFiber q)
    exact (htranslate v).symm.trans (congrArg (fun q : T.ker => lift + q.1) (hunique w hw))

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The partition energy has a unique minimizer in each fiber of the
canonical surface trace, when the atlas retains a chart centered on the boundary. -/
theorem existsUnique_surfaceEnergy_traceFiber
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (f : BoundaryTraceSpace (p := p) c hc) :
    let a := toSobolevChartFamily c hc horient
    let T := surfaceBoundaryTraceL c hc horient hp hpTop
    ∃ ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ, ρ.IsSubordinate (fun i => (c i).source) ∧
      let E (u : a.compatibleSubmodule hpTop) := ∑ i, ∫ x in (a.domain i : Set ChartPlane),
        (ρ i ((c i).coordinates.symm x) * σ ((c i).coordinates.symm x)) *
          SobolevChartFamily.chartEnergyDensity (g.coeff i) (u.1 i) x
      ∃! u, T u = f ∧ ∀ v, T v = f → E u ≤ E v := by
  let a := toSobolevChartFamily c hc horient
  let T := surfaceBoundaryTraceL c hc horient hp hpTop
  let Z := T.ker
  let boundary := (c root).chartTraceWindowL hp hpTop
  have hconst : letI := SobolevChartFamily.isFiniteMeasure_restrict_chart (c root).bounded_domain
      boundary (W1p.const 1) ≠ 0 := by
    let := SobolevChartFamily.isFiniteMeasure_restrict_chart (c root).bounded_domain
    apply (c root).innerBoundaryWindow_lp_ne_zero_of_ae_eq_one hroot
    exact ((c root).coe_chartTraceWindowL_ae hp hpTop (W1p.const 1)).trans
      ((c root).chartFractionalTraceL_const_ae hp hpTop)

  have houter : (⋃ i, (c i).source) = univ :=
    Subset.antisymm (subset_univ _) (hinner ▸ iUnion_mono fun i => (c i).innerSource_subset_source)
  have hZtrace (z : Z) : boundary (z.1.1 root) = 0 := by
    have hTz : T z.1 = 0 := z.2
    have hb := coe_surfaceBoundaryTraceL_ae c hc horient hp hpTop z.1 root
    change (boundaryTraceCoordinatesL (p := p) c hc (T z.1) root : ℝ → ℝ) =ᵐ[_] _ at hb
    rw [hTz, map_zero, Pi.zero_apply] at hb
    apply Lp.ext
    exact ((c root).coe_chartTraceWindowL_ae hp hpTop (z.1.1 root)).trans hb.symm
  obtain ⟨R, hR⟩ := exists_surfaceBoundaryTrace_rightInverseL c hc horient hp hpTop hinner
  let lift := R f
  have hTf : T lift = f := hR f
  obtain ⟨ρ, hρ, hmin⟩ :=
    existsUnique_surfaceChartEnergy_minimizer hp hpTop c hc horient houter g σ hσ hσpos
      root boundary hconst Z T.isClosed_ker hZtrace lift
  let E (u : a.compatibleSubmodule hpTop) := ∑ i, ∫ x in (a.domain i : Set ChartPlane),
    (ρ i ((c i).coordinates.symm x) * σ ((c i).coordinates.symm x)) *
      SobolevChartFamily.chartEnergyDensity (g.coeff i) (u.1 i) x
  have hmin' := existsUnique_min_on_fiber_of_kernel T.toLinearMap lift E hmin
  change ∃! u, T u = T lift ∧ ∀ v, T v = T lift → E u ≤ E v at hmin'
  rw [hTf] at hmin'
  exact ⟨ρ, hρ, hmin'⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.existsUnique_surfaceEnergy_traceFiber
