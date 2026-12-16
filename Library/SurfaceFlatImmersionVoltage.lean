import FlatImmersionAffine
import SurfaceStrongWeakResidual
import SurfaceSmoothGradients
import SurfaceSmoothTraceValues
import ConductivityCritical

open Filter Function MeasureTheory Set Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

omit [T2Space M] [Fintype ι] in
private theorem contDiffOn_developingMap (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) {F : M → ChartPlane}
    (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ChartPlane) ∞ F) :
    ContDiffOn ℝ 2 (F ∘ c.coordinates.symm) c.domain := by
  have htarget : (c.domain : Set ChartPlane) ⊆ c.coordinates.target := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := (c.coordinates_image_source_interior hc ▸ hq)
    apply c.coordinates.map_source
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using c.source_subset hx.1
  have hf : ContDiffOn ℝ ∞ (F ∘ c.coordinates.symm) c.coordinates.target := by
    intro q hq
    have hsrc : c.coordinates.symm q ∈ c.chart.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using c.coordinates.map_target hq
    have h := (contMDiffWithinAt_iff_source_of_mem_maximalAtlas (s := univ)
      (IsManifold.subset_maximalAtlas hc) hsrc).1
        (hF (c.coordinates.symm q)).contMDiffWithinAt
    rw [contMDiffWithinAt_iff_contDiffWithinAt] at h
    simp only [preimage_univ, univ_inter, coordinates, c.coordinates.right_inv hq] at h
    exact h.mono (c.chart.extend_target_subset_range (I := 𝓡∂ 2))
  exact (hf.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) from
    WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).mono htarget

set_option maxHeartbeats 4400000 in
set_option synthInstance.maxHeartbeats 175000 in
omit [Fintype ι] in
/-- The affine voltage in developing coordinates has constant nonzero
length on every closed core and solves the strong equation on every open core. -/
theorem surfaceAffineVoltage_flatStrongData
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {p : ℝ} (hpR : 1 < p)
    (F : M → ChartPlane) (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ChartPlane) ∞ F)
    (G : Mat₂) (hG : G.PosDef) (b : Covector) (hb : b ≠ 0)
    (g : SurfaceMetricInCharts c)
    (hdet : ∀ i q, q ∈ (c i).domain →
      0 < (euclideanJacobian (fderiv ℝ (F ∘ (c i).coordinates.symm) q)).det)
    (hg : ∀ i q, q ∈ (c i).domain →
      let P := euclideanJacobian (fderiv ℝ (F ∘ (c i).coordinates.symm) q)
      g.coeff i q = Pᵀ * G * P) :
    let ℓ (x : M) := innerSL ℝ (WithLp.toLp 2 b) (F x)
    let v (i : ι) := surfaceChartCovector ℓ (c i)
    let V := weightedSurfaceChartFlux c p g (fun _ => 1) v
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ℓ ∧
      (∀ i, DifferentiableOn ℝ (V i) (c i).domain) ∧
      (∀ i q, q ∈ (c i).domain → coordinateDivergence (V i) q = 0) ∧
      ∀ i q, q ∈ (c i).coordinateClosure →
        lengthSq (g.coeff i q) (v i q) = lengthSq G b ∧ 0 < lengthSq G b := by
  intro ℓ
  have hℓ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ℓ := (innerSL ℝ (WithLp.toLp 2 b)).contDiff.contMDiff.comp hF
  let φ (i : ι) := F ∘ (c i).coordinates.symm
  have hφ (i : ι) : ContDiffOn ℝ 2 (φ i) (c i).domain := contDiffOn_developingMap (c i) (hc i) hF
  let v (i : ι) := surfaceChartCovector ℓ (c i)
  have hv (i : ι) (q : ChartPlane) (hq : q ∈ (c i).domain) :
      v i q = (euclideanJacobian (fderiv ℝ (φ i) q))ᵀ *ᵥ b := by
    have h := immersionAffineVoltage_covector
      (((hφ i q hq).contDiffAt ((c i).domain.isOpen.mem_nhds hq)).differentiableAt (by norm_num)) b
    change (fun j => fderiv ℝ (ℓ ∘ (c i).coordinates.symm) q (EuclideanSpace.basisFun (Fin 2) ℝ j)) = _ at h
    rw [(c i).fderiv_coordinateWeight_eq_surfaceChartDifferential (hc i) hℓ hq] at h
    exact h
  have hflux (i : ι) : EqOn (weightedSurfaceChartFlux c p g (fun _ => 1) v i)
      (immersionAffineFlux p G b (φ i)) (c i).domain := by
    intro q hq
    unfold weightedSurfaceChartFlux immersionAffineFlux
    rw [hg i q hq, hv i q hq, one_smul]
  have hJ (i : ι) :
      DifferentiableOn ℝ (weightedSurfaceChartFlux c p g (fun _ => 1) v i) (c i).domain :=
    (differentiableOn_immersionAffineFlux hpR hG b (c i).domain.isOpen (hφ i) (hdet i)).congr (hflux i)
  have hdiv (i : ι) (q : ChartPlane) (hq : q ∈ (c i).domain) :
      coordinateDivergence (weightedSurfaceChartFlux c p g (fun _ => 1) v i) q = 0 := by
    have he : weightedSurfaceChartFlux c p g (fun _ => 1) v i =ᶠ[𝓝 q]
        immersionAffineFlux p G b (φ i) :=
      ((c i).domain.isOpen.eventually_mem hq).mono fun y hy => hflux i hy
    have hDj (j : Fin 2) :
        fderiv ℝ (fun y => weightedSurfaceChartFlux c p g (fun _ => 1) v i y j) q =
          fderiv ℝ (fun y => immersionAffineFlux p G b (φ i) y j) q :=
      (he.fun_comp (fun z : ChartPlane => z j)).fderiv_eq
    rw [coordinateDivergence_eq_sum]
    simp_rw [hDj, ← coordinateDivergence_eq_sum]
    exact coordinateDivergence_immersionAffineFlux_zero hpR hG b
      (c i).domain.isOpen (hφ i) (hdet i) hq
  refine ⟨hℓ, hJ, hdiv, ?_⟩
  intro i q hq
  have hlen : EqOn (fun y => lengthSq (g.coeff i y) (v i y))
      (fun _ => lengthSq G b) (c i).domain := by
    intro y hy
    change lengthSq (g.coeff i y) (v i y) = lengthSq G b
    rw [hg i y hy, hv i y hy]
    exact lengthSq_affine_pullback (isUnit_iff_ne_zero.mpr (hdet i y hy).ne') b
  have hcv := surfaceChartCovector_continuousOn ℓ hℓ (c i) (hc i)
  have hcont : ContinuousOn (fun y => lengthSq (g.coeff i y) (v i y)) (c i).coordinateClosure := by
    intro y hy
    exact (continuousAt_lengthSq (g.coeff i y) (g.posDef i y hy) (v i y)).comp_continuousWithinAt
      (f := fun x => (g.coeff i x, v i x)) ((g.continuousOn i y hy).prodMk (hcv y hy))
  exact ⟨hlen.of_subset_closure hcont continuousOn_const
    ((c i).domain_subset_coordinateClosure (hc i))
    ((c i).coordinateClosure_eq_closure_domain (hc i)).le hq, hG.inv.dotProduct_mulVec_pos hb⟩

variable [CompactSpace M]

set_option maxHeartbeats 5100000 in
set_option synthInstance.maxHeartbeats 190000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a flat metric induced by a developing immersion, one affine voltage
gives an exact noncritical weak solution for every exponent. The chosen
atlas records the induced metric by congruence on the chart interiors. -/
theorem exists_surfaceAffineVoltage_flatWeakSolution
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source x).det)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (F : M → ChartPlane) (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ChartPlane) ∞ F)
    (G : Mat₂) (hG : G.PosDef) (b : Covector) (hb : b ≠ 0)
    (g : SurfaceMetricInCharts c)
    (hdet : ∀ i q, q ∈ (c i).domain →
      0 < (euclideanJacobian (fderiv ℝ (F ∘ (c i).coordinates.symm) q)).det)
    (hg : ∀ i q, q ∈ (c i).domain →
      let P := euclideanJacobian (fderiv ℝ (F ∘ (c i).coordinates.symm) q)
      g.coeff i q = Pᵀ * G * P)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let ℓ (x : M) := innerSL ℝ (WithLp.toLp 2 b) (F x)
    let a := toSobolevChartFamily c hc horient
    let V := a.compatibleSubmodule (p := p) hpTop
    let T := surfaceBoundaryTraceL c hc horient hp hpTop
    let part := surfaceWeightedPartition c hc horient g (fun _ => 1) ρ hρ
    ∃ u : V,
      (∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[a.chartMeasure i] ℓ ∘ (c i).coordinates.symm) ∧
      (∀ i, ∀ᵐ y ∂volume.restrict (c i).innerBoundaryWindow,
        (boundaryTraceCoordinatesL (p := p) c hc (T u) i : ℝ → ℝ) y =
          ℓ ((c i).chart.symm (surfaceBoundaryModelPoint y))) ∧
      (∀ i q, q ∈ (c i).coordinateClosure →
        lengthSq (g.coeff i q) (surfaceChartCovector ℓ (c i) q) = lengthSq G b ∧ 0 < lengthSq G b) ∧
      ∀ w : V, T w = 0 → a.metricFluxIntegral part.metric part.weighted u.1 w.1 = 0 := by
  intro ℓ a V T part
  have hpR : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hpTop hp
  obtain ⟨hℓ, hJ, hdiv, hlen⟩ :=
    surfaceAffineVoltage_flatStrongData c hc hpR F hF G hG b hb g hdet hg
  obtain ⟨u, hu, _⟩ := existsUnique_smoothAtlasSection c hc horient hpTop hℓ
  have hgrad := gradient_smoothAtlasSection_ae c hc horient hpTop hℓ u hu
  refine ⟨u, hu, fun i => surfaceBoundaryTraceL_eq_boundary_value_of_continuous c hc horient hp hpTop u
    hℓ.continuous hu i, hlen, ?_⟩
  exact DirichletHolder.surfaceWeak_of_coordinateDivergence c hc horient hp hpTop g
    (fun _ => 1) continuous_const (fun _ => zero_lt_one) ρ hρ hcover u
    (fun i => surfaceChartCovector ℓ (c i)) hgrad hJ hdiv

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceAffineVoltage_flatStrongData
#print axioms PLaplaceGenus.exists_surfaceAffineVoltage_flatWeakSolution
