import SurfaceLocalFlux
import SurfaceSmoothTraceValues
import HalfPlaneGreen
import FluxFrechet

open Filter Function Set MeasureTheory TopologicalSpace TauCeti Matrix Metric
open scoped Manifold ContDiff ENNReal NNReal BigOperators Topology

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

private abbrev Plane := ℝ × ℝ

/-- Cartesian normal and tangential coordinates, with the normal first. -/
def chartProductCoordinates : ChartPlane ≃L[ℝ] Plane :=
  chartToNormalPlane.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ)

@[simp] theorem chartProductCoordinates_apply (q : ChartPlane) :
    chartProductCoordinates q = (q 0, q 1) := rfl

theorem measurePreserving_chartProductCoordinates :
    MeasurePreserving chartProductCoordinates volume volume :=
  (WithLp.volume_preserving_ofLp ℝ ℝ).comp chartToNormalPlane.toAffineIsometryEquiv.measurePreserving

/-- A rectangular neighborhood small enough that both sides of its flat
face lie inside the ambient chart ball. -/
structure SurfaceBoundaryRectangle {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] (c : RelativelyCompactSurfaceChart M) where
  R : ℝ
  lo : ℝ
  hi : ℝ
  R_pos : 0 < R
  lo_lt_hi : lo < hi
  maps_closed : MapsTo chartProductCoordinates.symm (Icc (-R) R ×ˢ Icc lo hi)
    (ball c.center.val c.radius)

namespace SurfaceBoundaryRectangle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    {c : RelativelyCompactSurfaceChart M} (r : SurfaceBoundaryRectangle c)

def ambient : Set Plane := Ioo (-r.R) r.R ×ˢ Ioo r.lo r.hi
def interior : Set Plane := Ioo 0 r.R ×ˢ Ioo r.lo r.hi
def face : Set ℝ := Ioo r.lo r.hi
def closedPositive : Set Plane := Icc 0 r.R ×ˢ Icc r.lo r.hi

theorem interior_eq : r.interior = r.ambient ∩ positiveHalfPlane := by
  ext z
  simp only [interior, ambient, positiveHalfPlane, mem_prod, mem_Ioo, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨⟨⟨(neg_lt_zero.mpr r.R_pos).trans h₁, h₂⟩, h₃⟩, h₁⟩
  · rintro ⟨⟨⟨_, h₂⟩, h₃⟩, h₁⟩
    exact ⟨⟨h₁, h₂⟩, h₃⟩

theorem inverse_maps_ambient : MapsTo chartProductCoordinates.symm r.ambient
    (ball c.center.val c.radius) := by
  intro z hz
  exact r.maps_closed ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩

theorem preimage_interior_subset :
    chartProductCoordinates ⁻¹' r.interior ⊆ (c.domain : Set ChartPlane) := by
  intro q hq
  have hq' : chartProductCoordinates q ∈ r.interior := hq
  have hpos : 0 < q 0 := hq'.1.1
  have hball := r.inverse_maps_ambient ((r.interior_eq ▸ hq').1)
  rw [ContinuousLinearEquiv.symm_apply_apply] at hball
  exact ⟨hball, hpos⟩

theorem chartProductCoordinates_symm_boundary (y : ℝ) :
    chartProductCoordinates.symm (0, y) = surfaceBoundaryLine y := by
  apply chartProductCoordinates.injective
  simp

/-- Every point in an inner boundary window has a rectangle whose face lies
in the same window and whose closed box lies in the chart. -/
theorem exists_face_mem_innerBoundaryWindow {y : ℝ} (hy : y ∈ c.innerBoundaryWindow) :
    ∃ r : SurfaceBoundaryRectangle c, y ∈ r.face ∧ r.face ⊆ c.innerBoundaryWindow := by
  let U := chartProductCoordinates.symm ⁻¹' ball c.center.val (c.radius / 2)
  have hU : IsOpen U := isOpen_ball.preimage chartProductCoordinates.symm.continuous
  have hpoint : (0, y) ∈ U := by
    change chartProductCoordinates.symm (0, y) ∈ ball c.center.val (c.radius / 2)
    rw [chartProductCoordinates_symm_boundary]
    exact c.mem_innerBoundaryWindow_iff.mp hy
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hpoint)
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hbox : MapsTo chartProductCoordinates.symm (Icc (-ε) ε ×ˢ Icc (y - ε) (y + ε))
      (ball c.center.val (c.radius / 2)) := by
    intro z hz
    apply hball
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_lt, abs_lt]
    change (-δ < z.1 ∧ z.1 < δ) ∧ (-δ < z.2 - y ∧ z.2 - y < δ)
    obtain ⟨⟨hz₀, hz₁⟩, ⟨hz₂, hz₃⟩⟩ := hz
    change -ε ≤ z.1 at hz₀
    change z.1 ≤ ε at hz₁
    change y - ε ≤ z.2 at hz₂
    change z.2 ≤ y + ε at hz₃
    dsimp [ε] at hz₀ hz₁ hz₂ hz₃
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let r : SurfaceBoundaryRectangle c :=
    ⟨ε, y - ε, y + ε, hε, by linarith,
      hbox.mono_right (ball_subset_ball (half_le_self c.radius_pos.le))⟩
  refine ⟨r, ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩, fun t ht => ?_⟩
  apply c.mem_innerBoundaryWindow_iff.mpr
  have ht' := hbox (x := (0, t)) ⟨⟨neg_nonpos.mpr hε.le, hε.le⟩, Ioo_subset_Icc_self ht⟩
  rwa [chartProductCoordinates_symm_boundary] at ht'

theorem inverse_maps_closedPositive_coordinateClosure :
    MapsTo chartProductCoordinates.symm r.closedPositive c.coordinateClosure := by
  intro z hz
  have hball := r.maps_closed ⟨⟨(neg_nonpos.mpr r.R_pos.le).trans hz.1.1, hz.1.2⟩, hz.2⟩
  have hpos : 0 ≤ chartProductCoordinates.symm z 0 := by
    have h := congrArg Prod.fst (chartProductCoordinates.apply_symm_apply z)
    have he : chartProductCoordinates.symm z 0 = z.1 := h
    exact he.symm ▸ hz.1.1
  let q : EuclideanHalfSpace 2 := ⟨chartProductCoordinates.symm z, hpos⟩
  have hq : q.val ∈ ball c.center.val c.radius := hball
  have ht := c.closedBall_subset_target (ball_subset_closedBall hq)
  have hs : c.chart.symm q ∈ c.source := ⟨q, hq, rfl⟩
  refine ⟨c.chart.symm q, subset_closure hs, ?_⟩
  change (𝓡∂ 2) (c.chart (c.chart.symm q)) = q.val
  rw [c.chart.right_inv ht]
  rfl

end SurfaceBoundaryRectangle

private theorem chart_covector_eval (L : ChartPlane →L[ℝ] ℝ) (v : Covector) :
    L (WithLp.toLp 2 v) = (fun i => L (EuclideanSpace.basisFun (Fin 2) ℝ i)) ⬝ᵥ v := by
  let B := EuclideanSpace.basisFun (Fin 2) ℝ
  have heq : ∑ i, v i • B i = WithLp.toLp 2 v := B.sum_repr _
  rw [← heq, map_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, mul_comm]

/-- The weighted p-flux vector expressed in the chart's Cartesian
normal and tangential coordinates. -/
def surfaceChartFluxVector {M ι : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (p : ℝ) (g : SurfaceMetricInCharts c) (σ : M → ℝ) (j : ι)
    (v : ChartPlane → Covector) (z : Plane) : Plane :=
  let q := chartProductCoordinates.symm z
  let A := fluxVector p (g.coeff j q) (v q)
  (σ ((c j).coordinates.symm q) * A 0, σ ((c j).coordinates.symm q) * A 1)

private theorem chart_flux_pair_eq_product_derivative {M ι : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (p : ℝ) (g : SurfaceMetricInCharts c) (σ : M → ℝ) (j : ι)
    (v : ChartPlane → Covector) (φ : Plane → ℝ) (hφ : Differentiable ℝ φ) (q : ChartPlane) :
    σ ((c j).coordinates.symm q) * fluxPair p (g.coeff j q) (v q)
      (fun i => fderiv ℝ (φ ∘ chartProductCoordinates) q (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      fderiv ℝ φ (chartProductCoordinates q) (surfaceChartFluxVector p g σ j v (chartProductCoordinates q)) := by
  let A := fluxVector p (g.coeff j q) (v q)
  let e := chartProductCoordinates
  let w := σ ((c j).coordinates.symm q)
  have hderiv : fderiv ℝ (φ ∘ e) q =
      (fderiv ℝ φ (e q)).comp e.toContinuousLinearMap := by
    exact ((hφ (e q)).hasFDerivAt.comp q e.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [← dotProduct_fluxVector, ← chart_covector_eval]
  change w * fderiv ℝ (φ ∘ e) q (WithLp.toLp 2 A) = _
  rw [hderiv, ContinuousLinearMap.comp_apply]
  change w • (fderiv ℝ φ (e q)) (e (WithLp.toLp 2 A)) = _
  rw [← map_smul]
  unfold surfaceChartFluxVector
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop

/-- Extend a test from the ambient boundary rectangle to the surface,
using zero outside the chosen chart. -/
def surfaceRectangleTest (j : ι) (φ : Plane → ℝ) : M → ℝ :=
  (c j).source.indicator (φ ∘ chartProductCoordinates ∘ (c j).coordinates)

include hp in
set_option maxHeartbeats 3100000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The boundary-reaching chart test has a smooth global representative,
and the surface pairing of its Sobolev lift is the unpartitioned
Cartesian rectangle flux integral. -/
theorem exists_surfaceRectangleTestLift_metricFlux
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσ₀ : ∀ x, 0 ≤ σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (j : ι) (r : SurfaceBoundaryRectangle (c j))
    (u : V) (v : ChartPlane → Covector)
    (hv : ∀ᵐ q ∂(a).chartMeasure j, WithLp.ofLp (W1p.gradient (u.val j) q) = v q)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ r.ambient) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let f := surfaceRectangleTest (c := c) j φ
    let J := surfaceChartFluxVector p.toReal g σ j v
    ∃ w : V,
      (∀ i, W1p.value (w.val i) =ᵐ[(a).chartMeasure i] f ∘ (c i).coordinates.symm) ∧
      (a).metricFluxIntegral part.metric part.weighted u.val w.val =
        ∫ z in r.interior, fderiv ℝ φ z (J z) := by
  intro part f J
  let e := chartProductCoordinates
  let ψ : ChartPlane → ℝ := φ ∘ e
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp e.contDiff
  have hψs : tsupport ψ ⊆ ball (c j).center.val (c j).radius := by
    intro q hq
    have hz : e q ∈ r.ambient := hφs (tsupport_comp_subset_preimage φ e.continuous hq)
    have h := r.inverse_maps_ambient hz
    rwa [ContinuousLinearEquiv.symm_apply_apply] at h
  obtain ⟨hf', hfs'⟩ := (c j).smooth_subordinate_ambientCutoff (hc j) hψ hψs
  have hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f := hf'
  have hfs : tsupport f ⊆ (c j).source := hfs'
  obtain ⟨w, hw, _⟩ := existsUnique_smoothAtlasSection c hc horient hpTop hf
  refine ⟨w, hw, ?_⟩
  have hsupport := smoothAtlasSection_gradient_supported_in_chart hc horient hpTop j hf hfs w hw
  rw [surface_metricFlux_eq_single_chart_of_gradient_supported hc horient hp hpTop
    g σ hσ hσ₀ ρ hρ u w j hsupport]
  have hval (q : ChartPlane) (hq : q ∈ (c j).domain) : f ((c j).coordinates.symm q) = ψ q := by
    change q ∈ ((c j).domain : Set ChartPlane) at hq
    rw [← (c j).coordinates_image_source_interior (hc j)] at hq
    obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hq
    have hxs : x ∈ (c j).coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c j).source_subset hx
    rw [(c j).coordinates.left_inv hxs]
    exact indicator_of_mem hx _
  have hderiv (q : ChartPlane) (hq : q ∈ (c j).domain) :
      surfaceChartDifferential f (c j) q = fderiv ℝ ψ q := by
    have heq : f ∘ (c j).coordinates.symm =ᶠ[𝓝 q] ψ := by
      filter_upwards [(c j).domain.isOpen.mem_nhds hq] with y hy
      exact hval y hy
    rw [← (c j).fderiv_coordinateWeight_eq_surfaceChartDifferential (hc j) hf hq, heq.fderiv_eq]
  let S : Set ChartPlane := e ⁻¹' r.interior
  have hS : MeasurableSet S := (measurableSet_Ioo.prod measurableSet_Ioo).preimage e.continuous.measurable
  have hSle : S ⊆ ((a).domain j : Set ChartPlane) := r.preimage_interior_subset
  let F := fun q : ChartPlane => fderiv ℝ φ (e q) (J (e q))
  have heq : (fun q => σ ((c j).coordinates.symm q) * fluxPair p.toReal (g.coeff j q)
      (WithLp.ofLp (W1p.gradient (u.val j) q)) (WithLp.ofLp (W1p.gradient (w.val j) q))) =ᵐ[(a).chartMeasure j] F := by
    filter_upwards [hv, gradient_smoothAtlasSection_ae c hc horient hpTop hf w hw j,
      ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c j).domain.isOpen.measurableSet]
      with q hq hqw hqd
    rw [hq, hqw]
    have hco : surfaceChartCovector f (c j) q =
        fun i => fderiv ℝ ψ q (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
      funext i
      exact congrArg (fun d : ChartPlane →L[ℝ] ℝ => d (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (hderiv q hqd)
    rw [hco]
    exact chart_flux_pair_eq_product_derivative p.toReal g σ j v φ (hφ.differentiable (by simp)) q
  have hFzero : ∀ᵐ q ∂(a).chartMeasure j, q ∉ S → F q = 0 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ChartPlane))
      (c j).domain.isOpen.measurableSet] with q hq hn
    have hpq : 0 < (e q).1 := hq.2
    have hz : e q ∉ tsupport φ := by
      intro hs
      apply hn
      change e q ∈ r.interior
      rw [r.interior_eq]
      exact ⟨hφs hs, hpq⟩
    simp only [F, fderiv_of_notMem_tsupport ℝ hz, _root_.zero_apply]
  have hmp : MeasurePreserving (e : ChartPlane → Plane) (volume.restrict S) (volume.restrict r.interior) :=
    measurePreserving_chartProductCoordinates.restrict_preimage (measurableSet_Ioo.prod measurableSet_Ioo)
  have hemb : MeasurableEmbedding (e : ChartPlane → Plane) := e.toHomeomorph.measurableEmbedding
  calc
    _ = ∫ q, F q ∂(a).chartMeasure j := integral_congr_ae heq
    _ = ∫ q in S, F q ∂(a).chartMeasure j :=
      (setIntegral_eq_integral_of_ae_compl_eq_zero hFzero).symm
    _ = ∫ q in S, F q := by
      rw [SobolevChartFamily.chartMeasure, Measure.restrict_restrict_of_subset hSle]
    _ = _ := hmp.integral_comp hemb (fun z : Plane => fderiv ℝ φ z (J z))

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceRectangleTestLift_metricFlux
