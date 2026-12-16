import SurfaceLocalFlux
import SurfaceTraceCurrent
import FluxFrechet

open Filter Function Set MeasureTheory TopologicalSpace Matrix TauCeti Metric
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

private theorem chartLinearFunctional_apply_as_dot (D : E →L[ℝ] ℝ) (V : E) :
    D V = (fun i => D (e i)) ⬝ᵥ WithLp.ofLp V := by
  have h := (e).sum_repr V
  simp only [EuclideanSpace.basisFun_repr] at h
  have hD := congrArg D h
  simpa only [dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm] using hD.symm

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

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

include hc horient hp in
set_option maxHeartbeats 5100000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- A smooth interior coordinate test has a compatible zero-trace lift.
The lift matches its global indicator representative exactly and its
weak flux is the unpartitioned chart integral on the test support. -/
theorem exists_surfaceInteriorChartTestLift_metricFlux
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : V)
    (j : ι) (Ω : Set E) (hΩj : Ω ⊆ (c j).domain)
    (v : E → Covector)
    (hv : ∀ᵐ q ∂(a).chartMeasure j, q ∈ Ω → WithLp.ofLp (W1p.gradient (u.val j) q) = v q)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Ω) :
    let ψ := (c j).source.indicator (φ ∘ (c j).coordinates)
    let J := fun q => WithLp.toLp 2
      (σ ((c j).coordinates.symm q) • fluxVector p.toReal (g.coeff j q) (v q))
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    ∃ w : V, T w = 0 ∧
      (∀ i, W1p.value (w.val i) =ᵐ[(a).chartMeasure i] ψ ∘ (c i).coordinates.symm) ∧
      tsupport ψ ⊆ (c j).source ∧ EqOn (ψ ∘ (c j).coordinates.symm) φ (c j).domain ∧
      (a).metricFluxIntegral part.metric part.weighted u.val w.val =
        ∫ q in Ω, fderiv ℝ φ q (J q) := by
  intro ψ J part
  let d := c j
  have hφball : tsupport φ ⊆ ball d.center.val d.radius := fun _ h => (hΩj (hφs h)).1
  have hφpos : ∀ q ∈ tsupport φ, 0 < q 0 := fun _ h => (hΩj (hφs h)).2
  obtain ⟨hψ, hψc, hψI⟩ := d.smooth_interior_ambientExtension (hc j) hφ hφball hφpos
  obtain ⟨_, hψs⟩ := d.smooth_subordinate_ambientCutoff (hc j) hφ hφball
  obtain ⟨w, hw, _⟩ := existsUnique_smoothAtlasSection c hc horient hpTop hψ
  have hw0 : T w = 0 := surfaceBoundaryTraceL_eq_zero_of_isSmoothInteriorSection
    c hc horient hpTop hp ⟨ψ, hψ, hψc, hψI, hw⟩
  have hwg := smoothAtlasSection_gradient_supported_in_chart hc horient hpTop j hψ hψs w hw
  have hflux := surface_metricFlux_eq_single_chart_of_gradient_supported hc horient hp hpTop
    g σ hσ (fun x => (hσpos x).le) ρ hρ u w j hwg
  have hvRead (q : E) (hq : q ∈ d.domain) : ψ (d.coordinates.symm q) = φ q := by
    change q ∈ (d.domain : Set E) at hq
    rw [← d.coordinates_image_source_interior (hc j)] at hq
    obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hq
    have hxs : x ∈ d.coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using d.source_subset hx
    rw [d.coordinates.left_inv hxs]
    exact indicator_of_mem hx _
  have hderiv (q : E) (hq : q ∈ d.domain) :
      surfaceChartDifferential ψ d q = fderiv ℝ φ q := by
    have heq : ψ ∘ d.coordinates.symm =ᶠ[𝓝 q] φ := by
      filter_upwards [d.domain.isOpen.mem_nhds hq] with y hy
      exact hvRead y hy
    rw [← d.fderiv_coordinateWeight_eq_surfaceChartDifferential (hc j) hψ hq, heq.fderiv_eq]
  refine ⟨w, hw0, hw, hψs, hvRead, ?_⟩
  let F := fun q => fderiv ℝ φ q (J q)
  have hEq : (fun q => σ (d.coordinates.symm q) * fluxPair p.toReal (g.coeff j q)
      (WithLp.ofLp (W1p.gradient (u.val j) q)) (WithLp.ofLp (W1p.gradient (w.val j) q))) =ᵐ[(a).chartMeasure j] F := by
    filter_upwards [gradient_smoothAtlasSection_ae c hc horient hpTop hψ w hw j, hv,
      ae_restrict_mem (μ := (volume : Measure E)) d.domain.isOpen.measurableSet] with q hwq huv hqd
    rw [hwq]
    have hqread : surfaceChartCovector ψ d q = fun i => fderiv ℝ φ q (e i) := by
      change (fun i => surfaceChartDifferential ψ d q (e i)) = _
      rw [hderiv q hqd]
    rw [hqread]
    by_cases hq : q ∈ Ω
    · rw [huv hq]
      change _ = fderiv ℝ φ q (J q)
      rw [chartLinearFunctional_apply_as_dot]
      change _ = (fun i => fderiv ℝ φ q (e i)) ⬝ᵥ
        (σ (d.coordinates.symm q) • fluxVector p.toReal (g.coeff j q) (v q))
      rw [dotProduct_smul, smul_eq_mul, dotProduct_fluxVector]
    · have hφ0 := fderiv_of_notMem_tsupport ℝ (fun h => hq (hφs h))
      simp [F, hφ0, fluxPair]
  have hzero : ∀ᵐ q ∂(a).chartMeasure j, q ∉ Ω → F q = 0 :=
    Eventually.of_forall fun q h => by simp [F, fderiv_of_notMem_tsupport ℝ (fun hq => h (hφs hq))]
  rw [hflux, integral_congr_ae hEq]
  change (∫ q, F q ∂(a).chartMeasure j) = ∫ q in Ω, F q
  rw [← Measure.restrict_restrict_of_subset hΩj]
  exact (setIntegral_eq_integral_of_ae_compl_eq_zero hzero).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceInteriorChartTestLift_metricFlux
