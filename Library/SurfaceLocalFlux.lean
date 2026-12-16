import SurfaceFluxPartition
import SurfaceSmoothGradients
import SurfaceInteriorAmbientExtension
import PartitionIntegral

open Filter Set MeasureTheory TopologicalSpace TauCeti Matrix
open scoped Manifold ContDiff ENNReal NNReal BigOperators Topology

namespace PLaplaceGenus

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

omit [Fintype ι] in
include hp hpTop in
set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The metric flux is integrable on every relatively compact chart before
partition weights are applied. -/
theorem integrable_surface_metricFlux_unpartitioned
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (hσ₀ : ∀ x, 0 ≤ σ x) (u w : (a).Sections (p := p)) (i : ι) :
    Integrable (fun x => σ ((c i).coordinates.symm x) * fluxPair p.toReal (g.coeff i x)
      (WithLp.ofLp (W1p.gradient (u i) x)) (WithLp.ofLp (W1p.gradient (w i) x)))
      ((a).chartMeasure i) := by
  have hpR : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hpTop
  let weight (j : ι) (x : ChartPlane) := σ ((c j).coordinates.symm x)
  let coeff (j : ι) (x : ChartPlane) : ℝ × Mat₂ := (weight j x, g.coeff j x)
  let fac (z : ℝ × Mat₂) := energyFactorCLM p.toReal z.1 z.2
  let F (j : ι) := fac ∘ coeff j
  have hF (j : ι) : ContinuousOn (F j) (c j).coordinateClosure := by
    have hc' : ContinuousOn (coeff j) (c j).coordinateClosure :=
      (hσ.comp_continuousOn (c j).continuousOn_coordinateClosure_inverse).prodMk (g.continuousOn j)
    intro x hx
    exact (show ContinuousAt fac (coeff j x) from
      continuousAt_energyFactorCLM hpR (g.posDef j x hx)).comp_continuousWithinAt (hc' x hx)
  have hbound (j : ι) : ∃ B : ℝ, ∀ x ∈ (c j).coordinateClosure, ‖F j x‖ ≤ B := by
    obtain ⟨B, hB⟩ := (c j).isCompact_coordinateClosure.bddAbove_image (hF j).norm
    exact ⟨B, fun x hx => hB ⟨x, hx, rfl⟩⟩
  choose B hB using hbound
  let fields : (a).GradientFields := {
    field := F
    measurable_field := fun j =>
      ((hF j).mono ((c j).domain_subset_coordinateClosure (hc j))).aestronglyMeasurable
        (c j).domain.isOpen.measurableSet
    upper := fun j => (B j).toNNReal
    bound := fun j => by
      filter_upwards [ae_restrict_mem (c j).domain.isOpen.measurableSet] with x hx
      exact (hB j x ((c j).domain_subset_coordinateClosure (hc j) hx)).trans (Real.le_coe_toNNReal _) }
  have hpos (j : ι) : ∀ᵐ x ∂(a).chartMeasure j, (g.coeff j x).PosDef := by
    filter_upwards [ae_restrict_mem (c j).domain.isOpen.measurableSet] with x hx
    exact g.posDef j x ((c j).domain_subset_coordinateClosure (hc j) hx)
  exact (a).integrable_metricFlux hp hpTop fields g.coeff weight hpos
    (fun j => Eventually.of_forall fun x => hσ₀ _)
    (fun j => Eventually.of_forall fun x => rfl) u w i

include hp in
set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- A test supported in a single chart pairs with the unpartitioned
density in that chart. On each overlap the flux is transported before
the partition weights are summed. -/
theorem surface_metricFlux_eq_single_chart_of_gradient_supported
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (hσ₀ : ∀ x, 0 ≤ σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u w : V) (j : ι)
    (hs : ∀ i, ∀ᵐ x ∂(a).chartMeasure i,
      x ∉ ((a).overlapSource i j : Set ChartPlane) → W1p.gradient (w.val i) x = 0) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    (a).metricFluxIntegral part.metric part.weighted u.val w.val =
      ∫ x, σ ((c j).coordinates.symm x) * fluxPair p.toReal (g.coeff j x)
        (WithLp.ofLp (W1p.gradient (u.val j) x)) (WithLp.ofLp (W1p.gradient (w.val j) x))
        ∂(a).chartMeasure j := by
  intro part
  have hpR : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hpTop hp
  let F (i : ι) (x : ChartPlane) := fluxPair p.toReal (g.coeff i x)
    (WithLp.ofLp (W1p.gradient (u.val i) x)) (WithLp.ofLp (W1p.gradient (w.val i) x))
  let s (i : ι) (x : ChartPlane) := ρ i ((c i).coordinates.symm x) * σ ((c i).coordinates.symm x)
  let t (i : ι) (x : ChartPlane) := ρ i ((c j).coordinates.symm x) * σ ((c j).coordinates.symm x)
  have htransport (i : ι) :
      (∫ x in ((a).overlapSource i j : Set ChartPlane), s i x * F i x) =
        ∫ y in ((a).overlapTarget i j : Set ChartPlane), t i y * F j y := by
    have hpos : ∀ᵐ x ∂volume.restrict ((a).overlapSource i j : Set ChartPlane),
        (g.coeff i x).PosDef := by
      filter_upwards [ae_restrict_mem ((a).overlapSource i j).isOpen.measurableSet]
        with x hx
      exact g.posDef i x ((c i).domain_subset_coordinateClosure (hc i) ((a).source_le i j hx))
    have hcov : ∀ᵐ x ∂volume.restrict ((a).overlapSource i j : Set ChartPlane),
        g.coeff j (((a).transition i j).toFun x) =
          (((a).transition i j).jacobianMatrix x)⁻¹ᵀ * g.coeff i x *
            (((a).transition i j).jacobianMatrix x)⁻¹ := by
      filter_upwards [ae_restrict_mem ((a).overlapSource i j).isOpen.measurableSet]
        with x hx
      exact g.change_coordinates i j x hx
    have hwt : ∀ᵐ x ∂volume.restrict ((a).overlapSource i j : Set ChartPlane),
        t i (((a).transition i j).toFun x) = s i x := by
      filter_upwards [ae_restrict_mem ((a).overlapSource i j).isOpen.measurableSet]
        with x hx
      change ρ i ((c j).coordinates.symm ((c i).coordinateChange (c j) x)) *
          σ ((c j).coordinates.symm ((c i).coordinateChange (c j) x)) = s i x
      rw [symm_coordinateChange_eq hx]
    exact ((a).compatible_metricFlux_overlap hpTop hpR u w i j
      (g.coeff i) (g.coeff j) (s i) (t i) hpos hcov hwt).symm
  have hsum : (a).metricFluxIntegral part.metric part.weighted u.val w.val =
      ∑ i, ∫ y in ((a).overlapTarget i j : Set ChartPlane), t i y * F j y := by
    unfold SobolevChartFamily.metricFluxIntegral
    apply Finset.sum_congr rfl
    intro i _
    change (∫ x, s i x * F i x ∂(a).chartMeasure i) = _
    have hzero : ∀ᵐ x ∂(a).chartMeasure i,
        x ∉ ((a).overlapSource i j : Set ChartPlane) → s i x * F i x = 0 := by
      filter_upwards [hs i] with x hx h
      simp [F, hx h, fluxPair]
    calc
      _ = ∫ x in ((a).overlapSource i j : Set ChartPlane), s i x * F i x ∂(a).chartMeasure i :=
        (setIntegral_eq_integral_of_ae_compl_eq_zero hzero).symm
      _ = ∫ x in ((a).overlapSource i j : Set ChartPlane), s i x * F i x := by
        rw [SobolevChartFamily.chartMeasure, Measure.restrict_restrict_of_subset ((a).source_le i j)]
      _ = _ := htransport i
  have hI : Integrable (fun y => σ ((c j).coordinates.symm y) * F j y) ((a).chartMeasure j) :=
    integrable_surface_metricFlux_unpartitioned hc horient hp hpTop g σ hσ hσ₀ u.val w.val j
  have hint (i : ι) : IntegrableOn (fun y => t i y * F j y) ((a).overlapTarget i j : Set ChartPlane) := by
    let χ : ChartPlane → ℝ := fun y => ρ i ((c j).coordinates.symm y)
    have hχ : ContinuousOn χ (c j).coordinateClosure :=
      (ρ i).property.continuous.comp_continuousOn (c j).continuousOn_coordinateClosure_inverse
    have hsub : ((a).overlapTarget i j : Set ChartPlane) ⊆ (c j).coordinateClosure :=
      fun _ hx => (c j).domain_subset_coordinateClosure (hc j) ((a).target_le i j hx)
    have hχm : AEStronglyMeasurable χ (volume.restrict ((a).overlapTarget i j : Set ChartPlane)) :=
      (hχ.mono hsub).aestronglyMeasurable ((a).overlapTarget i j).isOpen.measurableSet
    have hχb : ∀ᵐ y ∂volume.restrict ((a).overlapTarget i j : Set ChartPlane), ‖χ y‖ ≤ (1 : ℝ) := by
      apply Eventually.of_forall
      intro y
      change ‖ρ i ((c j).coordinates.symm y)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg i _)]
      exact ρ.le_one i _
    have hrestr := hI.mono_measure (Measure.restrict_mono_set volume ((a).target_le i j))
    simpa only [IntegrableOn, t, χ, mul_assoc] using hrestr.bdd_mul hχm hχb
  have hpart : ∀ᵐ y ∂(a).chartMeasure j,
      (∑ i, ((a).overlapTarget i j : Set ChartPlane).indicator (t i) y) = σ ((c j).coordinates.symm y) := by
    filter_upwards [ae_restrict_mem (c j).domain.isOpen.measurableSet] with y hy
    exact surfaceChart_partition_sum c hc ρ hρ σ j hy
  exact hsum.trans (integral_finite_partition volume ((a).domain j : Set ChartPlane)
    (fun i => ((a).overlapTarget i j : Set ChartPlane)) t (F j) (fun y => σ ((c j).coordinates.symm y))
    (fun i => ((a).overlapTarget i j).isOpen.measurableSet) (fun i => (a).target_le i j)
    hpart hint).2.symm

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- A smooth test with topological support in one trimmed source has
zero coordinate gradient away from overlaps with that source. -/
theorem smoothAtlasSection_gradient_supported_in_chart
    (j : ι) {ψ : M → ℝ} (hψ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ψ)
    (hψs : tsupport ψ ⊆ (c j).source)
    (w : V)
    (hw : ∀ i, W1p.value (w.val i) =ᵐ[(a).chartMeasure i] ψ ∘ (c i).coordinates.symm) :
    ∀ i, ∀ᵐ x ∂(a).chartMeasure i,
      x ∉ ((a).overlapSource i j : Set ChartPlane) → W1p.gradient (w.val i) x = 0 := by
  have hgrad := gradient_smoothAtlasSection_ae c hc horient hpTop hψ w hw
  intro i
  filter_upwards [hgrad i, ae_restrict_mem (μ := (volume : Measure ChartPlane))
    (c i).domain.isOpen.measurableSet] with q hq hdom hno
  have hno' : (c i).coordinates.symm q ∉ tsupport ψ := by
    intro hs
    have hx := hψs hs
    change q ∈ ((c i).domain : Set ChartPlane) at hdom
    rw [← (c i).coordinates_image_source_interior (hc i)] at hdom
    obtain ⟨x, ⟨hxi, hxI⟩, rfl⟩ := hdom
    have hxs : x ∈ (c i).coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hxi
    rw [(c i).coordinates.left_inv hxs] at hx
    exact hno ⟨x, ⟨⟨hxi, hx⟩, hxI⟩, rfl⟩
  have hcont : ContinuousAt ((c i).coordinates.symm) q :=
    ((c i).continuousOn_coordinateClosure_inverse q
      ((c i).domain_subset_coordinateClosure (hc i) hdom)).continuousAt
      (mem_of_superset ((c i).domain.isOpen.mem_nhds hdom)
        ((c i).domain_subset_coordinateClosure (hc i)))
  have hzero : (ψ ∘ (c i).coordinates.symm) =ᶠ[𝓝 q] fun _ => 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hno').comp_tendsto hcont
  have hd : surfaceChartDifferential ψ (c i) q = 0 := by
    rw [← (c i).fderiv_coordinateWeight_eq_surfaceChartDifferential (hc i) hψ hdom,
      hzero.fderiv_eq]
    simp
  apply WithLp.ofLp_injective 2
  rw [hq]
  funext k
  change surfaceChartDifferential ψ (c i) q (EuclideanSpace.basisFun (Fin 2) ℝ k) = 0
  rw [hd, _root_.zero_apply]

end PLaplaceGenus

#print axioms PLaplaceGenus.integrable_surface_metricFlux_unpartitioned
#print axioms PLaplaceGenus.surface_metricFlux_eq_single_chart_of_gradient_supported
#print axioms PLaplaceGenus.smoothAtlasSection_gradient_supported_in_chart
