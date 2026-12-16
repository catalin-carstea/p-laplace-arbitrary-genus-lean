import SurfaceLocalFlux
import SurfaceTraceCurrent
import SurfaceJetSobolev
import SurfaceResidualLocal
import SurfaceInteriorCoordinateTests
import ChartStrongWeakDivergence

noncomputable section

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

open Filter Function MeasureTheory Set Matrix TauCeti TopologicalSpace
open scoped NNReal ENNReal Manifold ContDiff BigOperators Matrix Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)

local notation "E" => ChartPlane
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "a" => toSobolevChartFamily c hc horient

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
  (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
  (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
  (hρ : ρ.IsSubordinate (fun i => (c i).source))

local notation "U" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop
local notation "part" => surfaceWeightedPartition c hc horient g σ ρ hρ
local notation "Φ" => SobolevChartFamily.metricFluxIntegral a (SobolevChartFamily.WeightedPartition.metric part)
  (SobolevChartFamily.WeightedPartition.weighted part)

private theorem apply_eq_dotProduct_ofLp (D : E →L[ℝ] ℝ) (V : E) :
    D V = (fun k => D (e k)) ⬝ᵥ WithLp.ofLp V := by
  have hre := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr V
  simp only [EuclideanSpace.basisFun_repr] at hre
  have hh := congrArg D hre
  simpa only [dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm] using hh.symm

set_option maxHeartbeats 3200000 in
include hp hσ hσpos in
private theorem surfaceFlux_eq_single_testDifferential
    (u w : U) (v : ι → E → Covector)
    (hu : ∀ i, ∀ᵐ q ∂(a).chartMeasure i, WithLp.ofLp (W1p.gradient (u.val i) q) = v i q)
    (j : ι) {ψ : M → ℝ} (hψ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ψ)
    (hψs : tsupport ψ ⊆ (c j).source)
    (hw : ∀ i, W1p.value (w.val i) =ᵐ[(a).chartMeasure i] ψ ∘ (c i).coordinates.symm) :
    Φ u.val w.val = ∫ q in ((c j).domain : Set E),
      fderiv ℝ (ψ ∘ (c j).coordinates.symm) q (weightedSurfaceChartFlux c p.toReal g σ v j q) := by
  have hs := smoothAtlasSection_gradient_supported_in_chart hc horient hpTop j hψ hψs w hw
  rw [surface_metricFlux_eq_single_chart_of_gradient_supported hc horient hp hpTop
    g σ hσ (fun x => (hσpos x).le) ρ hρ u w j hs]
  apply integral_congr_ae
  filter_upwards [hu j, gradient_smoothAtlasSection_ae c hc horient hpTop hψ w hw j,
    ae_restrict_mem (μ := (volume : Measure E)) (c j).domain.isOpen.measurableSet]
    with q hq hqw hqd
  rw [hq, hqw, (c j).fderiv_coordinateWeight_eq_surfaceChartDifferential (hc j) hψ hqd,
    apply_eq_dotProduct_ofLp]
  change σ ((c j).coordinates.symm q) *
      fluxPair p.toReal (g.coeff j q) (v j q) (surfaceChartCovector ψ (c j) q) =
    surfaceChartCovector ψ (c j) q ⬝ᵥ
      (σ ((c j).coordinates.symm q) • fluxVector p.toReal (g.coeff j q) (v j q))
  rw [dotProduct_smul, smul_eq_mul, dotProduct_fluxVector]

set_option maxHeartbeats 2800000 in
include hρ in
private theorem exists_surfaceSupportedTestDecomposition
    {ψ : M → ℝ} (w : U)
    (hw : ∀ i, W1p.value (w.val i) =ᵐ[(a).chartMeasure i] ψ ∘ (c i).coordinates.symm) :
    ∃ W : ι → U, (∑ j, W j) = w ∧
      ∀ j i, W1p.value ((W j).val i) =ᵐ[(a).chartMeasure i]
        ((ρ j : M → ℝ) * ψ) ∘ (c i).coordinates.symm := by
  obtain ⟨G, hG, hsum⟩ := exists_supportedAtlasSection_partition c hc horient hpTop ρ hρ
  refine ⟨fun j => G j (w.val j), hsum w, ?_⟩
  intro j i
  have hcomp := (ae_restrict_iff' ((a).overlapSource i j).isOpen.measurableSet).1
    ((a).value_overlap_of_compatible hpTop w.val w.property i j)
  filter_upwards [hG j (w.val j) i, hw i,
    ae_restrict_of_ae (s := ((c i).domain : Set E)) hcomp,
    ae_restrict_mem (μ := (volume : Measure E)) (c i).domain.isOpen.measurableSet]
    with q hqi hval hqj hqd
  rw [hqi]
  change _ = ρ j ((c i).coordinates.symm q) * ψ ((c i).coordinates.symm q)
  by_cases hzero : ρ j ((c i).coordinates.symm q) = 0
  · rw [hzero, zero_mul, zero_mul]
  · have hxJ := hρ j (subset_tsupport _ hzero)
    change q ∈ ((c i).domain : Set E) at hqd
    rw [← (c i).coordinates_image_source_interior (hc i)] at hqd
    obtain ⟨x, hx, rfl⟩ := hqd
    have hxC : x ∈ (c i).coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hx.1
    have hqiJ : (c i).coordinates x ∈ (a).overlapSource i j := by
      refine ⟨x, ⟨⟨hx.1, ?_⟩, hx.2⟩, rfl⟩
      rwa [(c i).coordinates.left_inv hxC] at hxJ
    have heq := hqj hqiJ
    change W1p.value (w.val i) ((c i).coordinates x) =
      W1p.value (w.val j) ((c j).coordinates ((c i).coordinates.symm ((c i).coordinates x))) at heq
    refine congrArg (ρ j ((c i).coordinates.symm ((c i).coordinates x)) * ·) ?_
    exact heq.symm.trans hval

variable [CompactSpace M]

set_option maxHeartbeats 4800000 in
include hσ hσpos in
/-- Classical zero divergence of the differentiable chart flux implies
the weak equation against the complete surface trace kernel. -/
theorem surfaceWeak_of_coordinateDivergence
    (hcover : (⋃ i, (c i).innerSource) = univ) (u : U) (v : ι → E → Covector)
    (hu : ∀ i, ∀ᵐ q ∂(a).chartMeasure i, WithLp.ofLp (W1p.gradient (u.val i) q) = v i q)
    (hJ : ∀ i, DifferentiableOn ℝ (weightedSurfaceChartFlux c p.toReal g σ v i) (c i).domain)
    (hdiv : ∀ i q, q ∈ (c i).domain →
      coordinateDivergence (weightedSurfaceChartFlux c p.toReal g σ v i) q = 0) :
    ∀ w : U, T w = 0 → Φ u.val w.val = 0 := by
  apply (surfaceTrace_weak_iff_smoothInteriorTests hp hpTop c hc horient
    g σ hσ hσpos ρ hρ hcover u).2
  intro w hw
  obtain ⟨ψ, hψ, hψc, hψI, hread⟩ := hw
  obtain ⟨W, hWsum, hW⟩ := exists_surfaceSupportedTestDecomposition c hc horient hpTop ρ hρ w hread
  have hφ (j : ι) : Φ u.val (W j).val = 0 := by
    let φ := (ρ j : M → ℝ) * ψ
    have hφd : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ φ := (ρ j).contMDiff.mul hψ
    have hφs : tsupport φ ⊆ (c j).source := tsupport_mul_subset_left.trans (hρ j)
    have hφc : HasCompactSupport φ := hψc.mul_left
    have hφI : tsupport φ ⊆ (𝓡∂ 2).interior M := tsupport_mul_subset_right.trans hψI
    obtain ⟨θ, hθ, hθc, hθs, hθeq⟩ :=
      (c j).exists_coordinateTest_of_interior_supported (hc j) hφd hφc hφs hφI
    rw [surfaceFlux_eq_single_testDifferential c hc horient hp hpTop g σ hσ hσpos ρ hρ u (W j)
      v hu j hφd hφs (hW j)]
    have hEq : (∫ q in ((c j).domain : Set E),
        fderiv ℝ (φ ∘ (c j).coordinates.symm) q (weightedSurfaceChartFlux c p.toReal g σ v j q)) =
        ∫ q in ((c j).domain : Set E),
          fderiv ℝ θ q (weightedSurfaceChartFlux c p.toReal g σ v j q) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) (c j).domain.isOpen.measurableSet]
        with q hq
      have he : θ =ᶠ[𝓝 q] φ ∘ (c j).coordinates.symm :=
        ((c j).domain.isOpen.eventually_mem hq).mono fun _ hy => hθeq hy
      rw [he.fderiv_eq (𝕜 := ℝ)]
    exact hEq.trans (setIntegral_fderiv_eq_zero_of_coordinateDivergence_eq_zero (c j).domain.isOpen
      (hJ j) (hdiv j) hθ hθc hθs)
  have hpReal : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hpTop
  obtain ⟨fields, hG, hwgt, hF⟩ := exists_surfaceGradientFields_ae c hc horient p.toReal hpReal
    g σ hσ (fun x => (hσpos x).le) ρ hρ
  let L := ((a).fieldFluxL hp hpTop fields u.val).comp ((a).compatibleSubmodule hpTop).subtypeL
  have hL (z : U) : L z = Φ u.val z.val :=
    (a).fieldFluxL_apply_eq_metricFluxIntegral hp hpTop fields (part).metric (part).weighted hG hwgt hF u.val z.val
  calc
    Φ u.val w.val = L w := (hL w).symm
    _ = L (∑ j, W j) := congrArg L hWsum.symm
    _ = ∑ j, L (W j) := map_sum L _ _
    _ = 0 := Finset.sum_eq_zero fun j _ => (hL _).trans (hφ j)

set_option maxHeartbeats 5700000 in
include hσ hσpos in
/-- Continuous chart divergence supplies the inhomogeneous weak equation.
The scalar functional uses the same partition as the finite atlas pairing. -/
theorem surfaceWeak_forcing_of_coordinateDivergence
    (hcover : (⋃ i, (c i).innerSource) = univ) (u : U) (v : ι → E → Covector)
    (hu : ∀ i, ∀ᵐ q ∂(a).chartMeasure i, WithLp.ofLp (W1p.gradient (u.val i) q) = v i q)
    (hJ : ∀ i, DifferentiableOn ℝ (weightedSurfaceChartFlux c p.toReal g σ v i) (c i).domain)
    (R : ι → E → ℝ) (hR : ∀ i, ContinuousOn (R i) (c i).domain)
    (hdiv : ∀ i q, q ∈ (c i).domain →
      coordinateDivergence (weightedSurfaceChartFlux c p.toReal g σ v i) q = R i q)
    (L : U →L[ℝ] ℝ) (hL : ∀ w : U, L w = ∑ i, ∫ x,
      ρ i ((c i).coordinates.symm x) * R i x * W1p.value (w.val i) x ∂(a).chartMeasure i) :
    ∀ w : U, T w = 0 → Φ u.val w.val = - L w := by
  have hpReal : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hpTop
  obtain ⟨fields, hG, hwgt, hF⟩ := exists_surfaceGradientFields_ae c hc horient p.toReal hpReal
    g σ hσ (fun x => (hσpos x).le) ρ hρ
  let J := ((a).fieldFluxL hp hpTop fields u.val).comp ((a).compatibleSubmodule hpTop).subtypeL
  have hJread (w : U) : J w = Φ u.val w.val :=
    (a).fieldFluxL_apply_eq_metricFluxIntegral hp hpTop fields (part).metric
      (part).weighted hG hwgt hF u.val w.val
  have hsmooth (w : U) (hw : IsSmoothInteriorSection c hc horient hpTop w) :
      J w = - L w := by
    obtain ⟨ψ, hψ, hψc, hψI, hread⟩ := hw
    obtain ⟨W, hWsum, hW⟩ := exists_surfaceSupportedTestDecomposition c hc horient hpTop ρ hρ w hread
    have hφ (j : ι) : J (W j) = -(∫ q,
        ρ j ((c j).coordinates.symm q) * R j q * W1p.value (w.val j) q ∂(a).chartMeasure j) := by
      let φ := (ρ j : M → ℝ) * ψ
      have hφd : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ φ := (ρ j).contMDiff.mul hψ
      have hφs : tsupport φ ⊆ (c j).source := tsupport_mul_subset_left.trans (hρ j)
      have hφc : HasCompactSupport φ := hψc.mul_left
      have hφI : tsupport φ ⊆ (𝓡∂ 2).interior M := tsupport_mul_subset_right.trans hψI
      obtain ⟨θ, hθ, hθc, hθs, hθeq⟩ :=
        (c j).exists_coordinateTest_of_interior_supported (hc j) hφd hφc hφs hφI
      rw [hJread, surfaceFlux_eq_single_testDifferential c hc horient hp hpTop g σ hσ hσpos ρ hρ u (W j)
        v hu j hφd hφs (hW j)]
      have hEq : (∫ q in ((c j).domain : Set E),
          fderiv ℝ (φ ∘ (c j).coordinates.symm) q (weightedSurfaceChartFlux c p.toReal g σ v j q)) =
          ∫ q in ((c j).domain : Set E),
            fderiv ℝ θ q (weightedSurfaceChartFlux c p.toReal g σ v j q) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) (c j).domain.isOpen.measurableSet]
          with q hq
        have he : θ =ᶠ[𝓝 q] φ ∘ (c j).coordinates.symm :=
          ((c j).domain.isOpen.eventually_mem hq).mono fun _ hy => hθeq hy
        rw [he.fderiv_eq (𝕜 := ℝ)]
      rw [hEq, setIntegral_fderiv_eq_neg_mul_of_coordinateDivergence (c j).domain.isOpen
        (hJ j) (hR j) (hdiv j) hθ hθc hθs]
      apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards [hread j, ae_restrict_mem (μ := (volume : Measure E)) (c j).domain.isOpen.measurableSet]
        with q hv hq
      rw [hθeq hq, hv]
      change (ρ j ((c j).coordinates.symm q) * ψ ((c j).coordinates.symm q)) * R j q =
        ρ j ((c j).coordinates.symm q) * R j q * ψ ((c j).coordinates.symm q)
      ring
    calc
      J w = J (∑ j, W j) := congrArg J hWsum.symm
      _ = ∑ j, J (W j) := map_sum J _ _
      _ = - L w := by rw [hL]; simp_rw [hφ, Finset.sum_neg_distrib]
  intro w hw
  let B := J + L
  have hclosure : closure {z | IsSmoothInteriorSection c hc horient hpTop z} ⊆ B.ker :=
    closure_minimal (fun z hz => by
      change J z + L z = 0
      rw [hsmooth z hz, neg_add_cancel]) B.isClosed_ker
  have htest : w ∈ closure {z | IsSmoothInteriorSection c hc horient hpTop z} :=
    ker_surfaceBoundaryTraceL_eq_closure_smoothInteriorSection c hc horient hcover hp hpTop ▸ hw
  have hz : J w + L w = 0 := hclosure htest
  exact (hJread w).symm.trans (eq_neg_of_add_eq_zero_left hz)

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.surfaceWeak_of_coordinateDivergence
#print axioms PLaplaceGenus.DirichletHolder.surfaceWeak_forcing_of_coordinateDivergence
