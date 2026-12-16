import SurfaceStokesHalfPlane
import SurfaceLocalFlux
import SurfaceQuadraticDensity
import SmoothSurfaceMetricExistence
import SurfaceInverseUniquenessInterface

/-!
# Green identity for the surface density flux

For a smooth conductivity density `C` and smooth functions `u, w` on the
compact bordered surface, with `u` solving `div(C∇u) = 0` in every chart
interior, the weak flux `surfaceDensityFlux C ρ u w` is the boundary pairing
`-∑ₖ ∫ (ρₖ w)(0, y) (Cₖ ∇uₖ)₀(0, y) dy` over the flat faces of the charts.
The first coordinate of `chartProductCoordinates` is the inward normal.

We also record the symmetry of `surfaceDensityFlux`.
-/

open Set MeasureTheory TopologicalSpace Matrix TauCeti Filter Metric
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := (2 : ℝ≥0∞)) a
  (ENNReal.ofNat_ne_top : (2 : ℝ≥0∞) ≠ ⊤)

private theorem symm_pairing {C : Mat₂} (hC : C.PosDef) (x y : Covector) :
    x ⬝ᵥ C *ᵥ y = y ⬝ᵥ C *ᵥ x := by
  have hT : Cᵀ = C := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hC.isHermitian
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hT]

/-- **Symmetry of the density flux.** A positive definite density is
symmetric, so the weak flux is symmetric in its two arguments. -/
theorem surfaceDensityFlux_comm (C : SurfaceConductivityDensity c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (u w : (toSobolevChartFamily c hc horient).Sections (p := 2)) :
    surfaceDensityFlux hc horient C ρ u w = surfaceDensityFlux hc horient C ρ w u := by
  unfold surfaceDensityFlux
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) (c i).domain.isOpen.measurableSet] with q hq
  rw [symm_pairing (C.posDef i q ((c i).domain_subset_coordinateClosure (hc i) hq))]

/-- The density flux of two smooth functions, written with their classical
chart covectors. -/
def smoothSurfaceDensityFlux (C : SurfaceConductivityDensity c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (u w : M → ℝ) : ℝ :=
  ∑ i, ∫ q in ((c i).domain : Set ChartPlane), ρ i ((c i).coordinates.symm q) *
    (surfaceChartCovector w (c i) q ⬝ᵥ C.coeff i q *ᵥ surfaceChartCovector u (c i) q)

include hc in
/-- The weak flux of the Sobolev sections of smooth functions is their
classical flux. -/
theorem surfaceDensityFlux_eq_smooth (C : SurfaceConductivityDensity c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) {u w : M → ℝ}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w)
    (u' w' : V)
    (hu' : ∀ i, (W1p.value (u'.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
      u ∘ (c i).coordinates.symm)
    (hw' : ∀ i, (W1p.value (w'.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
      w ∘ (c i).coordinates.symm) :
    surfaceDensityFlux hc horient C ρ u'.1 w'.1 = smoothSurfaceDensityFlux C ρ u w := by
  have gu := gradient_smoothAtlasSection_ae c hc horient (p := 2) ENNReal.ofNat_ne_top hu u' hu'
  have gw := gradient_smoothAtlasSection_ae c hc horient (p := 2) ENNReal.ofNat_ne_top hw w' hw'
  unfold surfaceDensityFlux smoothSurfaceDensityFlux
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [gu i, gw i] with q hqu hqw
  rw [hqu, hqw]

section Helpers

variable (c)

omit [Fintype ι] in
include hc in
theorem integrableOn_domain_of_continuousOn_coordinateClosure {f : ChartPlane → ℝ} (i : ι)
    (hf : ContinuousOn f (c i).coordinateClosure) :
    IntegrableOn f ((c i).domain : Set ChartPlane) :=
  (hf.integrableOn_compact (c i).isCompact_coordinateClosure).mono_set
    ((c i).domain_subset_coordinateClosure (hc i))

omit [Fintype ι] in
include hc in
theorem continuousOn_weighted_densityPairing (C : SurfaceConductivityDensity c)
    (θ : M → ℝ) (hθ : Continuous θ) {f u : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) (i : ι) :
    ContinuousOn (fun q => θ ((c i).coordinates.symm q) *
      (surfaceChartCovector f (c i) q ⬝ᵥ C.coeff i q *ᵥ surfaceChartCovector u (c i) q))
      (c i).coordinateClosure := by
  have hm : Continuous (fun p : Covector × Mat₂ × Covector => p.1 ⬝ᵥ p.2.1 *ᵥ p.2.2) :=
    continuous_fst.dotProduct (continuous_snd.fst.matrix_mulVec continuous_snd.snd)
  have h3 : ContinuousOn (fun q => (surfaceChartCovector f (c i) q, C.coeff i q,
      surfaceChartCovector u (c i) q)) (c i).coordinateClosure :=
    (surfaceChartCovector_continuousOn f hf (c i) (hc i)).prodMk
      ((C.continuousOn i).prodMk (surfaceChartCovector_continuousOn u hu (c i) (hc i)))
  have hp := hm.comp_continuousOn h3
  have hθc : ContinuousOn (fun q => θ ((c i).coordinates.symm q)) (c i).coordinateClosure :=
    hθ.comp_continuousOn (c i).continuousOn_coordinateClosure_inverse
  exact hθc.mul hp

omit [T2Space M] [Fintype ι] in
include hc in
theorem surfaceChartCovector_eq_fderiv {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    {i : ι} {q : ChartPlane} (hq : q ∈ (c i).domain) (l : Fin 2) :
    surfaceChartCovector f (c i) q l =
      fderiv ℝ (f ∘ (c i).coordinates.symm) q (EuclideanSpace.single l 1) := by
  rw [(c i).fderiv_coordinateWeight_eq_surfaceChartDifferential (hc i) hf hq]
  simp [surfaceChartCovector, EuclideanSpace.basisFun_apply]

omit [Fintype ι] in
include hc in
theorem differentiableAt_coordinateReading {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    {i : ι} {q : ChartPlane} (hq : q ∈ (c i).domain) :
    DifferentiableAt ℝ (f ∘ (c i).coordinates.symm) q :=
  (((c i).coordinateWeight_contDiffOn_bounds (hc i) hf).1.differentiableOn (by simp)).differentiableAt
    ((c i).domain.isOpen.mem_nhds hq)

include hc in
/-- The chart covector of `w` is the sum of the chart covectors of the
partition pieces `ρₖ w`. -/
theorem surfaceChartCovector_eq_sum_partition
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) {w : M → ℝ}
    (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w) {i : ι} {q : ChartPlane} (hq : q ∈ (c i).domain) :
    surfaceChartCovector w (c i) q =
      ∑ k, surfaceChartCovector (fun x => ρ k x * w x) (c i) q := by
  have hψ (k : ι) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => ρ k x * w x) :=
    (ρ k).contMDiff.mul hw
  have hfun : w ∘ (c i).coordinates.symm =
      ∑ k, (fun x => ρ k x * w x) ∘ (c i).coordinates.symm := by
    funext q
    simp only [Function.comp_apply, Finset.sum_apply]
    rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one (mem_univ _), one_mul]
  funext l
  rw [Finset.sum_apply, surfaceChartCovector_eq_fderiv c hc hw hq, hfun,
    fderiv_sum (fun k _ => differentiableAt_coordinateReading c hc (hψ k) hq),
    _root_.sum_apply]
  exact Finset.sum_congr rfl fun k _ => (surfaceChartCovector_eq_fderiv c hc (hψ k) hq l).symm

end Helpers

include hc in
/-- The smooth flux is additive over the partition pieces `ρₖ w` of `w`. -/
theorem smoothSurfaceDensityFlux_eq_sum_partition (C : SurfaceConductivityDensity c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) {u w : M → ℝ}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w) :
    smoothSurfaceDensityFlux C ρ u w =
      ∑ k, smoothSurfaceDensityFlux C ρ u (fun x => ρ k x * w x) := by
  have hψ (k : ι) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => ρ k x * w x) :=
    (ρ k).contMDiff.mul hw
  unfold smoothSurfaceDensityFlux
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_finsetSum _ fun k _ => integrableOn_domain_of_continuousOn_coordinateClosure c hc i
    (continuousOn_weighted_densityPairing c hc C (ρ i) (ρ i).contMDiff.continuous (hψ k) hu i)]
  refine setIntegral_congr_fun (c i).domain.isOpen.measurableSet fun q hq => ?_
  rw [surfaceChartCovector_eq_sum_partition c hc ρ hw hq, sum_dotProduct,
    Finset.mul_sum]

set_option maxHeartbeats 1000000 in
/-- **Single-chart flux.** If `ψ` is smooth with topological support in the
source of chart `k`, the density flux against its Sobolev section is the
unpartitioned classical flux integral in chart `k`. -/
theorem surfaceDensityFlux_eq_single_chart [CompactSpace M] (C : SurfaceConductivityDensity c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {u ψ : M → ℝ} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) (hψ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ψ)
    (k : ι) (hψs : tsupport ψ ⊆ (c k).source) (u' v' : V)
    (hu' : ∀ i, (W1p.value (u'.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
      u ∘ (c i).coordinates.symm)
    (hv' : ∀ i, (W1p.value (v'.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
      ψ ∘ (c i).coordinates.symm) :
    surfaceDensityFlux hc horient C ρ u'.1 v'.1 =
      ∫ q in ((c k).domain : Set ChartPlane),
        surfaceChartCovector ψ (c k) q ⬝ᵥ C.coeff k q *ᵥ surfaceChartCovector u (c k) q := by
  obtain ⟨g, -⟩ := exists_smooth_surfaceMetricInCharts (c := c) hc
  obtain ⟨σ, hσc, hσpos, hσ⟩ := exists_surfaceDensityWeight hc horient C ρ hρ
  have hs := smoothAtlasSection_gradient_supported_in_chart hc horient (p := 2)
    ENNReal.ofNat_ne_top k hψ hψs v' hv'
  have h1 := surface_metricFlux_eq_single_chart_of_gradient_supported hc horient (p := 2)
    (by norm_num) ENNReal.ofNat_ne_top (C.realizingMetric hc horient g) σ hσc
    (fun x => (hσpos x).le) ρ hρ u' v' k hs
  have h2 := surfaceDensityFlux_eq_quadraticMetricFlux hc horient C g hσ ρ u'.1 v'.1
  rw [← h2]
  refine h1.trans ?_
  have gu := gradient_smoothAtlasSection_ae c hc horient (p := 2) ENNReal.ofNat_ne_top hu u' hu'
  have gv := gradient_smoothAtlasSection_ae c hc horient (p := 2) ENNReal.ofNat_ne_top hψ v' hv'
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) (c k).domain.isOpen.measurableSet, gu k, gv k]
    with q hq hqu hqv
  have hq' := (c k).domain_subset_coordinateClosure (hc k) hq
  rw [hσ k q hq, hqu, hqv]
  change Real.sqrt (C.coeff k q).det *
      fluxPair _ (linearDensityMetric (g.coeff k q) (C.coeff k q)) _ _ = _
  norm_num only [ENNReal.toReal_ofNat]
  exact weighted_fluxPair_two_linearDensityMetric (g.posDef k q hq') (C.posDef k q hq') _ _

omit [Fintype ι] in
include hc in
set_option maxHeartbeats 1000000 in
/-- **Chart Green identity for the density equation.** If `u` solves
`div(Cₖ ∇uₖ) = 0` in the open half-ball of chart `k`, and `ψ` is smooth with
topological support in the source of chart `k`, then the chart flux is the
boundary pairing over the flat face, with the inward normal first. -/
theorem chart_densityFlux_eq_boundary [CompactSpace M] (C : SurfaceConductivityDensity c)
    (hC : C.IsSmooth c) {u ψ : M → ℝ}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) (hψ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ψ)
    (k : ι) (hψs : tsupport ψ ⊆ (c k).source)
    (hdiv : ∀ q ∈ (c k).domain,
      chartDivergence (fun x => C.coeff k x *ᵥ surfaceChartCovector u (c k) x) q = 0) :
    (∫ q in ((c k).domain : Set ChartPlane),
        surfaceChartCovector ψ (c k) q ⬝ᵥ C.coeff k q *ᵥ surfaceChartCovector u (c k) q) =
      -∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius},
        ψ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          (C.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
            surfaceChartCovector u (c k) (chartProductCoordinates.symm (0, y))) 0 := by
  let U : Set ChartPlane := ball (c k).center.val (c k).radius
  let Φ : ChartPlane → Covector := fun x => C.coeff k x *ᵥ surfaceChartCovector u (c k) x
  have hdom : ((c k).domain : Set ChartPlane) = U ∩ {q | 0 < q 0} := rfl
  have hmem (q : ChartPlane) (hq : q ∈ U) (h0 : 0 ≤ q 0) :
      ∃ x ∈ (c k).source, (c k).coordinates x = q := by
    let z : EuclideanHalfSpace 2 := ⟨q, h0⟩
    have hz : z ∈ (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) ⁻¹'
        ball (c k).center.val (c k).radius := hq
    have hzt := (c k).closedBall_subset_target (ball_subset_closedBall hz)
    refine ⟨(c k).chart.symm z, ⟨z, hz, rfl⟩, ?_⟩
    change (𝓡∂ 2) ((c k).chart ((c k).chart.symm z)) = q
    rw [(c k).chart.right_inv hzt]
    rfl
  have hleft (x : M) (hx : x ∈ (c k).source) :
      (c k).coordinates.symm ((c k).coordinates x) = x :=
    (c k).coordinates.left_inv (by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c k).source_subset hx)
  have hsub : U ∩ {q | 0 ≤ q 0} ⊆ (c k).coordinateClosure := by
    rintro q ⟨hq, h0⟩
    obtain ⟨x, hx, rfl⟩ := hmem q hq h0
    exact ⟨x, subset_closure hx, rfl⟩
  let K : Set ChartPlane := (c k).coordinates '' tsupport ψ
  have hK : IsCompact K :=
    (isClosed_tsupport ψ).isCompact.image_of_continuousOn
      ((c k).chart.continuousOn_extend.mono (by
        rw [OpenPartialHomeomorph.extend_source]; exact hψs.trans (c k).source_subset))
  have hKU : K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hψs hx
    have hzt := (c k).closedBall_subset_target (ball_subset_closedBall hz)
    change (𝓡∂ 2) ((c k).chart ((c k).chart.symm z)) ∈ U
    rw [(c k).chart.right_inv hzt]
    exact hz
  have hvK : ∀ q ∈ U, 0 ≤ q 0 → q ∉ K → (ψ ∘ (c k).coordinates.symm) q = 0 := by
    intro q hq h0 hqK
    obtain ⟨x, hx, rfl⟩ := hmem q hq h0
    rw [Function.comp_apply, hleft x hx]
    exact image_eq_zero_of_notMem_tsupport fun h => hqK ⟨x, h, rfl⟩
  have hv : ContinuousOn (ψ ∘ (c k).coordinates.symm) (U ∩ {q | 0 ≤ q 0}) :=
    (hψ.continuous.comp_continuousOn (c k).continuousOn_coordinateClosure_inverse).mono hsub
  have hm : Continuous (fun p : Mat₂ × Covector => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have h2 : ContinuousOn (fun x => (C.coeff k x, surfaceChartCovector u (c k) x))
      (c k).coordinateClosure :=
    (C.continuousOn k).prodMk (surfaceChartCovector_continuousOn u hu (c k) (hc k))
  have hΦc := hm.comp_continuousOn h2
  have hΦd : ∀ q ∈ U, 0 < q 0 → ∀ l, DifferentiableAt ℝ (fun x => Φ x l) q := by
    intro q hq h0 l
    have hqd : q ∈ (c k).domain := ⟨hq, h0⟩
    have hn : ((c k).domain : Set ChartPlane) ∈ 𝓝 q := (c k).domain.isOpen.mem_nhds hqd
    have hncl : (c k).coordinateClosure ∈ 𝓝 q :=
      mem_of_superset hn ((c k).domain_subset_coordinateClosure (hc k))
    have hev : (fun x => Φ x l) =ᶠ[𝓝 q] fun x => ∑ m : Fin 2, C.coeff k x l m *
        fderiv ℝ (u ∘ (c k).coordinates.symm) x (EuclideanSpace.single m 1) := by
      filter_upwards [hn] with x hx
      simp only [Φ, mulVec, dotProduct, surfaceChartCovector_eq_fderiv c hc hu hx]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have hCd (m : Fin 2) : DifferentiableAt ℝ (fun x => C.coeff k x l m) q :=
      ((hC k l m).differentiableOn (by simp) q
        ((c k).domain_subset_coordinateClosure (hc k) hqd)).differentiableAt hncl
    have hud : ContDiffAt ℝ ∞ (u ∘ (c k).coordinates.symm) q :=
      ((c k).coordinateWeight_contDiffOn_bounds (hc k) hu).1.contDiffAt hn
    have hfd : DifferentiableAt ℝ (fderiv ℝ (u ∘ (c k).coordinates.symm)) q :=
      (hud.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
    exact DifferentiableAt.fun_sum fun m _ =>
      (hCd m).mul (hfd.clm_apply (differentiableAt_const _))
  have hUH : MeasurableSet (U ∩ {q : ChartPlane | 0 < q 0}) :=
    (c k).domain.isOpen.measurableSet
  have hint₁ : IntegrableOn (fun q => surfaceChartCovector ψ (c k) q ⬝ᵥ Φ q)
      (U ∩ {q | 0 < q 0}) := by
    have h := integrableOn_domain_of_continuousOn_coordinateClosure c hc k
      (continuousOn_weighted_densityPairing c hc C (fun _ => (1 : ℝ)) continuous_const hψ hu k)
    exact h.congr_fun (fun q _ => by simp [Φ]) hUH
  have hint₂ : IntegrableOn (fun q => (ψ ∘ (c k).coordinates.symm) q * chartDivergence Φ q)
      (U ∩ {q | 0 < q 0}) :=
    (integrableOn_zero (μ := volume)).congr_fun
      (fun q hq => by rw [show chartDivergence Φ q = 0 from hdiv q hq, mul_zero]) hUH
  have hgreen := chartHalfBall_green_of_gradient isOpen_ball hK hKU
    (ψ ∘ (c k).coordinates.symm) Φ (surfaceChartCovector ψ (c k)) hvK hv
    (hΦc.mono hsub)
    (fun q hq h0 => differentiableAt_coordinateReading c hc hψ (show q ∈ (c k).domain from ⟨hq, h0⟩))
    hΦd
    (fun q hq h0 l => (surfaceChartCovector_eq_fderiv c hc hψ
      (show q ∈ (c k).domain from ⟨hq, h0⟩) l).symm)
    hint₁ hint₂
  have hzero : (∫ q in U ∩ {q | 0 < q 0}, (ψ ∘ (c k).coordinates.symm) q * chartDivergence Φ q) = 0 := by
    rw [setIntegral_congr_fun hUH (g := fun _ => (0 : ℝ))
        (fun q hq => by rw [show chartDivergence Φ q = 0 from hdiv q hq, mul_zero]),
      integral_zero]
  rw [hzero, add_zero] at hgreen
  exact hgreen

include hc horient in
/-- **Green identity for the smooth density flux.** If `u` solves the
density equation `div(Cₖ ∇uₖ) = 0` in every open chart half-ball, the smooth
flux against `w` is the boundary pairing of the partition pieces `ρₖ w`
with the normal currents `(Cₖ ∇uₖ)₀` on the flat chart faces. The first
coordinate of `chartProductCoordinates` is the inward normal. -/
theorem smoothSurfaceDensityFlux_eq_boundaryPairing [CompactSpace M]
    (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {u w : M → ℝ} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w)
    (hdiv : ∀ k, ∀ q ∈ (c k).domain,
      chartDivergence (fun x => C.coeff k x *ᵥ surfaceChartCovector u (c k) x) q = 0) :
    smoothSurfaceDensityFlux C ρ u w =
      -∑ k, ∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius},
        ρ k ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          w ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          (C.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
            surfaceChartCovector u (c k) (chartProductCoordinates.symm (0, y))) 0 := by
  have hψ (k : ι) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => ρ k x * w x) :=
    (ρ k).contMDiff.mul hw
  obtain ⟨u', hu', -⟩ := existsUnique_smoothAtlasSection c hc horient (p := 2)
    ENNReal.ofNat_ne_top hu
  rw [smoothSurfaceDensityFlux_eq_sum_partition hc C ρ hu hw, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨v', hv', -⟩ := existsUnique_smoothAtlasSection c hc horient (p := 2)
    ENNReal.ofNat_ne_top (hψ k)
  have hψs : tsupport (fun x => ρ k x * w x) ⊆ (c k).source :=
    (tsupport_mul_subset_left).trans (hρ k)
  rw [← surfaceDensityFlux_eq_smooth hc horient C ρ hu (hψ k) u' v' hu' hv',
    surfaceDensityFlux_eq_single_chart hc horient C ρ hρ hu (hψ k) k hψs u' v' hu' hv',
    chart_densityFlux_eq_boundary hc C hC hu (hψ k) k hψs (hdiv k)]

/-- **Green identity for the surface density flux.** For smooth `u, w` with
Sobolev sections `u', w'`, if `u` solves `div(Cₖ ∇uₖ) = 0` in every open chart
half-ball, then the weak flux is a boundary pairing: it depends on `w` only
through its boundary values. -/
theorem surfaceDensityFlux_eq_boundaryPairing [CompactSpace M]
    (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {u w : M → ℝ} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w)
    (u' w' : V)
    (hu' : ∀ i, (W1p.value (u'.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
      u ∘ (c i).coordinates.symm)
    (hw' : ∀ i, (W1p.value (w'.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
      w ∘ (c i).coordinates.symm)
    (hdiv : ∀ k, ∀ q ∈ (c k).domain,
      chartDivergence (fun x => C.coeff k x *ᵥ surfaceChartCovector u (c k) x) q = 0) :
    surfaceDensityFlux hc horient C ρ u'.1 w'.1 =
      -∑ k, ∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius},
        ρ k ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          w ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          (C.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
            surfaceChartCovector u (c k) (chartProductCoordinates.symm (0, y))) 0 := by
  rw [surfaceDensityFlux_eq_smooth hc horient C ρ hu hw u' w' hu' hw']
  exact smoothSurfaceDensityFlux_eq_boundaryPairing hc horient C hC ρ hρ hu hw hdiv

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDensityFlux_comm
#print axioms PLaplaceGenus.surfaceDensityFlux_eq_smooth
#print axioms PLaplaceGenus.smoothSurfaceDensityFlux_eq_sum_partition
#print axioms PLaplaceGenus.surfaceDensityFlux_eq_single_chart
#print axioms PLaplaceGenus.chart_densityFlux_eq_boundary
#print axioms PLaplaceGenus.smoothSurfaceDensityFlux_eq_boundaryPairing
#print axioms PLaplaceGenus.surfaceDensityFlux_eq_boundaryPairing
