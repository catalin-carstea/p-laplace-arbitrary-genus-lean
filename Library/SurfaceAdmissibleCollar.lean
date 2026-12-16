import ConductivityContinuity
import SurfaceEnergyData
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import SurfaceSmoothGradients
import SurfaceSmoothTraceValues
import SurfaceMultiplier
import Mathlib.Geometry.Manifold.PartitionOfUnity

open Filter Function Matrix MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped Manifold ContDiff ENNReal Gradient

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

set_option maxHeartbeats 1600000 in
/-- Smooth data compactly supported in an inner boundary patch extend to a smooth
surface function whose topological support stays in the prescribed open patch. -/
theorem exists_smooth_lift_supported_boundaryPatch
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {U : Set M} (hU : IsOpen U) (hUi : U ⊆ c.innerSource)
    {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hbU : MapsTo surfaceBoundaryModelPoint (tsupport b) (c.chart '' U)) :
    ∃ f : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f ∧ tsupport f ⊆ U ∧
      ∀ y ∈ c.innerBoundaryWindow, f (c.chart.symm (surfaceBoundaryModelPoint y)) = b y := by
  let K := c.chart.symm ∘ surfaceBoundaryModelPoint '' tsupport b
  have hUb : U ⊆ c.chart.source :=
    hUi.trans (c.innerSource_subset_source.trans c.source_subset)
  have hpT : MapsTo surfaceBoundaryModelPoint (tsupport b) c.chart.target := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hbU hy
    rw [← hxy]
    exact c.chart.map_source (hUb hx)
  have hK : IsCompact K := hbc.image_of_continuousOn
    (c.chart.symm.continuousOn.comp continuous_surfaceBoundaryModelPoint.continuousOn hpT)
  have hKU : K ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := hbU hy
    simpa only [Function.comp_apply, ← hxy, c.chart.left_inv (hUb hx)] using hx
  obtain ⟨V, hVo, hKV, hVU⟩ := hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.2 hKU)
  obtain ⟨ρ, hρ, _, hρsupp, hρK⟩ := exists_contMDiff_support_eq_eq_one_iff (I := 𝓡∂ 2)
    (n := ⊤) hVo hK.isClosed hKV
  let χ : ContDiffBump (c.center.val : ChartPlane) :=
    { rIn := c.radius / 2
      rOut := 3 * c.radius / 4
      rIn_pos := half_pos c.radius_pos
      rIn_lt_rOut := by linarith [c.radius_pos] }
  let η : ChartPlane → ℝ := fun q => χ q * b (q 1)
  let L : ChartPlane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  have hproj : ContDiff ℝ ∞ (fun q : ChartPlane => q 1) := by
    change ContDiff ℝ ∞ L
    exact L.contDiff
  have hη : ContDiff ℝ ∞ η := χ.contDiff.mul (hb.comp hproj)
  have hηsupp : tsupport η ⊆ ball c.center.val c.radius := by
    refine tsupport_mul_subset_left.trans ?_
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by change 3 * c.radius / 4 < c.radius; linarith [c.radius_pos])
  let β := c.source.indicator (η ∘ c.coordinates)
  obtain ⟨hβ, _⟩ := c.smooth_subordinate_ambientCutoff hc hη hηsupp
  refine ⟨ρ * β, hρ.mul hβ, tsupport_mul_subset_left.trans ?_, ?_⟩
  · change closure (Function.support ρ) ⊆ U
    rwa [hρsupp]
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := hy
    have hxsrc := c.source_subset (c.innerSource_subset_source hx)
    have heq : c.chart.symm (surfaceBoundaryModelPoint y) = x := by
      rw [← hxy, c.chart.left_inv hxsrc]
    have hxq : c.coordinates x = surfaceBoundaryLine y := congrArg Subtype.val hxy
    have hball : dist (c.coordinates x) c.center.val < c.radius / 2 :=
      (c.mem_innerSource_iff.1 hx).2
    have hβx : β x = b y := by
      rw [show β x = η (c.coordinates x) from indicator_of_mem (c.innerSource_subset_source hx) _]
      change χ (c.coordinates x) * b (c.coordinates x 1) = b y
      rw [χ.one_of_mem_closedBall (ball_subset_closedBall hball), one_mul, hxq]
      rw [surfaceBoundaryLine_tangent]
    rw [heq, Pi.mul_apply, hβx]
    by_cases hb₀ : b y = 0
    · rw [hb₀, mul_zero]
    · have hxK : x ∈ K := ⟨y, subset_tsupport b hb₀, heq⟩
      rw [(hρK x).mp hxK, one_mul]

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_smooth_lift_supported_boundaryPatch

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

theorem surfaceChartCovector_zero_of_notMem_tsupport
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M] (c : RelativelyCompactSurfaceChart M)
    (f : M → ℝ) (q : ChartPlane) (hq : c.coordinates.symm q ∉ tsupport f) :
    surfaceChartCovector f c q = 0 := by
  have hzero : f =ᶠ[𝓝 (c.coordinates.symm q)] (fun _ => (0 : ℝ)) :=
    notMem_tsupport_iff_eventuallyEq.mp hq
  have hD := hzero.mfderiv_eq (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))
  funext i
  change ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f (c.coordinates.symm q)).comp _)
    (EuclideanSpace.basisFun (Fin 2) ℝ i) = 0
  rw [hD, mfderiv_const]
  rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceChartCovector_zero_of_notMem_tsupport

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source x).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "a" => toSobolevChartFamily c hc horient
local notation "V₂" => SobolevChartFamily.compatibleSubmodule a (p := 2) ENNReal.ofNat_ne_top

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- A smooth section supported inside a patch where the background gradient
has a continuous nonzero representative has no variation on the background
critical set, and its partition-weighted conductivity density is integrable. -/
theorem smoothAtlasSection_subquadratic_admissible_of_support
    {U : Set M} {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (hfU : tsupport f ⊆ U)
    (v : ι → ChartPlane → Covector)
    (hvc : ∀ i, ContinuousOn (v i) ((c i).coordinateClosure ∩ (c i).coordinates.symm ⁻¹' U))
    (hnc : ∀ i x, x ∈ (c i).coordinateClosure → (c i).coordinates.symm x ∈ U → v i x ≠ 0)
    (u : (a).compatibleSubmodule (p := p) hpTop)
    (hgu : ∀ i, ∀ᵐ x ∂(a).chartMeasure i, (c i).coordinates.symm x ∈ U →
      WithLp.ofLp (W1p.gradient (u.1 i) x) = v i x)
    (z : V₂)
    (hz : ∀ i, W1p.value (z.1 i) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
      f ∘ (c i).coordinates.symm)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    (∀ i, ∀ᵐ x ∂(a).chartMeasure i, W1p.gradient (u.1 i) x = 0 → W1p.gradient (z.1 i) x = 0) ∧
    (∀ i, Integrable (fun x => part.weighted i x *
      (WithLp.ofLp (W1p.gradient (z.1 i) x) ⬝ᵥ conductivity p.toReal (part.metric i x)
        (WithLp.ofLp (W1p.gradient (u.1 i) x)) *ᵥ WithLp.ofLp (W1p.gradient (z.1 i) x)))
      ((a).chartMeasure i)) := by
  intro part
  have hgz := gradient_smoothAtlasSection_ae c hc horient ENNReal.ofNat_ne_top hf z hz
  constructor
  · intro i
    filter_upwards [hgu i, hgz i, ae_restrict_mem (c i).domain.isOpen.measurableSet] with x hux hzx hx hu₀
    have hxU : (c i).coordinates.symm x ∉ U := by
      intro h
      apply hnc i x ((c i).domain_subset_coordinateClosure (hc i) hx) h
      rw [← hux h, hu₀]
      rfl
    apply WithLp.ofLp_injective
    rw [hzx, surfaceChartCovector_zero_of_notMem_tsupport (c i) f x (fun hs => hxU (hfU hs))]
    rfl
  · intro i
    let d := c i
    let C := d.coordinateClosure
    let K := C ∩ d.coordinates.symm ⁻¹' tsupport f
    let Z (x : ChartPlane) := surfaceChartCovector f d x
    let Q (x : ChartPlane) := part.weighted i x *
      (Z x ⬝ᵥ conductivity p.toReal (g.coeff i x) (v i x) *ᵥ Z x)
    have hC := d.isCompact_coordinateClosure
    have hKC : K ⊆ C := inter_subset_left
    have hK : IsCompact K := hC.of_isClosed_subset
      (d.continuousOn_coordinateClosure_inverse.preimage_isClosed_of_isClosed
        hC.isClosed (isClosed_tsupport f)) hKC
    have hG : ContinuousOn (v i) K := (hvc i).mono (fun _ hx => ⟨hx.1, hfU hx.2⟩)
    have hZ : ContinuousOn Z K := (surfaceChartCovector_continuousOn f hf d (hc i)).mono hKC
    have hweight : ContinuousOn (part.weighted i) K :=
      (((ρ i).property.continuous.mul hσ).comp_continuousOn
        d.continuousOn_coordinateClosure_inverse).mono hKC
    have hcond : ContinuousOn (fun x => conductivity p.toReal (g.coeff i x) (v i x)) K :=
      continuousOn_conductivity_comp p.toReal ((g.continuousOn i).mono hKC) hG
        (fun x hx => g.posDef i x (hKC hx)) (fun x hx => hnc i x hx.1 (hfU hx.2))
    have hmulVec := (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn
      (hcond.prodMk hZ)
    have hdot := (continuous_fst.dotProduct continuous_snd).comp_continuousOn
      (hZ.prodMk hmulVec)
    have hQ : ContinuousOn Q K := hweight.mul hdot
    have hQint : Integrable (K.indicator Q) ((a).chartMeasure i) :=
      ((hQ.integrableOn_compact (μ := volume) hK).integrable_indicator hK.measurableSet).mono_measure
        Measure.restrict_le_self
    apply hQint.congr
    filter_upwards [hgu i, hgz i, ae_restrict_mem d.domain.isOpen.measurableSet] with x hux hzx hx
    change K.indicator Q x = part.weighted i x *
      (WithLp.ofLp (W1p.gradient (z.1 i) x) ⬝ᵥ conductivity p.toReal (g.coeff i x)
        (WithLp.ofLp (W1p.gradient (u.1 i) x)) *ᵥ WithLp.ofLp (W1p.gradient (z.1 i) x))
    rw [hzx]
    by_cases hxK : x ∈ K
    · rw [hux (hfU hxK.2)]
      exact indicator_of_mem hxK Q
    · have hxs : d.coordinates.symm x ∉ tsupport f := by
        intro hxs
        exact hxK ⟨d.domain_subset_coordinateClosure (hc i) hx, hxs⟩
      rw [indicator_of_notMem hxK, surfaceChartCovector_zero_of_notMem_tsupport d f x hxs,
        Matrix.mulVec_zero, dotProduct_zero, mul_zero]

end PLaplaceGenus

#print axioms PLaplaceGenus.smoothAtlasSection_subquadratic_admissible_of_support

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

/-- The local prescription and the support condition specify the function on the
entire boundary as the patch datum extended by zero. -/
theorem eqOn_boundaryPatchDatum
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {U : Set M} (hUi : U ⊆ c.innerSource) {f : M → ℝ} {b : ℝ → ℝ}
    (hfU : tsupport f ⊆ U)
    (hfb : ∀ y ∈ c.innerBoundaryWindow, f (c.chart.symm (surfaceBoundaryModelPoint y)) = b y) :
    EqOn f (U.indicator fun x => b ((c.chart x).val 1)) ((𝓡∂ 2).boundary M) := by
  intro x hx
  by_cases hxU : x ∈ U
  · have hxi := hUi hxU
    have hxsrc := c.source_subset (c.innerSource_subset_source hxi)
    have hB := (surfaceBoundaryPoint_iff_chart_zero hc hxsrc).mp hx
    have hpt := surfaceBoundaryModelPoint_tangent hB
    have hy : (c.chart x).val 1 ∈ c.innerBoundaryWindow := ⟨x, hxi, hpt.symm⟩
    rw [indicator_of_mem hxU]
    have h := hfb _ hy
    rwa [hpt, c.chart.left_inv hxsrc] at h
  · rw [indicator_of_notMem hxU]
    exact image_eq_zero_of_notMem_tsupport (fun hs => hxU (hfU hs))

set_option maxHeartbeats 1400000 in
/-- The selected patch datum is read in every boundary chart, using the
ordinary zero extension outside the patch. -/
theorem surfaceBoundaryTraceL_eq_boundaryPatchDatum
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source x).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (j : ι) {U : Set M} (hUj : U ⊆ (c j).innerSource)
    {f : M → ℝ} {b : ℝ → ℝ}
    (hf : Continuous f) (hfU : tsupport f ⊆ U)
    (hfb : ∀ y ∈ (c j).innerBoundaryWindow, f ((c j).chart.symm (surfaceBoundaryModelPoint y)) = b y)
    (z : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop)
    (hz : ∀ i, W1p.value (z.1 i) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
      f ∘ (c i).coordinates.symm) (i : ι) :
    ∀ᵐ y ∂volume.restrict (c i).innerBoundaryWindow,
      (boundaryTraceCoordinatesL (p := p) c hc
        (surfaceBoundaryTraceL c hc horient hp hpTop z) i : ℝ → ℝ) y =
        (U.indicator fun x => b ((((c j).chart x).val 1))) ((c i).chart.symm (surfaceBoundaryModelPoint y)) := by
  have htrace := surfaceBoundaryTraceL_eq_boundary_value_of_continuous c hc horient hp hpTop z hf hz i
  filter_upwards [htrace, ae_restrict_mem (c i).isOpen_innerBoundaryWindow.measurableSet] with y hy hyW
  obtain ⟨x, hxi, hxy⟩ := hyW
  have hxsrc := (c i).source_subset ((c i).innerSource_subset_source hxi)
  have hxB : (𝓡∂ 2).IsBoundaryPoint x := by
    apply (surfaceBoundaryPoint_iff_chart_zero (hc i) hxsrc).mpr
    rw [hxy]
    exact surfaceBoundaryLine_normal _
  have hx := (c j).eqOn_boundaryPatchDatum (hc j) hUj hfU hfb hxB
  rw [← hxy, (c i).chart.left_inv hxsrc] at hy ⊢
  exact hy.trans hx

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.eqOn_boundaryPatchDatum
#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.surfaceBoundaryTraceL_eq_boundaryPatchDatum

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source x).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "a" => toSobolevChartFamily c hc horient
local notation "V₂" => SobolevChartFamily.compatibleSubmodule a (p := 2) ENNReal.ofNat_ne_top

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Smooth patch test traces have admissible quadratic lifts when the background
gradient has a continuous nonzero representative in the patch. -/
theorem exists_surface_admissible_collar_lift
    (j : ι) {U : Set M} (hU : IsOpen U) (hUj : U ⊆ (c j).innerSource)
    {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hbU : MapsTo surfaceBoundaryModelPoint (tsupport b) ((c j).chart '' U))
    (v : ι → ChartPlane → Covector)
    (hvc : ∀ i, ContinuousOn (v i) ((c i).coordinateClosure ∩ (c i).coordinates.symm ⁻¹' U))
    (hnc : ∀ i x, x ∈ (c i).coordinateClosure → (c i).coordinates.symm x ∈ U → v i x ≠ 0)
    (u : (a).compatibleSubmodule (p := p) hpTop)
    (hgu : ∀ i, ∀ᵐ x ∂(a).chartMeasure i, (c i).coordinates.symm x ∈ U →
      WithLp.ofLp (W1p.gradient (u.1 i) x) = v i x)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    ∃ (f : M → ℝ) (z : V₂),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f ∧ tsupport f ⊆ U ∧
      (∀ y ∈ (c j).innerBoundaryWindow, f ((c j).chart.symm (surfaceBoundaryModelPoint y)) = b y) ∧
      (∀ i, W1p.value (z.1 i) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
        f ∘ (c i).coordinates.symm) ∧
      (∀ i, ∀ᵐ y ∂volume.restrict (c i).innerBoundaryWindow,
        (boundaryTraceCoordinatesL (p := 2) c hc
          (surfaceBoundaryTraceL c hc horient (p := 2) (by norm_num) ENNReal.ofNat_ne_top z) i : ℝ → ℝ) y =
          (U.indicator fun x => b ((c j).chart x |>.val 1))
            ((c i).chart.symm (surfaceBoundaryModelPoint y))) ∧
      (∀ i, ∀ᵐ x ∂(a).chartMeasure i, W1p.gradient (u.1 i) x = 0 → W1p.gradient (z.1 i) x = 0) ∧
      (∀ i, Integrable (fun x => part.weighted i x *
        (WithLp.ofLp (W1p.gradient (z.1 i) x) ⬝ᵥ conductivity p.toReal (part.metric i x)
          (WithLp.ofLp (W1p.gradient (u.1 i) x)) *ᵥ WithLp.ofLp (W1p.gradient (z.1 i) x)))
        ((a).chartMeasure i)) := by
  intro part
  obtain ⟨f, hf, hfU, hfb⟩ := (c j).exists_smooth_lift_supported_boundaryPatch (hc j) hU hUj hb hbc hbU
  obtain ⟨z, hz, _⟩ := existsUnique_smoothAtlasSection c hc horient (p := 2) ENNReal.ofNat_ne_top hf
  refine ⟨f, z, hf, hfU, hfb, hz, ?_, ?_⟩
  · exact surfaceBoundaryTraceL_eq_boundaryPatchDatum
      c hc horient (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top j hUj
      hf.continuous hfU hfb z hz
  · exact smoothAtlasSection_subquadratic_admissible_of_support
      c hc horient hpTop hf hfU v hvc hnc u hgu z hz g σ hσ ρ hρ

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surface_admissible_collar_lift
