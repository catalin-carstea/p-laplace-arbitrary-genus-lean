import SurfaceChartLift
import SurfaceSupportedSection
import SurfaceBoundaryWindowLift
import SurfaceBoundaryPartitionTransport
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open Function MeasureTheory Set Metric TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Gradient

namespace PLaplaceGenus

namespace RelativelyCompactSurfaceChart

private abbrev H := normalHalfSpace (E := ℝ) 0

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- The boundary part of a surface patch in the tangential chart coordinate. -/
noncomputable def boundaryPatch (c : RelativelyCompactSurfaceChart M) (S : Set M) : Set ℝ :=
  surfaceBoundaryModelPoint ⁻¹' (c.chart '' S)

omit [T2Space M] in
private theorem exists_normalOpen_patch (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {S : Set M} (hS : IsOpen S) (hSc : S ⊆ c.innerSource) :
    ∃ O : Set NormalPlane, IsOpen O ∧
      ({y : ℝ | WithLp.toLp 2 (0, y) ∈ O} = c.boundaryPatch S) ∧
      ∀ w ∈ (H : Set NormalPlane) ∩ O, ∃ x ∈ S,
        x ∈ (𝓡∂ 2).interior M ∧ c.coordinates x = chartToNormalPlane.symm w ∧
          w ∈ closedBall (chartToNormalPlane c.center.val) (c.radius / 2) := by
  let i := chartToNormalPlane
  let V := c.chart '' S
  have hV : IsOpen V := c.chart.isOpen_image_of_subset_source hS
    (hSc.trans (c.innerSource_subset_source.trans c.source_subset))
  obtain ⟨O', hO', hpre⟩ := isOpen_induced_iff.1 hV
  let O := i.symm ⁻¹' O'
  refine ⟨O, hO'.preimage i.symm.continuous, ?_, ?_⟩
  · ext y
    change i.symm (WithLp.toLp 2 (0, y)) ∈ O' ↔ surfaceBoundaryModelPoint y ∈ V
    rw [← chartToNormalPlane_boundary, i.symm_apply_apply, ← hpre]
    rfl
  · intro w hw
    have hpos : 0 < (i.symm w) 0 := by
      change 0 < (i (i.symm w)).fst
      rw [i.apply_symm_apply]
      exact hw.1
    let q : EuclideanHalfSpace 2 := ⟨i.symm w, le_of_lt hpos⟩
    have hq : q ∈ V := by rw [← hpre]; exact hw.2
    obtain ⟨x, hx, hxq⟩ := hq
    have hxC := c.mem_innerSource_iff.1 (hSc hx)
    have hqx : c.coordinates x = i.symm w := congrArg Subtype.val hxq
    refine ⟨x, hx, ?_, hqx, ?_⟩
    · change (𝓡∂ 2).IsInteriorPoint x
      rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint, surfaceBoundaryPoint_iff_chart_zero hc hxC.1]
      change (c.coordinates x) 0 ≠ 0
      rw [hqx]
      exact hpos.ne'
    · rw [mem_closedBall, ← i.apply_symm_apply w, ← hqx, i.dist_map]
      exact hxC.2.le

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
private theorem coordinates_left_inv_of_innerSource (c : RelativelyCompactSurfaceChart M)
    {x : M} (hx : x ∈ c.innerSource) : c.coordinates.symm (c.coordinates x) = x := by
  apply c.coordinates.left_inv
  simpa only [coordinates, OpenPartialHomeomorph.extend_source] using
    c.source_subset (c.innerSource_subset_source hx)

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
private theorem boundaryPatch_subset_overlap (c d : RelativelyCompactSurfaceChart M)
    {S : Set M} (hSc : S ⊆ c.innerSource) (hSd : S ⊆ d.source) :
    c.boundaryPatch S ⊆ surfaceBoundaryOverlap c.chart d.chart := by
  rintro y ⟨x, hx, heq⟩
  have hxC := c.source_subset (c.innerSource_subset_source (hSc hx))
  have hxD := d.source_subset (hSd hx)
  refine mem_surfaceBoundaryOverlap_iff.2 ⟨?_, ?_⟩
  · rw [← heq]
    exact c.chart.map_source hxC
  · rw [← heq, c.chart.left_inv hxC]
    exact hxD

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
private theorem chart_ae_comp_normalDomain (c : RelativelyCompactSurfaceChart M)
    {f g : NormalPlane → ℝ} (h : f =ᵐ[volume.restrict (c.normalDomain : Set NormalPlane)] g) :
    f ∘ chartToNormalPlane =ᵐ[volume.restrict (c.domain : Set ChartPlane)] g ∘ chartToNormalPlane := by
  let i := chartToNormalPlane.toAffineIsometryEquiv
  have hi : MeasurePreserving (⇑i) (volume.restrict (c.domain : Set ChartPlane))
      (volume.restrict (c.normalDomain : Set NormalPlane)) :=
    c.domain_eq_preimage_normalDomain ▸ i.measurePreserving.restrict_preimage c.normalDomain.isOpen.measurableSet
  exact hi.quasiMeasurePreserving.ae_eq_comp h

set_option maxHeartbeats 950000 in
omit [T2Space M] in
/-- If a chart section vanishes on an open part of the inner source, its
fractional trace vanishes on the boundary part of that patch. -/
theorem chartFractionalTraceL_zero_on_patch (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {S : Set M} (hS : IsOpen S) (hSc : S ⊆ c.innerSource)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (a : W1p volume c.domain p)
    (ha : ∀ᵐ q ∂(volume.restrict (c.domain : Set ChartPlane)),
      c.coordinates.symm q ∈ S → W1p.value a q = 0) :
    ∀ᵐ y ∂(volume.restrict (c.boundaryPatch S)), (c.chartFractionalTraceL hp hpTop a).1.1 y = 0 := by
  let i := chartToNormalPlane
  obtain ⟨O, hO, hOeq, hgeo⟩ := c.exists_normalOpen_patch hc hS hSc
  have hi : MeasurePreserving (⇑i.symm) volume volume := i.symm.toAffineIsometryEquiv.measurePreserving
  have ha' := (ae_restrict_iff' c.domain.isOpen.measurableSet).1 ha
  have hl : ∀ᵐ w ∂(volume.restrict (H : Set NormalPlane)), w ∈ O →
      W1p.value (c.normalLocalizationInnerL p a) w = 0 := by
    filter_upwards [c.value_normalLocalizationInnerL_ae a,
      ae_restrict_of_ae (s := (H : Set NormalPlane)) (hi.quasiMeasurePreserving.ae ha'),
      ae_restrict_mem H.isOpen.measurableSet] with w hw₀ hw₁ hwH hwO
    obtain ⟨x, hx, hxI, hq, hwB⟩ := hgeo w ⟨hwH, hwO⟩
    have hqD : i.symm w ∈ (c.domain : Set ChartPlane) := by
      rw [← c.coordinates_image_source_interior hc]
      exact ⟨x, ⟨c.innerSource_subset_source (hSc hx), hxI⟩, hq⟩
    refine (hw₀ hwB).trans (hw₁ hqD ?_)
    rw [← hq, c.coordinates_left_inv_of_innerSource (hSc hx)]
    exact hx
  have hz : ∀ᵐ w ∂(volume.restrict (H : Set NormalPlane)),
      W1p.value (0 : W1p (volume : Measure NormalPlane) H p) w = 0 := by
    have h₀ : W1p.value (0 : W1p (volume : Measure NormalPlane) H p) = 0 :=
      (W1p.valueL (mu := (volume : Measure NormalPlane)) (Omega := H) (p := p)).map_zero
    rw [h₀]
    exact Lp.coeFn_zero ℝ p (volume.restrict (H : Set NormalPlane))
  have hc' : ∀ᵐ w ∂(volume.restrict (H : Set NormalPlane)), w ∈ O →
      W1p.value (c.normalLocalizationInnerL p a) w =
        W1p.value (0 : W1p (volume : Measure NormalPlane) H p) w := by
    filter_upwards [hl, hz] with w hw hz hwO
    exact (hw hwO).trans hz.symm
  have heq := halfSpaceTrace_ae_eq_of_values_open hpTop hO hc'
  rw [hOeq] at heq
  have hzero : ∀ᵐ y ∂(volume : Measure ℝ),
      W1p.halfSpaceTrace hpTop 0 (0 : W1p (volume : Measure NormalPlane) H p) y = 0 := by
    rw [map_zero]
    exact Lp.coeFn_zero (μ := (volume : Measure ℝ)) (E := ℝ) (p := p)
  filter_upwards [heq, ae_restrict_of_ae (s := c.boundaryPatch S) hzero] with y hy hzy
  exact hy.trans hzy

set_option maxHeartbeats 1250000 in
omit [T2Space M] in
/-- An overlap equality between chart values and a target half-space section
passes to traces on the patch inside the source inner window. -/
theorem chartFractionalTraceL_eq_on_overlap_patch (c d : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ q ∈ (c.coordinateChange d).source,
      0 < (fderivWithin ℝ (c.coordinateChange d) (c.coordinateChange d).source q).det)
    {S : Set M} (hS : IsOpen S) (hSc : S ⊆ c.innerSource) (hSd : S ⊆ d.source)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (a : W1p volume c.domain p) (v : W1p (volume : Measure NormalPlane) H p)
    (ha : ∀ᵐ q ∂(volume.restrict (c.overlapInterior d)),
      W1p.value a q = W1p.value v (chartToNormalPlane (c.coordinateChange d q))) :
    ∀ᵐ y ∂(volume.restrict (c.boundaryPatch S)), (c.chartFractionalTraceL hp hpTop a).1.1 y =
      W1p.halfSpaceTrace hpTop 0 v (surfaceBoundaryTransition c.chart d.chart y) := by
  let i := chartToNormalPlane
  obtain ⟨O, hO, hOeq, hgeo⟩ := c.exists_normalOpen_patch hc hS hSc
  have hi : MeasurePreserving (⇑i.symm) volume volume := i.symm.toAffineIsometryEquiv.measurePreserving
  have ha' := (ae_restrict_iff' (c.isOpen_overlapInterior d hc).measurableSet).1 ha
  have huv : ∀ᵐ w ∂(volume.restrict ((H : Set NormalPlane) ∩ O)),
      W1p.value (c.normalLocalizationInnerL p a) w = W1p.value v (i (c.coordinateChange d (i.symm w))) := by
    have hle : (volume : Measure NormalPlane).restrict ((H : Set NormalPlane) ∩ O) ≤
        volume.restrict (H : Set NormalPlane) := Measure.restrict_mono_set volume inter_subset_left
    filter_upwards [ae_mono hle (c.value_normalLocalizationInnerL_ae a),
      ae_restrict_of_ae (s := (H : Set NormalPlane) ∩ O) (hi.quasiMeasurePreserving.ae ha'),
      ae_restrict_mem (μ := (volume : Measure NormalPlane)) (H.isOpen.measurableSet.inter hO.measurableSet)]
      with w hw₀ hw₁ hw
    obtain ⟨x, hx, hxI, hq, hwB⟩ := hgeo w hw
    exact (hw₀ hwB).trans (hw₁ ⟨x, ⟨⟨c.innerSource_subset_source (hSc hx), hSd hx⟩, hxI⟩, hq⟩)
  have hsub : c.boundaryPatch S ⊆
      {y : ℝ | y ∈ surfaceBoundaryOverlap c.chart d.chart ∧ WithLp.toLp 2 (0, y) ∈ O} := by
    intro y hy
    refine ⟨c.boundaryPatch_subset_overlap d hSc hSd hy, ?_⟩
    change y ∈ {y : ℝ | WithLp.toLp 2 (0, y) ∈ O}
    rwa [hOeq]
  exact ae_mono (Measure.restrict_mono_set volume hsub)
    (surfaceBoundaryTrace_ae_eq_of_overlap_values hc hd horient hpTop hO
      (c.normalLocalizationInnerL p a) v huv)

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- A smooth boundary weight supported in one inner chart has a bounded
lift to compatible sections of the whole atlas. Its trace is the
weighted boundary datum in every inner chart window. -/
theorem exists_supportedBoundaryLiftL {ι : Type*} [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (j : ι) {ρ : M → ℝ} (hρ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hρsupp : tsupport ρ ⊆ (c j).innerSource) :
    let a := toSobolevChartFamily c hc horient
    ∃ G : BoundaryTraceSpace (p := p) c hc →L[ℝ] a.compatibleSubmodule hpTop,
      ∀ f i, ∀ᵐ y ∂(volume.restrict (c i).innerBoundaryWindow),
        ((c i).chartFractionalTraceL hp hpTop ((G f).1 i)).1.1 y =
          ρ ((c i).chart.symm (surfaceBoundaryModelPoint y)) *
            boundaryTraceCoordinatesL (p := p) c hc f i y := by
  let a := toSobolevChartFamily c hc horient
  let d := c j
  let I := chartToNormalPlane
  obtain ⟨η, hη, hηc, hηzero, hηchart⟩ :=
    exists_surfaceBoundaryChartScalar_cutoff d (hc j) hρ hρsupp
  have hpR : 1 < p.toReal := by
    rwa [← ENNReal.toReal_one, ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpTop]
  obtain ⟨F, hF⟩ :=
    exists_fractionalTraceSmoothCutoffL hpR hpTop (hη.of_le (by simp)) hηc
  obtain ⟨C, hC⟩ := exists_boundaryWindowCutoffL c hc j hηzero F hF
  obtain ⟨ψ, β, hψ, hψc, _, hψone, hβ, hβsupp, hβeq, hβone⟩ :=
    d.exists_surfaceChart_inner_cutoff (hc j)
  obtain ⟨E, hE⟩ := exists_supportedAtlasSectionL c hc horient hpTop j hβ hβsupp
  let G : BoundaryTraceSpace (p := p) c hc →L[ℝ] a.compatibleSubmodule hpTop :=
    E.comp (((c j).chartFractionalLiftL hp hpTop).comp C)
  let ζ : NormalPlane → ℝ := ψ ∘ I.symm
  have hζ : ContDiff ℝ ∞ ζ := hψ.comp I.symm.toContinuousLinearEquiv.contDiff
  have hζc : HasCompactSupport ζ := hψc.comp_homeomorph I.symm.toHomeomorph
  obtain ⟨B, hB, hζB, hgradB⟩ := (hζ.of_le (by simp) : ContDiff ℝ 1 ζ)
    |>.exists_abs_le_and_norm_gradient_le hζc
  let K := compatibleBoundarySubmodule (p := p) c hc
  have hsurj : Surjective (boundaryTraceMkL (p := p) c hc) :=
    @Submodule.mkQ_surjective ℝ ↥K inferInstance K.addCommGroup K.module
      (boundaryNullSubmodule (p := p) c hc)
  refine ⟨G, fun f i => ?_⟩
  obtain ⟨v, hv⟩ := hsurj f
  subst f
  let f := boundaryTraceMkL (p := p) c hc v
  let w := halfSpaceFractionalLiftL hp hpTop (C f)
  let u := d.fromNormalHalfSpaceL p w
  let Z := W1p.contDiffSMul ζ hζ hB (fun q _ => hζB q) (fun q _ => hgradB q) w
  let e := c i
  let A := (a.transition i j)
  let s := e.innerSource ∩ d.source
  let t := e.innerSource ∩ (tsupport β)ᶜ
  have hs : IsOpen s := e.isOpen_innerSource.inter d.isOpen_source
  have ht : IsOpen t := e.isOpen_innerSource.inter (isClosed_tsupport β).isOpen_compl
  have hzip : (fun q : ChartPlane => W1p.value Z (I q)) =ᵐ[volume.restrict (d.domain : Set ChartPlane)]
      fun q => ψ q * W1p.value w (I q) := by
    have hZ := W1p.value_contDiffSMul_ae hζ hB (fun q _ => hζB q) (fun q _ => hgradB q) w
    have hZ' := d.chart_ae_comp_normalDomain (ae_mono
      (Measure.restrict_mono_set volume d.normalDomain_le) hZ)
    filter_upwards [hZ'] with q hq
    change W1p.value Z (I q) = ψ (I.symm (I q)) • W1p.value w (I q) at hq
    simpa only [I.symm_apply_apply, smul_eq_mul] using hq
  have heval : W1p.value ((G f).1 i) =ᵐ[volume.restrict (e.domain : Set ChartPlane)]
      fun q => β (e.coordinates.symm q) * W1p.value u (d.coordinates (e.coordinates.symm q)) := hE u i
  have hval : ∀ᵐ q ∂(volume.restrict (e.overlapInterior d)),
      W1p.value ((G f).1 i) q = W1p.value Z (I (e.coordinateChange d q)) := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume (a.source_le i j)) heval,
      A.ae_comp (ae_mono (Measure.restrict_mono_set volume (a.target_le i j))
        (d.value_fromNormalHalfSpaceL_ae w)),
      A.ae_comp (ae_mono (Measure.restrict_mono_set volume (a.target_le i j)) hzip),
      ae_restrict_mem (μ := (volume : Measure ChartPlane)) (a.overlapSource i j).isOpen.measurableSet]
      with q hqE hqR hqZ hq
    change W1p.value u (e.coordinateChange d q) = W1p.value w (I (e.coordinateChange d q)) at hqR
    change W1p.value Z (I (e.coordinateChange d q)) =
      ψ (e.coordinateChange d q) * W1p.value w (I (e.coordinateChange d q)) at hqZ
    have hqD : e.coordinates.symm q ∈ d.source := by
      obtain ⟨x, hx, rfl⟩ := hq
      have hxE : x ∈ e.coordinates.source := by
        simpa only [coordinates, OpenPartialHomeomorph.extend_source] using e.source_subset hx.1.1
      rw [e.coordinates.left_inv hxE]
      exact hx.1.2
    have hqchange : d.coordinates (e.coordinates.symm q) = e.coordinateChange d q := rfl
    rw [hqE, hqZ, hβeq _ hqD, hqchange, hqR]
  have htrace1 := chartFractionalTraceL_eq_on_overlap_patch e d (hc i) (hc j) (horient i j)
    hs inter_subset_left inter_subset_right hp hpTop ((G f).1 i) Z hval
  have hZtrace : (W1p.halfSpaceTrace hpTop 0 Z : ℝ → ℝ) =ᵐ[volume]
      fun y => η y * (v.1 j).1.1 y := by
    have hmul := W1p.halfSpaceTrace_contDiffSMul_ae hpTop 0 hζ hζB hgradB w
    change ∀ᵐ y ∂(volume : Measure ℝ), W1p.halfSpaceTrace hpTop 0 Z y =
      ζ (WithLp.toLp 2 (0, y)) * W1p.halfSpaceTrace hpTop 0 (halfSpaceFractionalLiftL hp hpTop (C f)) y at hmul
    rw [halfSpaceTrace_fractionalLiftL hp hpTop (C f), show C f = F (v.1 j) from hC v] at hmul
    filter_upwards [hmul, hF (v.1 j)] with y hy hf
    rw [hy, hf]
    by_cases h : η y = 0
    · rw [h, zero_mul, mul_zero]
    · have hyW : y ∈ d.innerBoundaryWindow := by
        by_contra hn
        exact h (hηzero y hn)
      have hzeta : ζ (WithLp.toLp 2 (0, y)) = 1 := by
        change ψ (I.symm (WithLp.toLp 2 (0, y))) = 1
        rw [← chartToNormalPlane_boundary, I.symm_apply_apply]
        exact hψone _ (ball_subset_closedBall (d.mem_innerBoundaryWindow_iff.1 hyW))
      rw [hzeta, one_mul]
  have hZpull := ae_eq_comp_surfaceBoundaryTransition (hc i) (hc j)
    (e.innerSourceBoundaryOverlap_subset d) hZtrace
  have hdata := e.boundaryCutoff_mul_ae_eq d (hc i) (hc j) hηzero hηchart
    ((mem_compatibleBoundarySubmodule c hc v.1).1 v.2 i j)
  have hcoord := coe_boundaryTraceCoordinatesL_mk c hc v i
  have hswin : e.boundaryPatch s ⊆ e.innerBoundaryWindow :=
    preimage_mono (image_mono inter_subset_left)
  have htraceS : ∀ᵐ y ∂(volume.restrict (e.boundaryPatch s)),
      (e.chartFractionalTraceL hp hpTop ((G f).1 i)).1.1 y =
        ρ (e.chart.symm (surfaceBoundaryModelPoint y)) * boundaryTraceCoordinatesL (p := p) c hc f i y := by
    filter_upwards [htrace1, hZpull, hdata, ae_mono (Measure.restrict_mono_set volume hswin) hcoord]
      with y htr hz hdat hco
    exact htr.trans (hz.trans (hdat.trans (congrArg (_ * ·) hco.symm)))
  have hzero : ∀ᵐ q ∂(volume.restrict (e.domain : Set ChartPlane)),
      e.coordinates.symm q ∈ t → W1p.value ((G f).1 i) q = 0 := by
    filter_upwards [heval] with q hq hqt
    rw [hq, image_eq_zero_of_notMem_tsupport hqt.2, zero_mul]
  have htraceT := chartFractionalTraceL_zero_on_patch e (hc i) ht inter_subset_left hp hpTop ((G f).1 i) hzero
  have htraceT' : ∀ᵐ y ∂(volume.restrict (e.boundaryPatch t)),
      (e.chartFractionalTraceL hp hpTop ((G f).1 i)).1.1 y =
        ρ (e.chart.symm (surfaceBoundaryModelPoint y)) * boundaryTraceCoordinatesL (p := p) c hc f i y := by
    filter_upwards [htraceT, ae_restrict_mem (μ := (volume : Measure ℝ))
      ((e.chart.isOpen_image_of_subset_source ht (fun _ hx =>
        e.source_subset (e.innerSource_subset_source hx.1))).preimage
          continuous_surfaceBoundaryModelPoint).measurableSet] with y hy hmem
    obtain ⟨x, hx, heq⟩ := hmem
    have hxE := e.source_subset (e.innerSource_subset_source hx.1)
    have hρx : ρ x = 0 := by
      by_contra h
      have hinner := hρsupp (subset_tsupport _ h)
      exact hx.2 (subset_tsupport _ (by
        change β x ≠ 0
        rw [hβone x hinner]
        exact one_ne_zero))
    rw [hy, ← heq, e.chart.left_inv hxE, hρx, zero_mul]
  have hcover : e.innerBoundaryWindow ⊆ e.boundaryPatch s ∪ e.boundaryPatch t := by
    rintro y ⟨x, hx, heq⟩
    by_cases h : x ∈ d.source
    · exact Or.inl ⟨x, ⟨hx, h⟩, heq⟩
    · exact Or.inr ⟨x, ⟨hx, fun hz => h (hβsupp hz)⟩, heq⟩
  exact ae_mono (Measure.restrict_mono_set volume hcover)
    ((ae_restrict_union_iff _ _ _).2 ⟨htraceS, htraceT'⟩)

end RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.chartFractionalTraceL_eq_on_overlap_patch
#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_supportedBoundaryLiftL

end PLaplaceGenus
