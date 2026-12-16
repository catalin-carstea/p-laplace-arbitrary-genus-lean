import SurfaceBoundaryTraceNaturality
import SurfaceChartLocalization
import SurfaceSobolevAtlas
import FractionalTraceLift

open MeasureTheory Set Metric TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal

namespace PLaplaceGenus

namespace RelativelyCompactSurfaceChart

private abbrev H := normalHalfSpace (E := ℝ) 0

variable {M : Type*} [TopologicalSpace M]

/-- The inner boundary overlap in the tangential coordinates of the first chart. -/
noncomputable def innerBoundaryOverlap (c d : RelativelyCompactSurfaceChart M) : Set ℝ :=
  surfaceBoundaryModelPoint ⁻¹' (c.chart '' (c.innerSource ∩ d.innerSource))

/-- The inner boundary interval of a trimmed chart in tangential coordinates. -/
noncomputable def innerBoundaryWindow (c : RelativelyCompactSurfaceChart M) : Set ℝ :=
  surfaceBoundaryModelPoint ⁻¹' (c.chart '' c.innerSource)

theorem isOpen_innerBoundaryOverlap (c d : RelativelyCompactSurfaceChart M) :
    IsOpen (c.innerBoundaryOverlap d) :=
  (c.chart.isOpen_image_of_subset_source (c.isOpen_innerSource.inter d.isOpen_innerSource)
    (fun _ hx => c.source_subset (c.innerSource_subset_source hx.1))).preimage
      continuous_surfaceBoundaryModelPoint

theorem innerBoundaryOverlap_subset (c d : RelativelyCompactSurfaceChart M) :
    c.innerBoundaryOverlap d ⊆ surfaceBoundaryOverlap c.chart d.chart := by
  rintro y ⟨x, hx, heq⟩
  have hxC := (c.mem_innerSource_iff.1 hx.1).1
  have hxD := (d.mem_innerSource_iff.1 hx.2).1
  refine mem_surfaceBoundaryOverlap_iff.2 ⟨?_, ?_⟩
  · rw [← heq]
    exact c.chart.map_source hxC
  · rw [← heq, c.chart.left_inv hxC]
    exact hxD

theorem innerBoundaryOverlap_subset_window (c d : RelativelyCompactSurfaceChart M) :
    c.innerBoundaryOverlap d ⊆ c.innerBoundaryWindow :=
  preimage_mono (image_mono inter_subset_left)

theorem isOpen_innerBoundaryWindow (c : RelativelyCompactSurfaceChart M) :
    IsOpen c.innerBoundaryWindow :=
  (c.chart.isOpen_image_of_subset_source c.isOpen_innerSource
    (c.innerSource_subset_source.trans c.source_subset)).preimage continuous_surfaceBoundaryModelPoint

theorem mem_innerBoundaryWindow_iff (c : RelativelyCompactSurfaceChart M) {y : ℝ} :
    y ∈ c.innerBoundaryWindow ↔ dist (surfaceBoundaryLine y) c.center.val < c.radius / 2 := by
  constructor
  · rintro ⟨x, hx, heq⟩
    have h := (c.mem_innerSource_iff.1 hx).2
    rwa [heq] at h
  · intro hy
    let q := surfaceBoundaryModelPoint y
    have hqt : q ∈ c.chart.target :=
      c.closedBall_subset_target (ball_subset_closedBall (ball_subset_ball (half_le_self c.radius_pos.le) hy))
    exact ⟨c.chart.symm q, ⟨q, hy, rfl⟩, c.chart.right_inv hqt⟩

variable [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

theorem surfaceBoundaryTransition_mapsTo_innerBoundaryWindow
    (c d : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M) :
    MapsTo (surfaceBoundaryTransition c.chart d.chart) (c.innerBoundaryOverlap d)
      d.innerBoundaryWindow := by
  intro y hy
  have hy' := c.innerBoundaryOverlap_subset d hy
  obtain ⟨x, hx, heq⟩ := hy
  have hxC := (c.mem_innerSource_iff.1 hx.1).1
  refine ⟨x, hx.2, ?_⟩
  rw [surfaceBoundaryTransition_modelPoint hc hd hy', ← heq, c.chart.left_inv hxC]

variable [T2Space M]

set_option maxHeartbeats 1700000 in
/-- Normal localizations of compatible trimmed chart sections have
compatible traces on the inner boundary overlap. -/
theorem normalLocalization_trace_ae_eq
    (c d : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ q ∈ (c.coordinateChange d).source,
      0 < (fderivWithin ℝ (c.coordinateChange d) (c.coordinateChange d).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a : W1p volume c.domain p) (b : W1p volume d.domain p)
    (u v : W1p (volume : Measure NormalPlane) H p)
    (hu : ∀ᵐ w ∂(volume.restrict (H : Set NormalPlane)),
      w ∈ closedBall (chartToNormalPlane c.center.val) (c.radius / 2) →
        W1p.value u w = W1p.value a (chartToNormalPlane.symm w))
    (hv : ∀ᵐ w ∂(volume.restrict (H : Set NormalPlane)),
      w ∈ closedBall (chartToNormalPlane d.center.val) (d.radius / 2) →
        W1p.value v w = W1p.value b (chartToNormalPlane.symm w))
    (hab : ∀ᵐ q ∂(volume.restrict (c.overlapInterior d)),
      W1p.value a q = W1p.value b (c.coordinateChange d q)) :
    ∀ᵐ y ∂(volume.restrict (c.innerBoundaryOverlap d)),
      W1p.halfSpaceTrace hp 0 u y =
        W1p.halfSpaceTrace hp 0 v (surfaceBoundaryTransition c.chart d.chart y) := by
  let i := chartToNormalPlane
  let V := c.chart '' (c.innerSource ∩ d.innerSource)
  have hV : IsOpen V := c.chart.isOpen_image_of_subset_source
    (c.isOpen_innerSource.inter d.isOpen_innerSource) (fun _ hx =>
      c.source_subset (c.innerSource_subset_source hx.1))
  obtain ⟨O', hO', hpre⟩ := isOpen_induced_iff.1 hV
  let O := i.symm ⁻¹' O'
  have hO : IsOpen O := hO'.preimage i.symm.continuous
  let A := c.orientedOverlap d hc hd horient
  let Φ : NormalPlane → NormalPlane := fun w => i (c.coordinateChange d (i.symm w))
  have hdet (q : ChartPlane) (hq : q ∈ c.overlapInterior d) :
      A.jacobianLower ≤ |(fderiv ℝ A.toFun q).det| :=
    (A.jacobian_bound q hq).trans (le_abs_self _)
  have hac := Measure.absolutelyContinuous_of_le_smul
    (map_restrict_le_smul_restrict_of_differentiableOn volume
      (c.overlapOpen d hc).isOpen A.differentiableOn A.injectiveOn A.mapsTo
      A.jacobianLower_pos hdet)
  have hia : MeasurePreserving (⇑i) volume volume := i.toAffineIsometryEquiv.measurePreserving
  have hia' : MeasurePreserving (⇑i.symm) volume volume := i.symm.toAffineIsometryEquiv.measurePreserving
  have hvAll := (ae_restrict_iff' H.isOpen.measurableSet).1 hv
  have hvChart : ∀ᵐ q ∂(volume : Measure ChartPlane),
      i q ∈ H → i q ∈ closedBall (i d.center.val) (d.radius / 2) →
        W1p.value v (i q) = W1p.value b q := by
    filter_upwards [hia.quasiMeasurePreserving.ae hvAll] with q hq hqH hqB
    have heq := hq hqH hqB
    change W1p.value v (i q) = W1p.value b (i.symm (i q)) at heq
    rwa [i.symm_apply_apply] at heq
  have hvPull : ∀ᵐ q ∂(volume.restrict (c.overlapInterior d)),
      i (A.toFun q) ∈ H → i (A.toFun q) ∈ closedBall (i d.center.val) (d.radius / 2) →
        W1p.value v (i (A.toFun q)) = W1p.value b (A.toFun q) := by
    have hmap : ∀ᵐ q ∂Measure.map A.toFun (volume.restrict (c.overlapInterior d)),
        i q ∈ H → i q ∈ closedBall (i d.center.val) (d.radius / 2) →
          W1p.value v (i q) = W1p.value b q :=
      hac.ae_le (ae_restrict_of_ae (s := d.overlapInterior c) hvChart)
    exact ae_of_ae_map
      (A.differentiableOn.continuousOn.aemeasurable (c.overlapOpen d hc).isOpen.measurableSet) hmap
  have habAll := (ae_restrict_iff' (c.isOpen_overlapInterior d hc).measurableSet).1 hab
  have hvPullAll := (ae_restrict_iff' (c.isOpen_overlapInterior d hc).measurableSet).1 hvPull
  have hgeo (w : NormalPlane) (hw : w ∈ (H : Set NormalPlane) ∩ O) :
      i.symm w ∈ c.overlapInterior d ∧
      w ∈ closedBall (i c.center.val) (c.radius / 2) ∧
      Φ w ∈ H ∧ Φ w ∈ closedBall (i d.center.val) (d.radius / 2) := by
    have hpos : 0 < (i.symm w) 0 := by
      change 0 < (i (i.symm w)).fst
      rw [i.apply_symm_apply]
      exact hw.1
    let q : EuclideanHalfSpace 2 := ⟨i.symm w, le_of_lt hpos⟩
    have hq : q ∈ V := by
      rw [← hpre]
      exact hw.2
    obtain ⟨x, hx, hxq⟩ := hq
    have hxC := c.mem_innerSource_iff.1 hx.1
    have hxD := d.mem_innerSource_iff.1 hx.2
    have hqx : c.coordinates x = i.symm w := congrArg Subtype.val hxq
    have hxI : x ∈ (𝓡∂ 2).interior M := by
      change (𝓡∂ 2).IsInteriorPoint x
      rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint, surfaceBoundaryPoint_iff_chart_zero hc hxC.1]
      change (c.coordinates x) 0 ≠ 0
      rw [hqx]
      exact hpos.ne'
    have hs : i.symm w ∈ c.overlapInterior d :=
      ⟨x, ⟨⟨c.innerSource_subset_source hx.1, d.innerSource_subset_source hx.2⟩, hxI⟩, hqx⟩
    have hchange : c.coordinateChange d (i.symm w) = d.coordinates x := by
      rw [← hqx]
      change d.coordinates (c.coordinates.symm (c.coordinates x)) = d.coordinates x
      rw [c.coordinates.left_inv (by simpa only [coordinates, OpenPartialHomeomorph.extend_source] using hxC.1)]
    refine ⟨hs, ?_, ?_, ?_⟩
    · rw [mem_closedBall, ← i.apply_symm_apply w, ← hqx, i.dist_map]
      exact hxC.2.le
    · change 0 < (c.coordinateChange d (i.symm w)) 0
      exact bulk_overlap_normal_pos hc hd (c.overlapInterior_subset_changeSource d hs) hpos
    · rw [mem_closedBall]
      change dist (i (c.coordinateChange d (i.symm w))) (i d.center.val) ≤ _
      rw [hchange, i.dist_map]
      exact hxD.2.le
  have huv : ∀ᵐ w ∂(volume.restrict ((H : Set NormalPlane) ∩ O)),
      W1p.value u w = W1p.value v (Φ w) := by
    have hle : (volume : Measure NormalPlane).restrict ((H : Set NormalPlane) ∩ O) ≤
        volume.restrict (H : Set NormalPlane) := Measure.restrict_mono_set volume inter_subset_left
    filter_upwards [ae_mono hle hu,
      ae_restrict_of_ae (s := (H : Set NormalPlane) ∩ O) (hia'.quasiMeasurePreserving.ae habAll),
      ae_restrict_of_ae (s := (H : Set NormalPlane) ∩ O) (hia'.quasiMeasurePreserving.ae hvPullAll),
      ae_restrict_mem (μ := (volume : Measure NormalPlane)) (H.isOpen.measurableSet.inter hO.measurableSet)]
      with w huW habW hvW hw
    obtain ⟨hs, hsrc, htarH, htar⟩ := hgeo w hw
    exact (huW hsrc).trans ((habW hs).trans (hvW hs htarH htar).symm)
  have hsub : c.innerBoundaryOverlap d ⊆
      {y : ℝ | y ∈ surfaceBoundaryOverlap c.chart d.chart ∧ WithLp.toLp 2 (0, y) ∈ O} := by
    intro y hy
    refine ⟨c.innerBoundaryOverlap_subset d hy, ?_⟩
    change i.symm (WithLp.toLp 2 (0, y)) ∈ O'
    rw [← chartToNormalPlane_boundary, i.symm_apply_apply]
    have hyPre : surfaceBoundaryModelPoint y ∈ (Subtype.val ⁻¹' O') := by
      rw [hpre]
      exact hy
    exact hyPre
  exact ae_mono (Measure.restrict_mono_set volume hsub)
    (surfaceBoundaryTrace_ae_eq_of_overlap_values hc hd horient hp hO u v huv)

section AtlasTrace

variable {ι : Type*} (c : ι → RelativelyCompactSurfaceChart M)
variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
variable (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

/-- The product of the chart trace maps. -/
noncomputable def atlasFractionalTraceL :
    ((toSobolevChartFamily c hc horient).Sections (p := p)) →L[ℝ] (ι → fractionalTraceGraph p) :=
  ContinuousLinearMap.pi fun i => ((c i).chartFractionalTraceL hp hpTop).comp (ContinuousLinearMap.proj i)

set_option maxHeartbeats 1300000 in
/-- The chart traces of a compatible bulk section agree almost everywhere
on each inner boundary overlap. -/
theorem atlasFractionalTraceL_compatible
    (u : (toSobolevChartFamily c hc horient).Sections (p := p)) (hu : u ∈ (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) (i j : ι) :
    ∀ᵐ y ∂(volume.restrict ((c i).innerBoundaryOverlap (c j))),
      (atlasFractionalTraceL c hc horient hp hpTop u i).1.1 y =
        (atlasFractionalTraceL c hc horient hp hpTop u j).1.1
          (surfaceBoundaryTransition (c i).chart (c j).chart y) := by
  change ∀ᵐ y ∂(volume.restrict ((c i).innerBoundaryOverlap (c j))),
    W1p.halfSpaceTrace hpTop 0 ((c i).normalLocalizationInnerL p (u i)) y =
      W1p.halfSpaceTrace hpTop 0 ((c j).normalLocalizationInnerL p (u j))
        (surfaceBoundaryTransition (c i).chart (c j).chart y)
  exact (c i).normalLocalization_trace_ae_eq (c j) (hc i) (hc j) (horient i j) hpTop
    (u i) (u j) ((c i).normalLocalizationInnerL p (u i)) ((c j).normalLocalizationInnerL p (u j))
    ((c i).value_normalLocalizationInnerL_ae (u i)) ((c j).value_normalLocalizationInnerL_ae (u j))
    ((toSobolevChartFamily c hc horient).value_overlap_of_compatible hpTop u hu i j)

include hp in
/-- Compatible Sobolev sections have a bounded linear family of
fractional traces satisfying the inner boundary overlap equations. -/
theorem exists_atlasFractionalTraceL :
    ∃ T : ((toSobolevChartFamily c hc horient).Sections (p := p)) →L[ℝ] (ι → fractionalTraceGraph p),
      ∀ u ∈ (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop, ∀ i j,
        ∀ᵐ y ∂(volume.restrict ((c i).innerBoundaryOverlap (c j))),
          (T u i).1.1 y =
            (T u j).1.1 (surfaceBoundaryTransition (c i).chart (c j).chart y) :=
  ⟨atlasFractionalTraceL c hc horient hp hpTop, atlasFractionalTraceL_compatible c hc horient hp hpTop⟩

end AtlasTrace

end RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.normalLocalization_trace_ae_eq
#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_atlasFractionalTraceL

end PLaplaceGenus
