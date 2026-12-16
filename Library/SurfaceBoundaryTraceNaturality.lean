import BoundaryTraceNaturality
import BoundaryAECover
import SurfaceBoundaryBulkPatch
import SurfaceBoundaryTransitionBounds
import HalfBallTrace

open Function MeasureTheory Set Metric TopologicalSpace Topology TauCeti
open scoped Manifold ContDiff ENNReal Gradient

namespace PLaplaceGenus

private abbrev H := normalHalfSpace (E := ℝ) 0

theorem chartToNormalPlane_boundary (y : ℝ) :
    chartToNormalPlane (surfaceBoundaryLine y) = WithLp.toLp 2 (0, y) := by
  change WithLp.toLp 2 ((surfaceBoundaryLine y) 0, (surfaceBoundaryLine y) 1) = _
  rw [surfaceBoundaryLine_normal, surfaceBoundaryLine_tangent]

private theorem dist_boundary_chart_center {z : NormalPlane} (hz : z.fst = 0) (y : ℝ) :
    dist (WithLp.toLp 2 ((0 : ℝ), y)) z = |y - z.snd| := by
  rw [dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(0 : ℝ) - z.fst‖ ^ 2 + ‖y - z.snd‖ ^ 2 = _
  simp [hz, Real.norm_eq_abs]

set_option maxHeartbeats 1800000 in
/-- On a neighborhood of every boundary overlap point, a cutoff pullback
on the bulk Sobolev space induces the corresponding boundary pullback. -/
theorem exists_surfaceBoundaryTrace_pullback {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {e d : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) (hd : d ∈ atlas (EuclideanHalfSpace 2) M)
    {x : M} (hx : x ∈ e.source) (hy : x ∈ d.source) (hb : (𝓡∂ 2).IsBoundaryPoint x)
    (horient : ∀ q ∈ ((𝓡∂ 2).extendCoordChange e d).source,
      0 < (fderivWithin ℝ ((𝓡∂ 2).extendCoordChange e d)
        ((𝓡∂ 2).extendCoordChange e d).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    let z := chartToNormalPlane ((e x).val)
    let y₀ := (e x).val 1
    let Φ := fun w => chartToNormalPlane ((𝓡∂ 2).extendCoordChange e d
      (chartToNormalPlane.symm w))
    ∃ (r s : ℝ), 0 < r ∧ 0 < s ∧ s ≤ r / 2 ∧
      ∃ χ : NormalPlane → ℝ, ContDiff ℝ ∞ χ ∧ (∀ w ∈ closedBall z (r / 2), χ w = 1) ∧ tsupport χ ⊆ ball z r ∧
      ∃ C : W1p (volume : Measure NormalPlane) H p →L[ℝ] W1p (volume : Measure NormalPlane) H p,
        (∀ u, W1p.value (C u) =ᵐ[volume.restrict (H : Set NormalPlane)]
          fun w => χ w * W1p.value u (Φ w)) ∧
        (∀ u, ∀ᵐ y ∂(volume.restrict (closedBall y₀ s)), W1p.halfSpaceTrace hp 0 (C u) y =
          W1p.halfSpaceTrace hp 0 u (surfaceBoundaryTransition e d y)) := by
  let i := chartToNormalPlane
  let q := (e x).val
  let z := i q
  let y₀ := q 1
  let φ := (𝓡∂ 2).extendCoordChange e d
  let Φ : NormalPlane → NormalPlane := fun w => i (φ (i.symm w))
  obtain ⟨r, D, c, hr, hc, hsub, hbound⟩ := bulk_overlap_bounds hx hy he hd horient
  let O : Opens NormalPlane := ⟨ball z r, isOpen_ball⟩
  let U : Opens NormalPlane := H ⊓ O
  have hUH : U ≤ H := inf_le_left
  have hi (w : NormalPlane) : (i.symm w) 0 = w.fst :=
    congrArg WithLp.fst (i.apply_symm_apply w)
  have hdw (w : NormalPlane) : dist (i.symm w) q = dist w z :=
    calc
      dist (i.symm w) q = dist (i (i.symm w)) (i q) := (i.dist_map _ _).symm
      _ = dist w z := by rw [i.apply_symm_apply]
  have hdom : MapsTo i.symm ({w : NormalPlane | 0 ≤ w.fst} ∩ O) φ.source := by
    intro w hw
    apply hsub
    refine ⟨ball_subset_closedBall (show dist (i.symm w) q < r by rw [hdw]; exact hw.2), ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ (i.symm w) 0
    rw [hi]
    exact hw.1
  have hUdom (w : NormalPlane) (hw : w ∈ U) : i.symm w ∈ φ.source :=
    hdom ⟨le_of_lt (show 0 < w.fst from hw.1), hw.2⟩
  have hφ : ContDiffOn ℝ ∞ φ φ.source :=
    (𝓡∂ 2).contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas he)
      (IsManifold.subset_maximalAtlas hd)
  have hΦclosed : ContinuousOn Φ ({w : NormalPlane | 0 ≤ w.fst} ∩ O) :=
    i.continuous.comp_continuousOn (hφ.continuousOn.comp i.symm.continuous.continuousOn hdom)
  have hinj : InjOn Φ U := by
    intro w hw w' hw' h
    exact i.symm.injective (φ.injOn (hUdom w hw) (hUdom w' hw') (i.injective h))
  have hmaps : MapsTo Φ U H := by
    intro w hw
    change 0 < (φ (i.symm w)) 0
    apply bulk_overlap_normal_pos he hd (hUdom w hw)
    rw [hi]
    exact hw.1
  have hdiff (w : NormalPlane) (hw : w ∈ U) : DifferentiableAt ℝ φ (i.symm w) ∧
      ‖fderiv ℝ φ (i.symm w)‖ ≤ D ∧ c ≤ (fderiv ℝ φ (i.symm w)).det :=
    hbound (i.symm w) (show dist (i.symm w) q < r by rw [hdw]; exact hw.2)
      (by rw [hi]; exact hw.1)
  have hderiv (w : NormalPlane) (hw : w ∈ U) : HasFDerivAt Φ
      (i.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((fderiv ℝ φ (i.symm w)).comp i.symm.toContinuousLinearEquiv.toContinuousLinearMap)) w :=
    i.toContinuousLinearEquiv.hasFDerivAt.comp w
      ((hdiff w hw).1.hasFDerivAt.comp w i.symm.toContinuousLinearEquiv.hasFDerivAt)
  have hΦ : DifferentiableOn ℝ Φ U := fun w hw => (hderiv w hw).differentiableAt.differentiableWithinAt
  have hD (w : NormalPlane) (hw : w ∈ U) : ‖fderiv ℝ Φ w‖ ≤ D := by
    rw [(hderiv w hw).fderiv]
    calc
      _ ≤ ‖i.toContinuousLinearEquiv.toContinuousLinearMap‖ *
          ‖(fderiv ℝ φ (i.symm w)).comp i.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖i.toContinuousLinearEquiv.toContinuousLinearMap‖ *
          (‖fderiv ℝ φ (i.symm w)‖ * ‖i.symm.toContinuousLinearEquiv.toContinuousLinearMap‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ D := by
        rw [i.norm_toContinuousLinearMap, i.symm.norm_toContinuousLinearMap, one_mul, mul_one]
        exact (hdiff w hw).2.1
  have hdet (w : NormalPlane) (hw : w ∈ U) : c ≤ |(fderiv ℝ Φ w).det| := by
    rw [(hderiv w hw).fderiv]
    have heq : (i.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((fderiv ℝ φ (i.symm w)).comp i.symm.toContinuousLinearEquiv.toContinuousLinearMap)).det =
        (fderiv ℝ φ (i.symm w)).det :=
      LinearMap.det_conj (fderiv ℝ φ (i.symm w)).toLinearMap i.toLinearEquiv
    rw [heq]
    exact (hdiff w hw).2.2.trans (le_abs_self _)
  have hy₀ : y₀ ∈ surfaceBoundaryOverlap e d := chart_boundary_tangent_mem_overlap he hx hy hb
  obtain ⟨s₀, R, _, K, hs₀, _, hs₀Sub, _, hgt₀, hg₀, hK⟩ :=
    exists_lipschitz_surfaceBoundaryTransition he hd hy₀
  let s := min s₀ (r / 2)
  have hs : 0 < s := lt_min hs₀ (half_pos hr)
  have hsSmall : closedBall y₀ s ⊆ closedBall y₀ s₀ := closedBall_subset_closedBall (min_le_left _ _)
  have hsSub := hsSmall.trans hs₀Sub
  have hgt := hgt₀.mono_left hsSmall
  have hg := hg₀.mono hsSmall
  let g := surfaceBoundaryTransition e d
  have hback : LeftInvOn (surfaceBoundaryTransition d e) g (closedBall y₀ s) :=
    (leftInvOn_surfaceBoundaryTransition he hd).mono hsSub
  have hΦg (y : ℝ) (hy' : y ∈ closedBall y₀ s) :
      Φ (WithLp.toLp 2 (0, y)) = WithLp.toLp 2 (0, g y) := by
    rw [← chartToNormalPlane_boundary y, ← chartToNormalPlane_boundary (g y)]
    change i (φ (i.symm (i (surfaceBoundaryLine y)))) = i (surfaceBoundaryLine (g y))
    rw [i.symm_apply_apply]
    apply congrArg i
    change ((𝓡∂ 2).extendCoordChange e d ((𝓡∂ 2) (surfaceBoundaryModelPoint y))) =
      (surfaceBoundaryModelPoint (g y)).val
    simp only [ModelWithCorners.extendCoordChange, PartialEquiv.trans_apply,
      OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply,
      ModelWithCorners.left_inv]
    exact congrArg Subtype.val (surfaceBoundaryTransition_modelPoint he hd (hsSub hy')).symm
  let χ : ContDiffBump z :=
    { rIn := r / 2
      rOut := 3 * r / 4
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  have hχO : tsupport (χ : NormalPlane → ℝ) ⊆ O := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by change 3 * r / 4 < r; linarith)
  have hχone (y : ℝ) (hy' : y ∈ closedBall y₀ s) : χ (WithLp.toLp 2 (0, y)) = 1 := by
    apply χ.one_of_mem_closedBall
    have hz : z.fst = 0 := (surfaceBoundaryPoint_iff_chart_zero he hx).1 hb
    rw [mem_closedBall, dist_boundary_chart_center hz]
    exact (show |y - y₀| ≤ s from hy').trans (min_le_right _ _)
  have hχ := χ.contDiff (n := (⊤ : ℕ∞))
  obtain ⟨B, hB, hχB, hgradB⟩ := (χ.contDiff : ContDiff ℝ 1 χ)
    |>.exists_abs_le_and_norm_gradient_le χ.hasCompactSupport
  have hχU : (H : Set NormalPlane) ∩ tsupport χ ⊆ U := fun _ hw => ⟨hw.1, hχO hw.2⟩
  let P : W1p (volume : Measure NormalPlane) H p →L[ℝ] W1p (volume : Measure NormalPlane) U p :=
    W1p.compL Φ hp hΦ hinj hmaps hD hc hdet
  let L : W1p (volume : Measure NormalPlane) U p →L[ℝ] W1p (volume : Measure NormalPlane) H p :=
    W1p.localizeL hUH χ hχ hB (fun w _ => hχB w) (fun w _ => hgradB w) hχU
  refine ⟨r, s, hr, hs, min_le_right _ _, χ, hχ, fun _ hw => χ.one_of_mem_closedBall hw,
    hχO, L.comp P, ?_, ?_⟩
  · intro u
    refine (W1p.value_localizeL_ae hUH hχ hB _ _ hχU (P u)).trans ?_
    have hpull := W1p.value_compL_ae Φ hp hΦ hinj hmaps hD hc hdet u
    have hpull' := (ae_restrict_iff' U.isOpen.measurableSet).1 hpull
    filter_upwards [ae_restrict_of_ae (s := (H : Set NormalPlane)) hpull',
      ae_restrict_mem H.isOpen.measurableSet] with w hw hwH
    by_cases hwU : w ∈ U
    · rw [indicator_of_mem hwU, hw hwU, smul_eq_mul]
    · rw [indicator_of_notMem hwU, image_eq_zero_of_notMem_tsupport
        (fun hws => hwU (hχU ⟨hwH, hws⟩)), zero_mul]
  · intro u
    have hm := halfSpaceTrace_localize_compL_ae hp hUH Φ hΦ hinj hmaps hD hc hdet hΦclosed
      hχ hχO hχU hB hχB hgradB isClosed_closedBall.measurableSet hg.continuousOn hgt hback hK hΦg u
    filter_upwards [hm, ae_restrict_mem (μ := (volume : Measure ℝ)) isClosed_closedBall.measurableSet]
      with y hmy hys
    simpa only [ContinuousLinearMap.comp_apply, L, P, hχone y hys, one_mul] using hmy

set_option maxHeartbeats 1000000 in
/-- Half-space representatives with matching values on the interior part of
a chart overlap have matching traces on a boundary neighborhood of its center. -/
theorem exists_surfaceBoundaryTrace_ae_eq_of_overlap_values
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {e d : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) (hd : d ∈ atlas (EuclideanHalfSpace 2) M)
    {x : M} (hx : x ∈ e.source) (hy : x ∈ d.source) (hb : (𝓡∂ 2).IsBoundaryPoint x)
    (horient : ∀ q ∈ ((𝓡∂ 2).extendCoordChange e d).source,
      0 < (fderivWithin ℝ ((𝓡∂ 2).extendCoordChange e d)
        ((𝓡∂ 2).extendCoordChange e d).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set NormalPlane} (hO : IsOpen O) (hzO : chartToNormalPlane ((e x).val) ∈ O)
    (u v : W1p (volume : Measure NormalPlane) H p)
    (huv : ∀ᵐ w ∂(volume.restrict ((H : Set NormalPlane) ∩ O)),
      W1p.value u w = W1p.value v (chartToNormalPlane
        ((𝓡∂ 2).extendCoordChange e d (chartToNormalPlane.symm w)))) :
    ∃ s : ℝ, 0 < s ∧ ∀ᵐ y ∂(volume.restrict (closedBall ((e x).val 1) s)),
      W1p.halfSpaceTrace hp 0 u y =
        W1p.halfSpaceTrace hp 0 v (surfaceBoundaryTransition e d y) := by
  let z := chartToNormalPlane ((e x).val)
  let y₀ := (e x).val 1
  let Φ : NormalPlane → NormalPlane := fun w => chartToNormalPlane
    ((𝓡∂ 2).extendCoordChange e d (chartToNormalPlane.symm w))
  have hz : z.fst = 0 := (surfaceBoundaryPoint_iff_chart_zero he hx).1 hb
  obtain ⟨r, s, hr, hs, _, χ, _, hχone, _, C, hCval, hCtrace⟩ :=
    exists_surfaceBoundaryTrace_pullback he hd hx hy hb horient hp
  obtain ⟨R, hR, hRO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hzO)
  let t := min (R / 2) (r / 2)
  have ht : 0 < t := lt_min (half_pos hR) (half_pos hr)
  let ψ : ContDiffBump z :=
    { rIn := t / 2
      rOut := t
      rIn_pos := half_pos ht
      rIn_lt_rOut := half_lt_self ht }
  obtain ⟨B, _, hψB, hgradB⟩ := (ψ.contDiff : ContDiff ℝ 1 ψ)
    |>.exists_abs_le_and_norm_gradient_le ψ.hasCompactSupport
  have huv' : ∀ᵐ w ∂(volume : Measure NormalPlane),
      w ∈ (H : Set NormalPlane) ∩ O → W1p.value u w = W1p.value v (Φ w) :=
    (ae_restrict_iff' (H.isOpen.measurableSet.inter hO.measurableSet)).mp huv
  have hloc : ∀ᵐ w ∂(volume.restrict (H : Set NormalPlane)),
      ψ w ≠ 0 → W1p.value u w = W1p.value (C v) w := by
    filter_upwards [ae_restrict_of_ae (s := (H : Set NormalPlane)) huv',
      ae_restrict_mem H.isOpen.measurableSet, hCval v] with w hw hwH hCv
    intro hwψ
    have hwt : w ∈ closedBall z t := by
      change w ∈ closedBall z ψ.rOut
      rw [← ψ.tsupport_eq]
      exact subset_tsupport _ hwψ
    have hwO : w ∈ O := hRO ((closedBall_subset_ball (half_lt_self hR))
      ((closedBall_subset_closedBall (min_le_left _ _)) hwt))
    have hwχ : χ w = 1 := hχone w ((closedBall_subset_closedBall (min_le_right _ _)) hwt)
    rw [hCv, hwχ, one_mul]
    exact hw ⟨hwH, hwO⟩
  have htrace := W1p.halfSpaceTrace_ae_eq_on_of_value_ae_eq_on hp 0 ψ.contDiff hψB hgradB hloc
  let ρ := min s (t / 2)
  have hρs : closedBall y₀ ρ ⊆ closedBall y₀ s := closedBall_subset_closedBall (min_le_left _ _)
  refine ⟨ρ, lt_min hs (half_pos ht), ?_⟩
  filter_upwards [ae_restrict_of_ae (s := closedBall y₀ ρ) htrace,
    ae_mono (Measure.restrict_mono_set volume hρs) (hCtrace v),
    ae_restrict_mem (μ := (volume : Measure ℝ)) isClosed_closedBall.measurableSet]
    with y hxy hCv hyρ
  have hψy : ψ (WithLp.toLp 2 (0, y)) = 1 := by
    apply ψ.one_of_mem_closedBall
    rw [mem_closedBall, dist_boundary_chart_center hz]
    exact (show |y - y₀| ≤ ρ from hyρ).trans (min_le_right _ _)
  exact (hxy (by rw [hψy]; exact one_ne_zero)).trans hCv

/-- Matching bulk representatives give almost-everywhere agreement of
boundary traces throughout the part of the chart overlap contained in the
given open set. -/
theorem surfaceBoundaryTrace_ae_eq_of_overlap_values
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {e d : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) (hd : d ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ q ∈ ((𝓡∂ 2).extendCoordChange e d).source,
      0 < (fderivWithin ℝ ((𝓡∂ 2).extendCoordChange e d)
        ((𝓡∂ 2).extendCoordChange e d).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set NormalPlane} (hO : IsOpen O)
    (u v : W1p (volume : Measure NormalPlane) H p)
    (huv : ∀ᵐ w ∂(volume.restrict ((H : Set NormalPlane) ∩ O)),
      W1p.value u w = W1p.value v (chartToNormalPlane
        ((𝓡∂ 2).extendCoordChange e d (chartToNormalPlane.symm w)))) :
    ∀ᵐ y ∂(volume.restrict
      {y : ℝ | y ∈ surfaceBoundaryOverlap e d ∧ WithLp.toLp 2 (0, y) ∈ O}),
      W1p.halfSpaceTrace hp 0 u y =
        W1p.halfSpaceTrace hp 0 v (surfaceBoundaryTransition e d y) := by
  apply ae_eq_restrict_of_locally_closedBall
  intro y hy
  have hy' : y ∈ surfaceBoundaryOverlap e d := hy.1
  obtain ⟨hyE, hyD⟩ := mem_surfaceBoundaryOverlap_iff.1 hy'
  let x := e.symm (surfaceBoundaryModelPoint y)
  have hx : x ∈ e.source := e.map_target hyE
  have heq : e x = surfaceBoundaryModelPoint y := e.right_inv hyE
  have hb : (𝓡∂ 2).IsBoundaryPoint x := by
    apply (surfaceBoundaryPoint_iff_chart_zero he hx).2
    rw [heq]
    exact surfaceBoundaryLine_normal y
  have hzO : chartToNormalPlane ((e x).val) ∈ O := by
    rw [heq, show (surfaceBoundaryModelPoint y).val = surfaceBoundaryLine y from rfl,
      chartToNormalPlane_boundary]
    exact hy.2
  have hy₀ : (e x).val 1 = y := by
    rw [heq]
    exact surfaceBoundaryLine_tangent y
  obtain ⟨s, hs, ha⟩ :=
    exists_surfaceBoundaryTrace_ae_eq_of_overlap_values he hd hx hyD hb horient hp hO hzO u v huv
  rw [hy₀] at ha
  exact ⟨s, hs, ha⟩

#print axioms PLaplaceGenus.exists_surfaceBoundaryTrace_pullback
#print axioms PLaplaceGenus.exists_surfaceBoundaryTrace_ae_eq_of_overlap_values
#print axioms PLaplaceGenus.surfaceBoundaryTrace_ae_eq_of_overlap_values

end PLaplaceGenus
