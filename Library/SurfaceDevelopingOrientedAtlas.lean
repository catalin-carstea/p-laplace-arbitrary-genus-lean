import SurfaceDevelopingTransportSolvability

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart

local notation "H" => EuclideanHalfSpace 2
local notation "E" => ChartPlane
local notation "SB" => (𝓡∂ 2)
local notation "IE" => (𝓘(ℝ, E))

variable {M : Type*} [TopologicalSpace M] [cs : ChartedSpace H M] [smooth : IsManifold SB ∞ M]

/-- Enlarge the selected atlas to all compatible charts, keeping each preferred
chart. In particular, the extended preferred charts still define the same
manifold derivatives and interior. -/
@[instance_reducible] def surfaceDevelopingMaximalChartedSpace (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold SB ∞ M] : ChartedSpace H M where
  atlas := IsManifold.maximalAtlas SB ∞ M
  chartAt := chartAt H
  mem_chart_source := mem_chart_source H
  chart_mem_atlas := IsManifold.chart_mem_maximalAtlas (I := SB) (n := ∞)

theorem surfaceMaximalChartedSpace_isManifold :
    let : ChartedSpace H M := surfaceDevelopingMaximalChartedSpace M
    IsManifold SB ∞ M := by
  have compatible {e d : OpenPartialHomeomorph M H}
      (he : e ∈ IsManifold.maximalAtlas SB ∞ M)
      (hd : d ∈ IsManifold.maximalAtlas SB ∞ M) :
      e.symm.trans d ∈ contDiffGroupoid ∞ SB :=
    IsManifold.compatible_of_mem_maximalAtlas he hd
  let : ChartedSpace H M := surfaceDevelopingMaximalChartedSpace M
  let : HasGroupoid M (contDiffGroupoid ∞ SB) :=
    ⟨fun he hd => compatible he hd⟩
  exact IsManifold.mk' SB ∞ M

omit [ChartedSpace H M] [IsManifold SB ∞ M] in
private theorem uniqueDiffOn_chartTarget (e : OpenPartialHomeomorph M H) :
    UniqueDiffOn ℝ (e.extend SB).target := by
  rw [e.extend_target, inter_comm]
  exact (SB).uniqueDiffOn.inter (e.open_target.preimage (SB).continuous_symm)

omit [IsManifold SB ∞ M] in
private theorem contDiffOn_developingRead (κ : M → E) (hκ : ContMDiff SB IE ∞ κ)
    (e : OpenPartialHomeomorph M H) (he : e ∈ IsManifold.maximalAtlas SB ∞ M) :
    ContDiffOn ℝ ∞ (κ ∘ (e.extend SB).symm) (e.extend SB).target :=
  (e.extend_target' (I := SB)).symm ▸ (hκ.comp_contMDiffOn (contMDiffOn_extend_symm he)).contDiffOn

omit [IsManifold SB ∞ M] in
/-- Positive determinants of two reads of the same developing map force the
extended transition to have positive determinant, including on the flat edge. -/
theorem surfaceDeveloping_pos_transition (κ : M → E) (hκ : ContMDiff SB IE ∞ κ)
    (e d : OpenPartialHomeomorph M H)
    (he : e ∈ IsManifold.maximalAtlas SB ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas SB ∞ M)
    (hDe : ∀ q ∈ (e.extend SB).target,
      0 < (fderivWithin ℝ (κ ∘ (e.extend SB).symm) (e.extend SB).target q).det)
    (hDd : ∀ q ∈ (d.extend SB).target,
      0 < (fderivWithin ℝ (κ ∘ (d.extend SB).symm) (d.extend SB).target q).det)
    {q : E} (hq : q ∈ ((SB).extendCoordChange e d).source) :
    0 < (fderivWithin ℝ ((SB).extendCoordChange e d) ((SB).extendCoordChange e d).source q).det := by
  let φ := (SB).extendCoordChange e d
  let Fe := κ ∘ (e.extend SB).symm
  let Fd := κ ∘ (d.extend SB).symm
  have hmaps : MapsTo φ φ.source (d.extend SB).target :=
    φ.mapsTo.mono_right (fun _ hz => hz.1)
  have hsub : φ.source ⊆ (e.extend SB).target := fun _ hz => hz.1
  have hφ := (SB).contDiffOn_extendCoordChange he hd
  have hFe := contDiffOn_developingRead κ hκ e he
  have hFd := contDiffOn_developingRead κ hκ d hd
  have hu := (SB).uniqueDiffOn_extendCoordChange_source q hq
  have hEq : EqOn (Fd ∘ φ) Fe φ.source := by
    intro y hy
    change κ ((d.extend SB).symm ((d.extend SB) ((e.extend SB).symm y))) =
      κ ((e.extend SB).symm y)
    have hy' : (e.extend SB).symm y ∈ (d.extend SB).source := hy.2
    rw [(d.extend SB).left_inv hy']
  have hChain :
      (fderivWithin ℝ Fd (d.extend SB).target (φ q)).comp (fderivWithin ℝ φ φ.source q) =
        fderivWithin ℝ Fe (e.extend SB).target q := by
    rw [← fderivWithin_comp q ((hFd _ (hmaps hq)).differentiableWithinAt (by simp))
      ((hφ q hq).differentiableWithinAt (by simp)) hmaps hu,
      fderivWithin_congr' hEq hq]
    exact fderivWithin_subset hsub hu ((hFe q (hsub hq)).differentiableWithinAt (by simp))
  have hprod := congrArg ContinuousLinearMap.det hChain
  change LinearMap.det
      ((fderivWithin ℝ Fd (d.extend SB).target (φ q)).toLinearMap ∘ₗ
        (fderivWithin ℝ φ φ.source q).toLinearMap) = _ at hprod
  rw [LinearMap.det_comp] at hprod
  have hpos : 0 < (fderivWithin ℝ Fd (d.extend SB).target (φ q)).det *
      (fderivWithin ℝ φ φ.source q).det := by
    change 0 < LinearMap.det (fderivWithin ℝ Fd (d.extend SB).target (φ q)).toLinearMap *
      LinearMap.det (fderivWithin ℝ φ φ.source q).toLinearMap
    rw [hprod]
    exact hDe q (hsub hq)
  exact pos_of_mul_pos_right hpos (hDd (φ q) (hmaps hq)).le

private def tangentialReflection : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E -
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).smulRight
      (2 • EuclideanSpace.basisFun (Fin 2) ℝ 1)

@[simp] private theorem tangentialReflection_zero (q : E) :
    tangentialReflection q 0 = q 0 := by
  simp [tangentialReflection, EuclideanSpace.basisFun_apply]

@[simp] private theorem tangentialReflection_one (q : E) :
    tangentialReflection q 1 = -q 1 := by
  simp [tangentialReflection, EuclideanSpace.basisFun_apply]
  ring

private theorem tangentialReflection_involutive : Involutive tangentialReflection := by
  intro q
  ext i
  fin_cases i <;> simp

private theorem det_tangentialReflection : tangentialReflection.det = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  change tangentialReflection.toLinearMap.det = _
  rw [← LinearMap.det_toMatrix b]
  rw [Matrix.det_fin_two]
  norm_num [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply]

private def halfSpaceTangentialReflection : H ≃ₜ H where
  toFun q := ⟨tangentialReflection q.val, by simpa using q.property⟩
  invFun q := ⟨tangentialReflection q.val, by simpa using q.property⟩
  left_inv q := Subtype.ext (tangentialReflection_involutive q.val)
  right_inv q := Subtype.ext (tangentialReflection_involutive q.val)
  continuous_toFun := (tangentialReflection.continuous.comp continuous_subtype_val).subtype_mk (fun q => by
    change 0 ≤ tangentialReflection q.val 0
    simpa using q.property)
  continuous_invFun := (tangentialReflection.continuous.comp continuous_subtype_val).subtype_mk (fun q => by
    change 0 ≤ tangentialReflection q.val 0
    simpa using q.property)

private theorem contMDiff_halfSpaceTangentialReflection :
    ContMDiff SB SB ∞ halfSpaceTangentialReflection := by
  have h : ContMDiff SB IE ∞ (tangentialReflection ∘ SB) :=
    tangentialReflection.contDiff.contMDiff.comp (SB).contMDiff
  have hmap : MapsTo (tangentialReflection ∘ SB) univ (range SB) := by
    intro q _
    exact ⟨halfSpaceTangentialReflection q, rfl⟩
  have h' := (SB).contMDiffOn_symm.comp h.contMDiffOn hmap
  apply contMDiffOn_univ.mp
  exact h'.congr (fun q _ => ((SB).left_inv (halfSpaceTangentialReflection q)).symm)

private theorem developingRead_det_preferred_ne_zero (κ : M → E)
    (hκ : ContMDiff SB IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv SB IE κ x)) (x : M) :
    let e := chartAt H x
    (fderivWithin ℝ (κ ∘ (e.extend SB).symm) (e.extend SB).target (e.extend SB x)).det ≠ 0 := by
  let e := chartAt H x
  let q := e.extend SB x
  let F := κ ∘ (e.extend SB).symm
  have hx : x ∈ e.source := mem_chart_source H x
  have hq : q ∈ (e.extend SB).target := (e.extend SB).map_source (by rwa [OpenPartialHomeomorph.extend_source])
  have hF := contDiffOn_developingRead κ hκ e (IsManifold.chart_mem_maximalAtlas x)
  have hd := (hF q hq).differentiableWithinAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hd' : DifferentiableWithinAt ℝ F (range SB) q :=
    hd.mono_of_mem_nhdsWithin (e.extend_target_mem_nhdsWithin hx)
  have hEq : fderivWithin ℝ F (e.extend SB).target q = mfderiv SB IE κ x := by
    rw [fderivWithin_subset e.extend_target_subset_range (uniqueDiffOn_chartTarget e q hq) hd']
    rw [mfderiv, ite_eq_left ((hκ x).mdifferentiableAt (by simp))]
    rfl
  change (fderivWithin ℝ F (e.extend SB).target q).det ≠ 0
  rw [hEq]
  exact fun h => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h)
    (LinearMap.ker_eq_bot.mpr (hImm x))

private theorem reflectedChart_mem_maximalAtlas (e : OpenPartialHomeomorph M H)
    (he : e ∈ IsManifold.maximalAtlas SB ∞ M) :
    e.transHomeomorph halfSpaceTangentialReflection ∈ IsManifold.maximalAtlas SB ∞ M := by
  let d := e.transHomeomorph halfSpaceTangentialReflection
  have hsm := contMDiff_halfSpaceTangentialReflection
  have hd : d.source = e.source := rfl
  apply d.mem_maximalAtlas_of_contMDiffOn
  · exact hsm.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas he).mono hd.le)
  · change ContMDiffOn SB SB ∞ (e.symm ∘ halfSpaceTangentialReflection.symm) d.target
    have hinv : ContMDiff SB SB ∞ halfSpaceTangentialReflection.symm := hsm
    exact (contMDiffOn_symm_of_mem_maximalAtlas he).comp hinv.contMDiffOn
      (fun _ hq => hq)

omit [IsManifold SB ∞ M] in
set_option maxHeartbeats 600000 in
private theorem developingRead_det_reflected (κ : M → E) (hκ : ContMDiff SB IE ∞ κ)
    (e : OpenPartialHomeomorph M H) (he : e ∈ IsManifold.maximalAtlas SB ∞ M)
    (x : M) (hx : x ∈ e.source) :
    let d := e.transHomeomorph halfSpaceTangentialReflection
    (fderivWithin ℝ (κ ∘ (d.extend SB).symm) (d.extend SB).target (d.extend SB x)).det =
      -(fderivWithin ℝ (κ ∘ (e.extend SB).symm) (e.extend SB).target (e.extend SB x)).det := by
  let d := e.transHomeomorph halfSpaceTangentialReflection
  let R := tangentialReflection
  let F := κ ∘ (e.extend SB).symm
  let G := κ ∘ (d.extend SB).symm
  let q := d.extend SB x
  have hq : q ∈ (d.extend SB).target := (d.extend SB).map_source (by rwa [OpenPartialHomeomorph.extend_source])
  have hRz (z : H) : (SB) (halfSpaceTangentialReflection.symm z) = R ((SB) z) := by
    rfl
  have hm : MapsTo R (d.extend SB).target (e.extend SB).target := by
    intro y hy
    rw [d.extend_target'] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [e.extend_target']
    exact ⟨halfSpaceTangentialReflection.symm z, hz, hRz z⟩
  have heq : EqOn (F ∘ R) G (d.extend SB).target := by
    intro y hy
    rw [d.extend_target'] at hy
    obtain ⟨z, _, rfl⟩ := hy
    change κ (e.symm ((SB).symm (R ((SB) z)))) =
      κ (e.symm (halfSpaceTangentialReflection.symm ((SB).symm ((SB) z))))
    rw [← hRz, (SB).left_inv, (SB).left_inv]
  have hR : R q = e.extend SB x := tangentialReflection_involutive _
  have hF := contDiffOn_developingRead κ hκ e he
  have hu := uniqueDiffOn_chartTarget d q hq
  have hChain := fderivWithin_comp q
    ((hF _ (hm hq)).differentiableWithinAt (by simp))
    R.differentiableAt.differentiableWithinAt hm hu
  rw [fderivWithin_congr' heq hq, R.hasFDerivAt.hasFDerivWithinAt.fderivWithin hu, hR] at hChain
  change (fderivWithin ℝ G (d.extend SB).target q).det = _
  rw [hChain]
  change LinearMap.det ((fderivWithin ℝ F (e.extend SB).target (e.extend SB x)).toLinearMap ∘ₗ
    R.toLinearMap) = _
  rw [LinearMap.det_comp, show R.toLinearMap.det = -1 from det_tangentialReflection, mul_neg_one]

/-- Each point admits a half-plane chart on which the developing map has
positive Jacobian, measured by the within derivative on the full chart target. -/
theorem exists_surfaceDeveloping_pos_chart_subset (κ : M → E) (hκ : ContMDiff SB IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv SB IE κ x)) (x : M) {U : Set M} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ e : OpenPartialHomeomorph M H, e ∈ IsManifold.maximalAtlas SB ∞ M ∧ x ∈ e.source ∧ e.source ⊆ U ∧
      ∀ q ∈ (e.extend SB).target,
        0 < (fderivWithin ℝ (κ ∘ (e.extend SB).symm) (e.extend SB).target q).det := by
  have hcenter :
      ∃ e : OpenPartialHomeomorph M H, e ∈ IsManifold.maximalAtlas SB ∞ M ∧ x ∈ e.source ∧
      0 < (fderivWithin ℝ (κ ∘ (e.extend SB).symm) (e.extend SB).target
        (e.extend SB x)).det := by
    let e := chartAt H x
    have he : e ∈ IsManifold.maximalAtlas SB ∞ M := IsManifold.chart_mem_maximalAtlas x
    have hx : x ∈ e.source := mem_chart_source H x
    rcases lt_or_gt_of_ne (developingRead_det_preferred_ne_zero κ hκ hImm x) with hn | hp
    · refine ⟨e.transHomeomorph halfSpaceTangentialReflection,
        reflectedChart_mem_maximalAtlas e he, hx, ?_⟩
      rw [developingRead_det_reflected κ hκ e he x hx]
      exact neg_pos.mpr hn
    · exact ⟨e, he, hx, hp⟩
  obtain ⟨e, he, hx, hp⟩ := hcenter
  let Q := e.extend SB
  let F := κ ∘ Q.symm
  let J (q : E) := (fderivWithin ℝ F Q.target q).det
  have hF := contDiffOn_developingRead κ hκ e he
  have hJ : ContinuousOn J Q.target :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hF.continuousOn_fderivWithin (uniqueDiffOn_chartTarget e) (by simp))
  have hJQ : ContinuousOn (J ∘ Q) e.source := by
    rw [← e.extend_source (I := SB)]
    exact hJ.comp e.continuousOn_extend Q.mapsTo
  let V := (e.source ∩ (J ∘ Q) ⁻¹' Ioi 0) ∩ U
  have hV : IsOpen V := (hJQ.isOpen_inter_preimage e.open_source isOpen_Ioi).inter hU
  let d := e.restr V
  have hds : d.source = V := by
    rw [OpenPartialHomeomorph.restr_source' _ _ hV,
      inter_eq_right.mpr (inter_subset_left.trans inter_subset_left)]
  refine ⟨d, restr_mem_maximalAtlas (contDiffGroupoid ∞ SB) he hV, ?_,
    hds.symm ▸ inter_subset_right, ?_⟩
  · rw [hds]
    exact ⟨⟨hx,hp⟩,hxU⟩
  · intro q hq
    have hUq : (d.extend SB).symm q ∈ V := by
      rw [← hds, ← d.extend_source (I := SB)]
      exact (d.extend SB).map_target hq
    have hqe : q ∈ Q.target := by
      have h := Q.map_source (by rw [e.extend_source]; exact hUq.1.1)
      have heq : Q ((d.extend SB).symm q) = q := (d.extend SB).right_inv hq
      rwa [heq] at h
    have hsub : (d.extend SB).target ⊆ Q.target := by
      intro z hz
      have hU' : (d.extend SB).symm z ∈ V := by
        rw [← hds, ← d.extend_source (I := SB)]
        exact (d.extend SB).map_target hz
      have h := Q.map_source (by rw [e.extend_source]; exact hU'.1.1)
      exact (d.extend SB).right_inv hz ▸ h
    change 0 < (fderivWithin ℝ F (d.extend SB).target q).det
    rw [fderivWithin_subset hsub (uniqueDiffOn_chartTarget d q hq)
      ((hF q hqe).differentiableWithinAt (by simp))]
    have hpq : 0 < J (Q ((d.extend SB).symm q)) := hUq.1.2
    exact (d.extend SB).right_inv hq ▸ hpq

/-- Each point admits a half-plane chart on which the developing map has
positive Jacobian, measured by the within derivative on the full chart target. -/
theorem exists_surfaceDeveloping_pos_chart (κ : M → E) (hκ : ContMDiff SB IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv SB IE κ x)) (x : M) :
    ∃ e : OpenPartialHomeomorph M H, e ∈ IsManifold.maximalAtlas SB ∞ M ∧ x ∈ e.source ∧
      ∀ q ∈ (e.extend SB).target,
        0 < (fderivWithin ℝ (κ ∘ (e.extend SB).symm) (e.extend SB).target q).det := by
  obtain ⟨e,he,hx,_,hdet⟩ :=
    exists_surfaceDeveloping_pos_chart_subset κ hκ hImm x isOpen_univ (mem_univ x)
  exact ⟨e,he,hx,hdet⟩

/-- The developing map determines a finite oriented half-plane atlas, with an
inner cover, a boundary-centered chart and a smooth subordinate partition.
The atlas is used with the original preferred charts. -/
theorem exists_surfaceDeveloping_orientedAtlas_subordinate [T2Space M] [CompactSpace M]
    (κ : M → E) (hκ : ContMDiff SB IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv SB IE κ x))
    (U : M → Set M) (hU : ∀ x, IsOpen (U x)) (hxU : ∀ x, x ∈ U x)
    {anchor : M} (hanchor : (SB).IsBoundaryPoint anchor) :
    let : ChartedSpace H M := surfaceDevelopingMaximalChartedSpace M
    ∃ (s : Finset M) (c : (i : s) → RelativelyCompactSurfaceChart M),
      (∀ i, (c i).chart ∈ atlas H M) ∧
      (∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
        0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
          ((c i).coordinateChange (c j)).source q).det) ∧
      (⋃ i, (c i).innerSource) = univ ∧
      (∃ root, (c root).center.val 0 = 0) ∧
      (∃ ρ : SmoothPartitionOfUnity s SB M univ, ρ.IsSubordinate (fun i => (c i).source)) ∧
      (∀ i q, q ∈ (c i).domain →
        0 < (euclideanJacobian (fderiv ℝ (κ ∘ (c i).coordinates.symm) q)).det) ∧
      (∀ i, (c i).source ⊆ U i.val) := by
  choose e he hsource hsub hdet using fun x =>
    exists_surfaceDeveloping_pos_chart_subset κ hκ hImm x (hU x) (hxU x)
  obtain ⟨s, hs, c, hc, hcenter, hcover, hinner⟩ :=
    exists_finite_surfaceCharts_innerSource e hsource anchor
  have hcharts (i : s) : (c i).chart ∈ IsManifold.maximalAtlas SB ∞ M := hc i ▸ he i
  have hreads (i : s) : ∀ q ∈ (c i).coordinates.target,
      0 < (fderivWithin ℝ (κ ∘ (c i).coordinates.symm) (c i).coordinates.target q).det := by
    simpa only [coordinates, hc i] using hdet i.val
  have horient (i j : s) (q : E) (hq : q ∈ ((c i).coordinateChange (c j)).source) :
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det :=
    surfaceDeveloping_pos_transition κ hκ (c i).chart (c j).chart
      (hcharts i) (hcharts j) (hreads i) (hreads j) hq
  have hnew : letI : ChartedSpace H M := surfaceDevelopingMaximalChartedSpace M
      IsManifold SB ∞ M := surfaceMaximalChartedSpace_isManifold
  let : ChartedSpace H M := surfaceDevelopingMaximalChartedSpace M
  let : IsManifold SB ∞ M := hnew
  obtain ⟨ρ, hρ⟩ := exists_surfaceChart_partition c hcover
  let root : s := ⟨anchor, hs⟩
  have hroot : (c root).center.val 0 = 0 :=
    (c root).center_on_model_boundary (hcharts root) (hc root ▸ hsource anchor)
      (hcenter root) hanchor
  refine ⟨s, c, hcharts, horient, hinner, ⟨root, hroot⟩, ⟨ρ, hρ⟩, ?_,
    fun i => (c i).source_subset.trans (hc i ▸ hsub i.val)⟩
  intro i q hq
  have hpos : 0 < q 0 := hq.2
  have hq' : q ∈ (c i).coordinates.target := by
    let y : H := ⟨q, hpos.le⟩
    rw [OpenPartialHomeomorph.extend_target']
    exact ⟨y, (c i).closedBall_subset_target (Metric.ball_subset_closedBall hq.1), rfl⟩
  have hqint : q ∈ interior (c i).coordinates.target := by
    rw [coordinates, OpenPartialHomeomorph.extend_target'] at hq'
    obtain ⟨y, hy, rfl⟩ := hq'
    apply (c i).chart.mem_interior_extend_target hy
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact hpos
  simpa only [euclideanJacobian, LinearMap.det_toMatrix,
    ContinuousLinearMap.det, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hqint)]
    using hreads i q hq'

/-- The developing map determines a finite oriented half-plane atlas, with an
inner cover, a boundary-centered chart and a smooth subordinate partition.
The atlas is used with the original preferred charts. -/
theorem exists_surfaceDeveloping_orientedAtlas [T2Space M] [CompactSpace M]
    (κ : M → E) (hκ : ContMDiff SB IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv SB IE κ x))
    {anchor : M} (hanchor : (SB).IsBoundaryPoint anchor) :
    let : ChartedSpace H M := surfaceDevelopingMaximalChartedSpace M
    ∃ (s : Finset M) (c : (i : s) → RelativelyCompactSurfaceChart M),
      (∀ i, (c i).chart ∈ atlas H M) ∧
      (∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
        0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
          ((c i).coordinateChange (c j)).source q).det) ∧
      (⋃ i, (c i).innerSource) = univ ∧
      (∃ root, (c root).center.val 0 = 0) ∧
      (∃ ρ : SmoothPartitionOfUnity s SB M univ, ρ.IsSubordinate (fun i => (c i).source)) ∧
      (∀ i q, q ∈ (c i).domain →
        0 < (euclideanJacobian (fderiv ℝ (κ ∘ (c i).coordinates.symm) q)).det) := by
  obtain ⟨s,c,hc,horient,hcover,hroot,hpart,hdet,_⟩ :=
    exists_surfaceDeveloping_orientedAtlas_subordinate κ hκ hImm
      (fun _ => univ) (fun _ => isOpen_univ) (fun _ => mem_univ _) hanchor
  exact ⟨s,c,hc,horient,hcover,hroot,hpart,hdet⟩

/-- The enlarged atlas has the same preferred-chart derivative. -/
theorem mfderiv_surfaceMaximalChartedSpace {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : M → V) (x : M) :
    let D := mfderiv SB 𝓘(ℝ, V) f x
    letI : ChartedSpace H M := surfaceDevelopingMaximalChartedSpace M
    mfderiv SB 𝓘(ℝ, V) f x = D := by
  let D := mfderiv SB 𝓘(ℝ, V) f x
  let P := MDifferentiableAt SB 𝓘(ℝ, V) f x
  let : ChartedSpace H M := surfaceDevelopingMaximalChartedSpace M
  have hP : MDifferentiableAt SB 𝓘(ℝ, V) f x ↔ P := by
    simp only [P, MDifferentiableAt, ChartedSpace.LiftPropAt, ChartedSpace.liftPropWithinAt_iff']
    rfl
  change mfderiv SB 𝓘(ℝ, V) f x = D
  unfold D mfderiv
  by_cases h : P
  · rw [ite_eq_left (hP.mpr h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun h' => h (hP.mp h')), ite_eq_right h]
    rfl

theorem contMDiffWithinAt_surfaceMaximalChartedSpace {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f : M → V) (S : Set M) (x : M) :
    let P := ContMDiffWithinAt SB 𝓘(ℝ, V) ∞ f S x
    letI : ChartedSpace H M := surfaceDevelopingMaximalChartedSpace M
    ContMDiffWithinAt SB 𝓘(ℝ, V) ∞ f S x ↔ P := by
  simp only [ContMDiffWithinAt, ChartedSpace.liftPropWithinAt_iff']
  rfl

namespace DirichletHolder

local notation "IR" => (𝓘(ℝ, ℝ))

/-- On a compact connected bordered surface with a developing immersion, the
coupled transport equations can be solved for arbitrary smooth real sources. -/
theorem exists_surfaceDevelopingTransport_interior_of_immersion
    [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    (κ : M → E) (hκ : ContMDiff SB IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv SB IE κ x))
    {anchor : M} (hanchor : (SB).IsBoundaryPoint anchor)
    (G₁ G₂ : M → ℝ) (hG₁ : ContMDiff SB IR ∞ G₁) (hG₂ : ContMDiff SB IR ∞ G₂) :
    ∃ b θ : M → ℝ, ContMDiffOn SB IR ∞ b ((SB).interior M) ∧
      ContMDiffOn SB IR ∞ θ ((SB).interior M) ∧
      (∀ x ∈ (SB).interior M, surfaceDevelopingDualDerivative κ 0 b x -
        surfaceDevelopingDualDerivative κ 1 θ x = G₁ x) ∧
      (∀ x ∈ (SB).interior M, surfaceDevelopingDualDerivative κ 0 θ x +
        surfaceDevelopingDualDerivative κ 1 b x = G₂ x) := by
  have hAtlas := exists_surfaceDeveloping_orientedAtlas κ hκ hImm hanchor
  have hnew : letI : ChartedSpace H M := surfaceDevelopingMaximalChartedSpace M
      IsManifold SB ∞ M := surfaceMaximalChartedSpace_isManifold
  let : ChartedSpace H M := surfaceDevelopingMaximalChartedSpace M
  let : IsManifold SB ∞ M := hnew
  obtain ⟨s, c, hc, horient, hcover, ⟨root, hroot⟩, ⟨ρ, hρ⟩, hdet⟩ := hAtlas
  have hdκ (x : M) := mfderiv_surfaceMaximalChartedSpace (cs := cs) (smooth := smooth) κ x
  have hκ' : ContMDiff SB IE ∞ κ := fun x =>
    (contMDiffWithinAt_surfaceMaximalChartedSpace (cs := cs) (smooth := smooth) κ univ x).mpr
      (hκ x)
  have hImm' (x : M) : Injective (mfderiv SB IE κ x) := by
    rw [hdκ x]
    exact hImm x
  have hG₁' : ContMDiff SB IR ∞ G₁ := fun x =>
    (contMDiffWithinAt_surfaceMaximalChartedSpace (cs := cs) (smooth := smooth) G₁ univ x).mpr
      (hG₁ x)
  have hG₂' : ContMDiff SB IR ∞ G₂ := fun x =>
    (contMDiffWithinAt_surfaceMaximalChartedSpace (cs := cs) (smooth := smooth) G₂ univ x).mpr
      (hG₂ x)
  obtain ⟨b, θ, hb, hθ, h₁, h₂⟩ := exists_surfaceDevelopingTransport_interior
    c hc horient hcover root hroot ρ hρ κ hκ' hImm' hdet G₁ G₂ hG₁' hG₂'
  have hdb (x : M) := mfderiv_surfaceMaximalChartedSpace (cs := cs) (smooth := smooth) b x
  have hdθ (x : M) := mfderiv_surfaceMaximalChartedSpace (cs := cs) (smooth := smooth) θ x
  refine ⟨b, θ, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (contMDiffWithinAt_surfaceMaximalChartedSpace (cs := cs) (smooth := smooth) b _ x).mp
      (hb x hx)
  · intro x hx
    exact (contMDiffWithinAt_surfaceMaximalChartedSpace (cs := cs) (smooth := smooth) θ _ x).mp
      (hθ x hx)
  · intro x hx
    have h := h₁ x hx
    unfold surfaceDevelopingDualDerivative surfaceDevelopingDualVector at h ⊢
    rw [hdb x, hdθ x, hdκ x] at h
    exact h
  · intro x hx
    have h := h₂ x hx
    unfold surfaceDevelopingDualDerivative surfaceDevelopingDualVector at h ⊢
    rw [hdb x, hdθ x, hdκ x] at h
    exact h

/-- The transport equations can also be solved on closed subsets of an open
source region, using the developing map to select the solving atlas. -/
theorem exists_surfaceDevelopingTransport_on_closed_subset_of_immersion
    [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    (κ : M → E) (hκ : ContMDiff SB IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv SB IE κ x))
    {anchor : M} (hanchor : (SB).IsBoundaryPoint anchor)
    {U K : Set M} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (G₁ G₂ : M → ℝ) (hG₁ : ContMDiffOn SB IR ∞ G₁ U) (hG₂ : ContMDiffOn SB IR ∞ G₂ U) :
    ∃ b θ : M → ℝ, ContMDiffOn SB IR ∞ b ((SB).interior M) ∧
      ContMDiffOn SB IR ∞ θ ((SB).interior M) ∧
      (∀ x ∈ K ∩ (SB).interior M, surfaceDevelopingDualDerivative κ 0 b x -
        surfaceDevelopingDualDerivative κ 1 θ x = G₁ x) ∧
      (∀ x ∈ K ∩ (SB).interior M, surfaceDevelopingDualDerivative κ 0 θ x +
        surfaceDevelopingDualDerivative κ 1 b x = G₂ x) := by
  obtain ⟨F₁, hF₁⟩ := exists_surfaceCompactSmoothTest_eq_near_closed hU hK hKU hG₁
  obtain ⟨F₂, hF₂⟩ := exists_surfaceCompactSmoothTest_eq_near_closed hU hK hKU hG₂
  obtain ⟨b, θ, hb, hθ, hP₁, hP₂⟩ := exists_surfaceDevelopingTransport_interior_of_immersion
    κ hκ hImm hanchor F₁.val F₂.val F₁.property.1 F₂.property.1
  exact ⟨b, θ, hb, hθ, fun x hx => (hP₁ x hx.2).trans (hF₁.self_of_nhdsSet hx.1),
    fun x hx => (hP₂ x hx.2).trans (hF₂.self_of_nhdsSet hx.1)⟩

end DirichletHolder

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceMaximalChartedSpace_isManifold
#print axioms PLaplaceGenus.surfaceDeveloping_pos_transition

#print axioms PLaplaceGenus.exists_surfaceDeveloping_orientedAtlas
#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceDevelopingTransport_interior_of_immersion
#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceDevelopingTransport_on_closed_subset_of_immersion
