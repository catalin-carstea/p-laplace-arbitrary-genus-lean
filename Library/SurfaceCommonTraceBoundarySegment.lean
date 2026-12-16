import SurfaceBoundaryLocalC1Sign
import SurfaceBoundaryIntrinsicCovector
import SurfaceFlatCoefficientExtension

noncomputable section

open Filter Function Set MeasureTheory TopologicalSpace TauCeti Matrix Metric InnerProductSpace
open scoped Manifold ContDiff ENNReal Topology Gradient

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "Iₙ" => chartToNormalPlane

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold HS ∞ M]

/-- A manifold C¹ representative has a C¹ read on the exact closed
chart core. This is the finite-regularity version of the smooth read. -/
private theorem c1_coordinateClosure (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas H M) {F : M → ℝ} (hF : ContMDiff HS IR 1 F) :
    ContDiffOn ℝ 1 (F ∘ c.coordinates.symm) c.coordinateClosure := by
  have ht : c.coordinateClosure ⊆ c.coordinates.target := by
    rintro q ⟨x,hx,rfl⟩
    apply c.coordinates.map_source
    simpa only [coordinates,OpenPartialHomeomorph.extend_source] using c.compact_closure_source.2 hx
  apply ContDiffOn.mono (s := c.coordinates.target) _ ht
  intro q hq
  have hx : c.coordinates.symm q ∈ c.chart.source := by
    simpa only [coordinates,OpenPartialHomeomorph.extend_source] using c.coordinates.map_target hq
  have h := (contMDiffWithinAt_iff_source_of_mem_maximalAtlas (s := univ)
    (IsManifold.subset_maximalAtlas hc) hx).1
      ((hF (c.coordinates.symm q)).contMDiffWithinAt)
  rw [contMDiffWithinAt_iff_contDiffWithinAt] at h
  simp only [preimage_univ,univ_inter,coordinates,c.coordinates.right_inv hq] at h
  exact h.mono (c.chart.extend_target_subset_range (I := HS))

omit [T2Space M] [IsManifold HS ∞ M] in
/-- An arbitrarily small closed normal-first rectangle can be centered
on a prescribed boundary coordinate in a given open window. -/
private theorem exists_boundary_rectangle_in_open (c : RelativelyCompactSurfaceChart M)
    {O : Set NormalPlane} (hO : IsOpen O)
    (hOinner : O ⊆ ball (Iₙ c.center.val) (c.radius / 2))
    {y : ℝ} (hy : Iₙ (chartProductCoordinates.symm (0,y)) ∈ O) :
    ∃ r : SurfaceBoundaryRectangle c, y ∈ r.face ∧
      chartProductCoordinates ⁻¹' r.closedPositive ⊆ Iₙ ⁻¹' O := by
  let U := (Iₙ ∘ chartProductCoordinates.symm) ⁻¹' O
  have hU : IsOpen U := hO.preimage (chartToNormalPlane.continuous.comp chartProductCoordinates.symm.continuous)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (show (0,y) ∈ U from hy))
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hbox : Icc (-ε) ε ×ˢ Icc (y-ε) (y+ε) ⊆ U := by
    intro z hz
    apply hball
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_lt, abs_lt]
    obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := hz
    dsimp [ε] at ha hb hc hd
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  let r : SurfaceBoundaryRectangle c :=
    ⟨ε,y-ε,y+ε,hε,by linarith,fun z hz => by
      have hb := hOinner (hbox hz)
      change dist (Iₙ (chartProductCoordinates.symm z)) (Iₙ c.center.val) < c.radius/2 at hb
      rw [chartToNormalPlane.dist_map] at hb
      exact mem_ball.mpr (hb.trans_le (half_le_self c.radius_pos.le))⟩
  refine ⟨r,⟨sub_lt_self _ hε,lt_add_of_pos_right _ hε⟩,?_⟩
  intro q hq
  have hz : chartProductCoordinates q ∈ r.closedPositive := hq
  have h := hbox (show chartProductCoordinates q ∈ Icc (-ε) ε ×ˢ Icc (y-ε) (y+ε) from
    ⟨⟨(neg_nonpos.mpr hε.le).trans hz.1.1,hz.1.2⟩,hz.2⟩)
  change Iₙ (chartProductCoordinates.symm (chartProductCoordinates q)) ∈ O at h
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  exact h

private theorem chartComplexIso_gradient_eq_coordinate_ofLp (v : E → ℝ) (x : E) :
    WithLp.ofLp (∇ v x) = chartDifferential v x := by
  funext k
  change (∇ v x) k = fderiv ℝ v x (EuclideanSpace.basisFun (Fin 2) ℝ k)
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_comm, EuclideanSpace.basisFun_inner]

variable {ι : Type*} [CompactSpace M] [PreconnectedSpace M] [Fintype ι]
  {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas H M)
  (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc ho hp hpTop

attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

set_option maxHeartbeats 7500000 in
set_option synthInstance.maxHeartbeats 220000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual C¹ representatives of common-trace weak solutions have a
nonvanishing straight-line differential segment on the whole boundary.
The equal symmetric response is the existing variational premise. -/
theorem surfaceBoundary_nonzero_differentialSegment_of_commonTrace
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g₀ g₁ : SurfaceMetricInCharts c) (σ₀ σ₁ : M → ℝ)
    (hσ₀ : Continuous σ₀) (hσ₁ : Continuous σ₁)
    (hσ₀P : ∀ x, 0 < σ₀ x) (hσ₁P : ∀ x, 0 < σ₁ x)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u₀ u₁ : V) (hbase : T u₀ = T u₁)
    (hbaseSmooth : T u₀ ∈ smoothSurfaceTraceSubmodule c hc ho hpTop hp)
    (hweak₀ : let part := surfaceWeightedPartition c hc ho g₀ σ₀ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u₀.val w.val = 0)
    (hweak₁ : let part := surfaceWeightedPartition c hc ho g₁ σ₁ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u₁.val w.val = 0)
    (hS : let E₀ := surfaceReducedEnergy hp hpTop c hc ho g₀ σ₀ ρ hρ
      let E₁ := surfaceReducedEnergy hp hpTop c hc ho g₁ σ₁ ρ hρ
      ∀ k ∈ smoothSurfaceTraceSubmodule c hc ho hpTop hp, ∃ Q : ℝ,
        Tendsto (symmetricSecondQuotient E₀ (T u₀) k) (𝓝[≠] 0) (𝓝 Q) ∧
        Tendsto (symmetricSecondQuotient E₁ (T u₀) k) (𝓝[≠] 0) (𝓝 Q))
    (F₀ F₁ : M → ℝ) (hF₀ : ContMDiff HS IR 1 F₀) (hF₁ : ContMDiff HS IR 1 F₁)
    (hval₀ : ∀ i, (W1p.value (u₀.val i) : E → ℝ) =ᵐ[volume.restrict ((c i).domain : Set E)]
      F₀ ∘ (c i).coordinates.symm)
    (hval₁ : ∀ i, (W1p.value (u₁.val i) : E → ℝ) =ᵐ[volume.restrict ((c i).domain : Set E)]
      F₁ ∘ (c i).coordinates.symm)
    (hNC : ∀ x ∈ (HS).boundary M, mfderiv HS IR F₀ x ≠ 0) :
    ∀ x ∈ (HS).boundary M, ∀ t ∈ Icc (0 : ℝ) 1,
      let D₀ : E →L[ℝ] ℝ := mfderiv HS IR F₀ x
      let D₁ : E →L[ℝ] ℝ := mfderiv HS IR F₁ x
      (1-t) • D₀ + t • D₁ ≠ 0 := by
  intro x hx t ht D₀ D₁
  obtain ⟨j,hj⟩ := mem_iUnion.mp (show x ∈ ⋃ i, (c i).innerSource by rw [hinner]; trivial)
  let d := c j
  let q := d.coordinates x
  have hxS : x ∈ d.source := d.innerSource_subset_source hj
  have hq0 : q 0 = 0 :=
    (surfaceBoundaryPoint_iff_chart_zero (hc j) (d.source_subset hxS)).mp hx
  have hqB : q ∈ ball d.center.val (d.radius/2) := (d.mem_innerSource_iff.mp hj).2
  obtain ⟨U₀,hU₀,hq₀,v₀,hv₀,hEq₀⟩ := d.exists_contDiffOn_extension_at_innerBoundary (hc j)
    x hj hx (c1_coordinateClosure d (hc j) hF₀)
  obtain ⟨U₁,hU₁,hq₁,v₁,hv₁,hEq₁⟩ := d.exists_contDiffOn_extension_at_innerBoundary (hc j)
    x hj hx (c1_coordinateClosure d (hc j) hF₁)
  let U := (U₀ ∩ U₁) ∩ ball d.center.val (d.radius/2)
  let W := chartToNormalPlane.symm ⁻¹' U
  have hW : IsOpen W := ((hU₀.inter hU₁).inter isOpen_ball).preimage chartToNormalPlane.symm.continuous
  have hqW : Iₙ q ∈ W := by
    change chartToNormalPlane.symm (Iₙ q) ∈ U
    rw [chartToNormalPlane.symm_apply_apply]
    exact ⟨⟨hq₀,hq₁⟩,hqB⟩
  obtain ⟨R,hR,hRsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds hqW)
  let O := ball (Iₙ q) R
  let K := closedBall (Iₙ q) R
  have hOW : O ⊆ W := ball_subset_closedBall.trans hRsub
  have hOinner : O ⊆ ball (Iₙ d.center.val) (d.radius/2) := by
    intro y hy
    have hb : chartToNormalPlane.symm y ∈ ball d.center.val (d.radius/2) := (hOW hy).2
    have hb' := chartToNormalPlane.dist_map (chartToNormalPlane.symm y) d.center.val
    rw [chartToNormalPlane.apply_symm_apply] at hb'
    exact mem_ball.mpr (hb'.trans_lt hb)
  let y₀ := q 1
  have hPair : chartProductCoordinates q = (0,y₀) := Prod.ext hq0 rfl
  have hqRead : chartProductCoordinates.symm (0,y₀) = q :=
    chartProductCoordinates.symm_apply_eq.mpr hPair.symm
  have hqO : Iₙ (chartProductCoordinates.symm (0,y₀)) ∈ O := by
    rw [hqRead]
    exact Metric.mem_ball_self hR
  obtain ⟨r,hy₀,hRect⟩ := exists_boundary_rectangle_in_open d isOpen_ball hOinner hqO
  let f₀ := v₀ ∘ chartToNormalPlane.symm
  let f₁ := v₁ ∘ chartToNormalPlane.symm
  have hf₀ : ContDiffOn ℝ 1 f₀ W :=
    hv₀.comp chartToNormalPlane.symm.toContinuousLinearEquiv.contDiff.contDiffOn (fun _ hz => hz.1.1)
  have hf₁ : ContDiffOn ℝ 1 f₁ W :=
    hv₁.comp chartToNormalPlane.symm.toContinuousLinearEquiv.contDiff.contDiffOn (fun _ hz => hz.1.2)
  have hm₀ : f₀ ∘ Iₙ = v₀ := by funext z; simp [f₀]
  have hm₁ : f₁ ∘ Iₙ = v₁ := by funext z; simp [f₁]
  have hEqM₀ : EqOn F₀ (v₀ ∘ d.coordinates) (d.source ∩ d.coordinates ⁻¹' U₀) := by
    intro z hz
    have hzd : d.coordinates z ∈ d.coordinateClosure := ⟨z,subset_closure hz.1,rfl⟩
    have hzs : z ∈ d.coordinates.source := by
      simpa only [coordinates,OpenPartialHomeomorph.extend_source] using d.source_subset hz.1
    have hd := hEq₀ ⟨hz.2,hzd⟩
    rw [Function.comp_apply,d.coordinates.left_inv hzs] at hd
    exact hd.symm
  have hEqM₁ : EqOn F₁ (v₁ ∘ d.coordinates) (d.source ∩ d.coordinates ⁻¹' U₁) := by
    intro z hz
    have hzd : d.coordinates z ∈ d.coordinateClosure := ⟨z,subset_closure hz.1,rfl⟩
    have hzs : z ∈ d.coordinates.source := by
      simpa only [coordinates,OpenPartialHomeomorph.extend_source] using d.source_subset hz.1
    have hd := hEq₁ ⟨hz.2,hzd⟩
    rw [Function.comp_apply,d.coordinates.left_inv hzs] at hd
    exact hd.symm
  have hWeakVal₀ : ∀ᵐ z ∂volume.restrict (d.domain : Set E), Iₙ z ∈ O →
      W1p.value (u₀.val j) z = f₀ (Iₙ z) := by
    filter_upwards [hval₀ j,ae_restrict_mem d.domain.isOpen.measurableSet] with z hz hzD hzO
    have hsub : z ∈ U₀ := by
      have hi : chartToNormalPlane.symm (Iₙ z) ∈ U₀ := (hOW hzO).1.1
      rwa [chartToNormalPlane.symm_apply_apply] at hi
    exact hz.trans ((hEq₀ ⟨hsub,d.domain_subset_coordinateClosure (hc j) hzD⟩).symm.trans
      (congrFun hm₀ z).symm)
  have hWeakVal₁ : ∀ᵐ z ∂volume.restrict (d.domain : Set E), Iₙ z ∈ O →
      W1p.value (u₁.val j) z = f₁ (Iₙ z) := by
    filter_upwards [hval₁ j,ae_restrict_mem d.domain.isOpen.measurableSet] with z hz hzD hzO
    have hsub : z ∈ U₁ := by
      have hi : chartToNormalPlane.symm (Iₙ z) ∈ U₁ := (hOW hzO).1.2
      rwa [chartToNormalPlane.symm_apply_apply] at hi
    exact hz.trans ((hEq₁ ⟨hsub,d.domain_subset_coordinateClosure (hc j) hzD⟩).symm.trans
      (congrFun hm₁ z).symm)
  have hGeom (y : ℝ) (hy : y ∈ r.face) :
      ∃ z ∈ d.source ∩ (HS).boundary M, d.coordinates z = chartProductCoordinates.symm (0,y) ∧
        d.coordinates z ∈ U₀ ∧ d.coordinates z ∈ U₁ := by
    let v := chartProductCoordinates.symm (0,y)
    have hV₀ : v 0 = 0 := congrArg Prod.fst (chartProductCoordinates.apply_symm_apply (0,y))
    have hyR : (0,y) ∈ r.closedPositive := ⟨⟨le_rfl,r.R_pos.le⟩,Ioo_subset_Icc_self hy⟩
    have hvO : Iₙ v ∈ O := hRect (by
      change chartProductCoordinates (chartProductCoordinates.symm (0,y)) ∈ r.closedPositive
      rwa [ContinuousLinearEquiv.apply_symm_apply])
    have hvU : v ∈ U := by
      have hvW : chartToNormalPlane.symm (Iₙ v) ∈ U := hOW hvO
      rwa [chartToNormalPlane.symm_apply_apply] at hvW
    have hvB : v ∈ ball d.center.val d.radius :=
      ball_subset_ball (half_le_self d.radius_pos.le) hvU.2
    let vH : H := ⟨v,by rw [hV₀]⟩
    have hvT : vH ∈ d.chart.target := d.closedBall_subset_target (ball_subset_closedBall hvB)
    let z := d.chart.symm vH
    have hzS : z ∈ d.source := ⟨vH,hvB,rfl⟩
    have hzr : d.chart z = vH := d.chart.right_inv hvT
    have hzb : z ∈ (HS).boundary M := by
      apply (surfaceBoundaryPoint_iff_chart_zero (hc j) (d.source_subset hzS)).2
      rw [hzr]
      exact hV₀
    have hzq : d.coordinates z = v := congrArg Subtype.val hzr
    exact ⟨z,⟨hzS,hzb⟩,hzq,by rw [hzq]; exact hvU.1.1,by rw [hzq]; exact hvU.1.2⟩
  have hLocNC (y : ℝ) (hy : y ∈ r.face) :
      WithLp.ofLp (∇ (f₀ ∘ Iₙ) (chartProductCoordinates.symm (0,y))) ≠ 0 := by
    obtain ⟨z,⟨hzS,hzB⟩,hzq,hz₀,_⟩ := hGeom y hy
    rw [hm₀,← hzq,chartComplexIso_gradient_eq_coordinate_ofLp]
    exact fun hz => hNC z hzB ((boundaryExtension_covector_eq_zero_iff d (hc j)
      hU₀ hv₀ hEqM₀ ⟨hzS,hz₀⟩).mp hz)
  have hSeg := surfaceBoundaryNoncritical_homotopy_of_symmetricResponses_of_local_c1_values
    hc ho hp hpTop hinner root hroot g₀ g₁ σ₀ σ₁ hσ₀ hσ₁ hσ₀P hσ₁P ρ hρ u₀ u₁
    hbase hbaseSmooth hweak₀ hweak₁ hS j r hW isOpen_ball (isCompact_closedBall _ _)
    ball_subset_closedBall hRsub hOinner hRect hf₀ hf₁ hWeakVal₀ hWeakVal₁ hLocNC y₀ hy₀ t ht
  rw [hm₀,hm₁,hqRead,chartComplexIso_gradient_eq_coordinate_ofLp,chartComplexIso_gradient_eq_coordinate_ofLp,
    ← surfaceChartCovector_eq_boundaryExtension d (hc j) hU₀ hv₀ hEqM₀ ⟨hxS,hq₀⟩,
    ← surfaceChartCovector_eq_boundaryExtension d (hc j) hU₁ hv₁ hEqM₁ ⟨hxS,hq₁⟩] at hSeg
  intro hzero
  apply hSeg
  funext k
  let v := intrinsicInverseChartDeriv d (d.chart x) (EuclideanSpace.basisFun (Fin 2) ℝ k)
  have hv := DFunLike.congr_fun hzero v
  change (1-t) * D₀ v + t * D₁ v = 0 at hv
  change (1-t) * surfaceChartDifferential F₀ d q (EuclideanSpace.basisFun (Fin 2) ℝ k) +
    t * surfaceChartDifferential F₁ d q (EuclideanSpace.basisFun (Fin 2) ℝ k) = 0
  have hAt (F : M → ℝ) :
      (surfaceChartDifferential F d (HS (d.chart x)) (EuclideanSpace.basisFun (Fin 2) ℝ k) : ℝ) =
      (mfderiv HS IR F x v : ℝ) := by
    unfold surfaceChartDifferential
    rw [(HS).left_inv]
    exact congrArg (fun z : M => (mfderiv HS IR F z v : ℝ)) (d.chart.left_inv (d.source_subset hxS))
  rw [show q = HS (d.chart x) from rfl,hAt F₀,hAt F₁]
  exact hv

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceBoundary_nonzero_differentialSegment_of_commonTrace
