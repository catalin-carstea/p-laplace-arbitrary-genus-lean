import SurfaceJetsFromSmooth
import SurfaceEnergyData

/-!
# A smooth reference metric in charts

A compact bordered surface carries a reference metric in any family of
trimmed atlas charts whose chart readings are `C^∞` on the closed chart cores.

The metric is the pullback of the Euclidean metric by finitely many smooth
maps `κ_p = ψ_p • extChartAt p : M → ℝ²`, where `ψ_p` is a smooth bump equal
to `1` near `p` and supported in the source of the chart at `p`. In a chart
`c i` its reading is `∑_p (Dκ_p)ᵀ (Dκ_p)`, with `Dκ_p` the one-sided Jacobian
within the closed chart core. Near each point some `κ_p` is a chart, so its
Jacobian is invertible (also at the physical boundary, via the inverse chart
change), which gives positive definiteness.
-/

noncomputable section

open Set Filter Function Matrix
open scoped ContDiff Manifold Matrix Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem euclideanJacobian_apply (A : E →L[ℝ] E) (m l : Fin 2) :
    euclideanJacobian A m l = A (e l) m := by
  rw [euclideanJacobian, LinearMap.toMatrix_apply]
  rfl

theorem euclideanJacobian_comp (A B : E →L[ℝ] E) :
    euclideanJacobian (A.comp B) = euclideanJacobian A * euclideanJacobian B := by
  rw [euclideanJacobian, euclideanJacobian, euclideanJacobian, ← LinearMap.toMatrix_comp]
  rfl

theorem euclideanJacobian_id : euclideanJacobian (ContinuousLinearMap.id ℝ E) = 1 := by
  rw [euclideanJacobian]
  exact LinearMap.toMatrix_id _

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

namespace RelativelyCompactSurfaceChart

theorem coordinateClosure_uniqueDiffOn (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) : UniqueDiffOn ℝ c.coordinateClosure := by
  refine uniqueDiffOn_convex ?_ ?_
  · rw [c.coordinateClosure_eq_closure_domain hc]
    exact c.convex_domain.closure
  · rw [c.interior_coordinateClosure_eq_domain hc]
    exact c.domain_nonempty

omit [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem coordinateClosure_subset_target (c : RelativelyCompactSurfaceChart M) :
    c.coordinateClosure ⊆ c.coordinates.target := by
  rintro q ⟨x, hx, rfl⟩
  apply c.coordinates.map_source
  simpa only [coordinates, OpenPartialHomeomorph.extend_source] using c.compact_closure_source.2 hx

omit [T2Space M] in
theorem coordinateClosure_mem_nhds (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) {q : E} (hq : q ∈ c.domain) :
    c.coordinateClosure ∈ 𝓝 q :=
  mem_of_superset (c.domain.isOpen.mem_nhds hq) (c.domain_subset_coordinateClosure hc)

end RelativelyCompactSurfaceChart

/-- The one-sided Jacobian, within the closed chart core, of a map from the
surface to the plane. -/
def coreJacobian (κ : M → E) (c : RelativelyCompactSurfaceChart M) (q : E) : Mat₂ :=
  euclideanJacobian (fderivWithin ℝ (κ ∘ c.coordinates.symm) c.coordinateClosure q)

theorem contDiffOn_coreJacobian_apply {κ : M → E} (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (m l : Fin 2) :
    ContDiffOn ℝ ∞ (fun q => coreJacobian κ c q m l) c.coordinateClosure := by
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ (κ ∘ c.coordinates.symm) c.coordinateClosure)
      c.coordinateClosure :=
    (DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff (fun _ : Unit => c)
      (fun _ => hc) hκ ()).fderivWithin (c.coordinateClosure_uniqueDiffOn hc) (by simp)
  let L : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (EuclideanSpace.proj m : E →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ E (e l))
  refine (L.contDiff.comp_contDiffOn hd).congr fun q _ => ?_
  simp only [coreJacobian, euclideanJacobian_apply]
  rfl

/-- The chain rule for the core Jacobians on an open chart overlap. -/
theorem coreJacobian_change_coordinates {κ : M → E} (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (c d : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M) {q : E} (hq : q ∈ c.overlapInterior d) :
    coreJacobian κ d (c.coordinateChange d q) *
      euclideanJacobian (fderiv ℝ (c.coordinateChange d) q) = coreJacobian κ c q := by
  have hqc : q ∈ c.domain := c.overlapInterior_subset_domain d hc hq
  have hφq : c.coordinateChange d q ∈ d.overlapInterior c := by
    rw [← c.coordinateChange_image_overlapInterior d]
    exact mem_image_of_mem _ hq
  have hqd : c.coordinateChange d q ∈ d.domain := d.overlapInterior_subset_domain c hd hφq
  have hn₁ := c.coordinateClosure_mem_nhds hc hqc
  have hn₂ := d.coordinateClosure_mem_nhds hd hqd
  unfold coreJacobian
  rw [fderivWithin_of_mem_nhds hn₁, fderivWithin_of_mem_nhds hn₂, ← euclideanJacobian_comp]
  congr 1
  have hFd : DifferentiableAt ℝ (κ ∘ d.coordinates.symm) (c.coordinateChange d q) :=
    (((DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff (fun _ : Unit => d)
      (fun _ => hd) hκ ()).contDiffAt hn₂).differentiableAt (by simp))
  have hφ : ContDiffOn ℝ ∞ (c.coordinateChange d) (c.coordinateChange d).source :=
    (𝓡∂ 2).contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas hc)
      (IsManifold.subset_maximalAtlas hd)
  have hsrc : (c.coordinateChange d).source ∈ 𝓝 q :=
    mem_of_superset ((c.isOpen_overlapInterior d hc).mem_nhds hq)
      (c.overlapInterior_subset_changeSource d)
  have hφd : DifferentiableAt ℝ (c.coordinateChange d) q :=
    ((hφ.contDiffAt hsrc).differentiableAt (by simp))
  rw [← fderiv_comp q hFd hφd]
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(c.isOpen_overlapInterior d hc).mem_nhds hq] with q' hq'
  obtain ⟨x, hx, rfl⟩ := hq'
  have hxc : x ∈ c.coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using c.source_subset hx.1.1
  have hxd : x ∈ d.coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using d.source_subset hx.1.2
  change κ (d.coordinates.symm (d.coordinates (c.coordinates.symm (c.coordinates x)))) =
    κ (c.coordinates.symm (c.coordinates x))
  rw [c.coordinates.left_inv hxc, d.coordinates.left_inv hxd]

/-- A map that agrees with a chart near a point has invertible one-sided
Jacobian there, also at the physical boundary. -/
theorem coreJacobian_det_ne_zero_of_eventuallyEq_extChartAt {κ : M → E}
    (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ) (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) (p : M) {q : E}
    (hq : q ∈ c.coordinateClosure)
    (hx : c.coordinates.symm q ∈ (chartAt (EuclideanHalfSpace 2) p).source)
    (heq : κ =ᶠ[𝓝 (c.coordinates.symm q)] extChartAt (𝓡∂ 2) p) :
    (coreJacobian κ c q).det ≠ 0 := by
  set s := c.coordinateClosure
  set x := c.coordinates.symm q
  let F := κ ∘ c.coordinates.symm
  have hxc : x ∈ c.chart.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using
      c.coordinates.map_target (c.coordinateClosure_subset_target hq)
  have hcont : ContinuousWithinAt c.coordinates.symm s q :=
    c.continuousOn_coordinateClosure_inverse q hq
  have hev : ∀ᶠ q' in 𝓝[s] q, κ (c.coordinates.symm q') =
      extChartAt (𝓡∂ 2) p (c.coordinates.symm q') ∧
      c.coordinates.symm q' ∈ (chartAt (EuclideanHalfSpace 2) p).source :=
    hcont.tendsto.eventually (heq.and ((chartAt (EuclideanHalfSpace 2) p).open_source.mem_nhds hx))
  have hFC : ContDiffOn ℝ ∞ F s :=
    DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff (fun _ : Unit => c)
      (fun _ => hc) hκ ()
  have hF : HasFDerivWithinAt F (fderivWithin ℝ F s q) s q :=
    ((hFC.differentiableOn (by simp)) q hq).hasFDerivWithinAt
  have hFq : F q = extChartAt (𝓡∂ 2) p x := heq.self_of_nhds
  have hH : DifferentiableWithinAt ℝ
      ((𝓡∂ 2).extendCoordChange (chartAt (EuclideanHalfSpace 2) p) c.chart)
      (range (𝓡∂ 2)) (F q) := by
    rw [hFq]
    exact ((𝓡∂ 2).contDiffWithinAt_extendCoordChange' (n := ∞)
      (IsManifold.chart_mem_maximalAtlas p) (IsManifold.subset_maximalAtlas hc) hx hxc).differentiableWithinAt (by simp)
  have hst : Tendsto F (𝓝[s] q) (𝓝[range (𝓡∂ 2)] F q) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hF.continuousWithinAt.tendsto, ?_⟩
    filter_upwards [hev] with q' hq'
    change κ (c.coordinates.symm q') ∈ range (𝓡∂ 2)
    rw [hq'.1, extChartAt_coe]
    exact mem_range_self _
  have hcomp := hH.hasFDerivWithinAt.comp_of_tendsto q hF hst
  have hid : id =ᶠ[𝓝[s] q]
      ((𝓡∂ 2).extendCoordChange (chartAt (EuclideanHalfSpace 2) p) c.chart ∘ F) := by
    filter_upwards [hev, self_mem_nhdsWithin] with q' hq' hq's
    change q' = c.coordinates ((extChartAt (𝓡∂ 2) p).symm (κ (c.coordinates.symm q')))
    rw [hq'.1, (extChartAt (𝓡∂ 2) p).left_inv (by rw [extChartAt_source]; exact hq'.2),
      c.coordinates.right_inv (c.coordinateClosure_subset_target hq's)]
  have h₁ := hcomp.congr_of_eventuallyEq hid (hid.eq_of_nhdsWithin hq)
  have h₂ := (c.coordinateClosure_uniqueDiffOn hc q hq).eq h₁ (hasFDerivWithinAt_id q s)
  have h₃ := congrArg euclideanJacobian h₂
  rw [euclideanJacobian_comp, euclideanJacobian_id] at h₃
  have h₄ := congrArg Matrix.det h₃
  rw [Matrix.det_mul, Matrix.det_one] at h₄
  exact right_ne_zero_of_mul_eq_one h₄

section Construction

variable {ι K : Type*} [Fintype K] (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)

/-- The chart readings of the pullback of the Euclidean metric by finitely
many maps to the plane. -/
def pullbackCoreMetric (κ : K → M → E) (i : ι) (q : E) : Mat₂ :=
  ∑ k, (coreJacobian (κ k) (c i) q)ᵀ * coreJacobian (κ k) (c i) q

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem pullbackCoreMetric_posDef (κ : K → M → E) {i : ι} {q : E}
    (hImm : ∃ k, (coreJacobian (κ k) (c i) q).det ≠ 0) :
    (pullbackCoreMetric c κ i q).PosDef := by
  classical
  obtain ⟨k₀, hk₀⟩ := hImm
  have hsemi : ∀ k, ((coreJacobian (κ k) (c i) q)ᵀ * coreJacobian (κ k) (c i) q).PosSemidef :=
    fun k => by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        posSemidef_conjTranspose_mul_self (coreJacobian (κ k) (c i) q)
  have hdef : ((coreJacobian (κ k₀) (c i) q)ᵀ * coreJacobian (κ k₀) (c i) q).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      PosDef.conjTranspose_mul_self (coreJacobian (κ k₀) (c i) q)
        (mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hk₀)))
  unfold pullbackCoreMetric
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
  exact hdef.add_posSemidef (posSemidef_sum _ fun k _ => hsemi k)

include hc in
theorem contDiffOn_pullbackCoreMetric_apply {κ : K → M → E}
    (hκ : ∀ k, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (κ k)) (i : ι) (m l : Fin 2) :
    ContDiffOn ℝ ∞ (fun q => pullbackCoreMetric c κ i q m l) (c i).coordinateClosure := by
  have h : (fun q => pullbackCoreMetric c κ i q m l) = fun q => ∑ k, ∑ n : Fin 2,
      coreJacobian (κ k) (c i) q n m * coreJacobian (κ k) (c i) q n l := by
    funext q
    simp only [pullbackCoreMetric, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [h]
  exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun n _ =>
    (contDiffOn_coreJacobian_apply (hκ k) (c i) (hc i) n m).mul
      (contDiffOn_coreJacobian_apply (hκ k) (c i) (hc i) n l)

include hc in
theorem pullbackCoreMetric_change_coordinates {κ : K → M → E}
    (hκ : ∀ k, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (κ k)) (i j : ι) {q : E}
    (hq : q ∈ (c i).overlapInterior (c j)) :
    let J := euclideanJacobian (fderiv ℝ ((c i).coordinateChange (c j)) q)
    pullbackCoreMetric c κ i q = Jᵀ * pullbackCoreMetric c κ j ((c i).coordinateChange (c j) q) * J := by
  intro J
  unfold pullbackCoreMetric
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← coreJacobian_change_coordinates (hκ k) (c i) (c j) (hc i) (hc j) hq, Matrix.transpose_mul]
  simp only [J, Matrix.mul_assoc]

/-- The pullback of the Euclidean metric by finitely many smooth maps, one of
which is an immersion at each point of each closed chart core. -/
def surfaceMetricInCharts_of_pullback (κ : K → M → E)
    (hκ : ∀ k, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (κ k))
    (hImm : ∀ i, ∀ q ∈ (c i).coordinateClosure, ∃ k, (coreJacobian (κ k) (c i) q).det ≠ 0) :
    SurfaceMetricInCharts c where
  coeff := pullbackCoreMetric c κ
  continuousOn i :=
    continuousOn_pi.2 fun m => continuousOn_pi.2 fun l =>
      (contDiffOn_pullbackCoreMetric_apply c hc hκ i m l).continuousOn
  posDef i q hq := pullbackCoreMetric_posDef c κ (hImm i q hq)
  change_coordinates i j q hq := by
    intro J
    have hrel := pullbackCoreMetric_change_coordinates c hc hκ i j hq
    set G := pullbackCoreMetric c κ j ((c i).coordinateChange (c j) q)
    have hqi : q ∈ (c i).coordinateClosure :=
      (c i).domain_subset_coordinateClosure (hc i) ((c i).overlapInterior_subset_domain (c j) (hc i) hq)
    have hpos := pullbackCoreMetric_posDef c κ (hImm i q hqi)
    have hdet : (pullbackCoreMetric c κ i q).det ≠ 0 :=
      (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hpos.isUnit))
    change pullbackCoreMetric c κ i q = Jᵀ * G * J at hrel
    have hJ : J.det ≠ 0 := by
      intro h
      apply hdet
      rw [hrel, Matrix.det_mul, h, mul_zero]
    have hJu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
    change G = J⁻¹ᵀ * pullbackCoreMetric c κ i q * J⁻¹
    rw [hrel, Matrix.transpose_nonsing_inv]
    rw [show Jᵀ⁻¹ * (Jᵀ * G * J) * J⁻¹ = (Jᵀ⁻¹ * Jᵀ) * G * (J * J⁻¹) by
      simp only [Matrix.mul_assoc]]
    rw [Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose]), Matrix.mul_nonsing_inv _ hJu,
      Matrix.one_mul, Matrix.mul_one]

end Construction

/-- **A smooth reference metric.** A compact bordered surface carries a
reference metric in any family of trimmed atlas charts, with `C^∞` chart
readings on the closed chart cores. -/
theorem exists_smooth_surfaceMetricInCharts [CompactSpace M] {ι : Type*}
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) :
    ∃ g : SurfaceMetricInCharts c,
      ∀ i k l, ContDiffOn ℝ ∞ (fun x => g.coeff i x k l) (c i).coordinateClosure := by
  classical
  have hbump : ∀ p : M, ∃ ψ : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ψ ∧
      tsupport ψ ⊆ (chartAt (EuclideanHalfSpace 2) p).source ∧ (∀ᶠ y in 𝓝 p, ψ y = 1) := by
    intro p
    obtain ⟨f, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ 2) (n := ⊤)
      (chartAt (EuclideanHalfSpace 2) p).open_source.isClosed_compl isClosed_singleton
      (disjoint_singleton_right.2 fun h => h (mem_chart_source _ p))
    refine ⟨f, f.contMDiff, fun x hx => ?_, ?_⟩
    · by_contra hxs
      exact (notMem_tsupport_iff_eventuallyEq.2 (h0.filter_mono (nhds_le_nhdsSet hxs))) hx
    · simpa only [nhdsSet_singleton] using h1
  choose ψ hψ hψsupp hψone using hbump
  let κ : M → M → E := fun p y => ψ p y • extChartAt (𝓡∂ 2) p y
  have hκ : ∀ p, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (κ p) := by
    intro p
    refine contMDiff_of_tsupport fun x hx => ?_
    have hxs := hψsupp p (tsupport_smul_subset_left _ _ hx)
    exact (hψ p x).smul (contMDiffAt_extChartAt' hxs)
  let U : M → Set M := fun p => interior {y | ψ p y = 1} ∩ (chartAt (EuclideanHalfSpace 2) p).source
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun p => isOpen_interior.inter (chartAt (EuclideanHalfSpace 2) p).open_source)
    (fun x _ => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hψone x), mem_chart_source _ x⟩)
  have hImm : ∀ i, ∀ q ∈ (c i).coordinateClosure,
      ∃ p : s, (coreJacobian (κ p.val) (c i) q).det ≠ 0 := by
    intro i q hq
    obtain ⟨p, hps, hxp⟩ := mem_iUnion₂.1 (hs (mem_univ ((c i).coordinates.symm q)))
    refine ⟨⟨p, hps⟩, coreJacobian_det_ne_zero_of_eventuallyEq_extChartAt (hκ p) (c i) (hc i) p hq
      hxp.2 ?_⟩
    filter_upwards [mem_interior_iff_mem_nhds.1 hxp.1] with y hy
    change ψ p y • extChartAt (𝓡∂ 2) p y = extChartAt (𝓡∂ 2) p y
    rw [show ψ p y = 1 from hy, one_smul]
  exact ⟨surfaceMetricInCharts_of_pullback c hc (fun p : s => κ p.val) (fun p => hκ p.val) hImm,
    fun i k l => contDiffOn_pullbackCoreMetric_apply c hc (fun p : s => hκ p.val) i k l⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_smooth_surfaceMetricInCharts
