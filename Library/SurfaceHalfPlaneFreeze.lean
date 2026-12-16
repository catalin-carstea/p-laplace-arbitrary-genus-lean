import SurfaceHalfPlaneEnergyLower

open Filter Set MeasureTheory TopologicalSpace Matrix TauCeti Metric
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
private abbrev Plane := ℝ × ℝ

private def clampRectangle {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] {d : RelativelyCompactSurfaceChart M}
    (r : SurfaceBoundaryRectangle d) (q : Plane) : Plane :=
  (max 0 (min r.R q.1), max r.lo (min r.hi q.2))

private theorem clampRectangle_continuous {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] {d : RelativelyCompactSurfaceChart M}
    (r : SurfaceBoundaryRectangle d) : Continuous (clampRectangle r) :=
  (continuous_const.max (continuous_const.min continuous_fst)).prodMk
    (continuous_const.max (continuous_const.min continuous_snd))

private theorem clampRectangle_maps {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] {d : RelativelyCompactSurfaceChart M}
    (r : SurfaceBoundaryRectangle d) : MapsTo (clampRectangle r) univ r.closedPositive := by
  intro q _
  exact ⟨⟨le_max_left _ _, max_le r.R_pos.le (min_le_left _ _)⟩,
    ⟨le_max_left _ _, max_le r.lo_lt_hi.le (min_le_left _ _)⟩⟩

private theorem clampRectangle_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] {d : RelativelyCompactSurfaceChart M}
    (r : SurfaceBoundaryRectangle d) {q : Plane} (hq : q ∈ r.closedPositive) : clampRectangle r q = q := by
  rcases hq with ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
  simp only [clampRectangle, min_eq_right h₂, min_eq_right h₄, max_eq_right h₁, max_eq_right h₃, Prod.eta]

private theorem eventual_dilation_mem_ambient {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] {d : RelativelyCompactSurfaceChart M}
    (r : SurfaceBoundaryRectangle d) {y₀ : ℝ} (hy₀ : y₀ ∈ r.face)
    {Q : Plane → Covector} (hK : HasCompactSupport Q) :
    ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, ∀ q ∈ Function.support Q, ε • q + (0, y₀) ∈ r.ambient := by
  have hz : (0, y₀) ∈ r.ambient := ⟨⟨neg_lt_zero.mpr r.R_pos, r.R_pos⟩, hy₀⟩
  filter_upwards [eventually_boundaryModel_support_subset hK (isOpen_Ioo.prod isOpen_Ioo) hz,
    (eventually_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, ε ∈ Ioi (0 : ℝ))]
    with ε hs hε q hq
  have hε' : 0 < ε := hε
  apply hs
  apply subset_tsupport
  change Q (boundaryModelPullback ε y₀ (ε • q + (0, y₀))) ≠ 0
  simpa only [boundaryModelPullback, add_sub_cancel_right, smul_smul,
    inv_mul_cancel₀ hε'.ne', one_smul] using (Function.mem_support.mp hq)

set_option maxHeartbeats 3000000 in
/-- Freezing a continuous trimmed chart coefficient at a boundary point
commutes with integration of a fixed compact quadratic trial cost.
Supports may meet the horizontal face. -/
theorem tendsto_surfaceChart_matrixCost_dilation_of_closedPositive
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    {d : RelativelyCompactSurfaceChart M}
    (r : SurfaceBoundaryRectangle d) {y₀ : ℝ} (hy₀ : y₀ ∈ r.face)
    (A : ChartPlane → Mat₂)
    (hA : ContinuousOn (A ∘ chartProductCoordinates.symm) r.closedPositive)
    (Q : Plane → Covector) (hQ : ContinuousOn Q closedPhysicalHalfPlane) (hK : HasCompactSupport Q) :
    Tendsto (fun ε : ℝ => ∫ q, Q q ⬝ᵥ A (chartProductCoordinates.symm (ε • q + (0, y₀))) *ᵥ Q q
        ∂halfPlaneMeasure)
      (𝓝[Ioi 0] 0)
      (𝓝 (∫ q, Q q ⬝ᵥ A (chartProductCoordinates.symm (0, y₀)) *ᵥ Q q ∂halfPlaneMeasure)) := by
  let B := fun z => A (chartProductCoordinates.symm (clampRectangle r z))
  have hB : Continuous B := continuousOn_univ.mp
    (hA.comp (clampRectangle_continuous r).continuousOn (clampRectangle_maps r))
  let P := fun q : Plane => Q (max 0 q.1, q.2)
  have hP : Continuous P := continuousOn_univ.mp (hQ.comp
    ((continuous_const.max continuous_fst).prodMk continuous_snd).continuousOn
    (fun q _ => show 0 ≤ max 0 q.1 from le_max_left _ _))
  let K := tsupport Q
  let W := fun (ε : ℝ) (q : Plane) => P q ⬝ᵥ B (ε • q + (0, y₀)) *ᵥ P q
  have hW : Continuous (Function.uncurry W) := by
    let x := fun t : ℝ × Plane => t.1 • t.2 + ((0 : ℝ), y₀)
    have hx : Continuous x := by unfold x; fun_prop
    have hval (i l : Fin 2) : Continuous (fun t : ℝ × Plane => B (x t) i l) :=
      (continuous_apply_apply i l).comp (hB.comp hx)
    have hp (i : Fin 2) : Continuous (fun t : ℝ × Plane => P t.2 i) :=
      (continuous_apply i).comp (hP.comp continuous_snd)
    change Continuous (fun t : ℝ × Plane => P t.2 ⬝ᵥ B (x t) *ᵥ P t.2)
    simp only [dotProduct, mulVec, Fin.sum_univ_two]
    exact ((hp 0).mul (((hval 0 0).mul (hp 0)).add ((hval 0 1).mul (hp 1)))).add
      ((hp 1).mul (((hval 1 0).mul (hp 0)).add ((hval 1 1).mul (hp 1))))
  have hm : halfPlaneMeasure = (volume : Measure Plane).restrict positiveHalfPlane := by
    rw [halfPlaneMeasure, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
    congr 1
    ext q
    simp [positiveHalfPlane]
  have hKH : ∀ᵐ q ∂halfPlaneMeasure, q ∈ positiveHalfPlane := by
    rw [hm]
    exact ae_restrict_mem (measurableSet_lt measurable_const measurable_fst)
  let _ : IsLocallyFiniteMeasure halfPlaneMeasure := by rw [hm]; infer_instance
  have hlim : Tendsto (fun ε : ℝ => ∫ q in K, W ε q ∂halfPlaneMeasure) (𝓝[Ioi 0] 0)
      (𝓝 (∫ q in K, W 0 q ∂halfPlaneMeasure)) :=
    (continuous_parametric_integral_of_continuous hW hK.isCompact).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have heq : ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0,
      (∫ q in K, W ε q ∂halfPlaneMeasure) =
      ∫ q, Q q ⬝ᵥ A (chartProductCoordinates.symm (ε • q + (0, y₀))) *ᵥ Q q ∂halfPlaneMeasure := by
    filter_upwards [eventual_dilation_mem_ambient r hy₀ hK,
      (eventually_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, ε ∈ Ioi (0 : ℝ))]
      with ε hs hε
    have hz : ∀ᵐ q ∂halfPlaneMeasure, q ∉ K →
        Q q ⬝ᵥ A (chartProductCoordinates.symm (ε • q + (0, y₀))) *ᵥ Q q = 0 :=
      Eventually.of_forall fun q hq => by rw [image_eq_zero_of_notMem_tsupport hq]; simp
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hz]
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_le_self : halfPlaneMeasure.restrict K ≤ halfPlaneMeasure) hKH]
      with q hq
    have hp : P q = Q q := by
      have hq₀ : 0 ≤ q.1 := le_of_lt (show 0 < q.1 from hq)
      simp only [P, max_eq_right hq₀, Prod.eta]
    unfold W
    rw [hp]
    by_cases hqQ : Q q = 0
    · simp [hqQ]
    have hI := hs q hqQ
    have hε' : 0 < ε := hε
    have hq₀ : 0 < q.1 := hq
    have hpz : 0 ≤ (ε • q + ((0 : ℝ), y₀)).1 := by simpa using (mul_nonneg hε'.le hq₀.le)
    have hC : ε • q + (0, y₀) ∈ r.closedPositive :=
      ⟨⟨hpz, hI.1.2.le⟩, Ioo_subset_Icc_self hI.2⟩
    simp only [B, clampRectangle_eq r hC]
  have hbase : (∫ q in K, W 0 q ∂halfPlaneMeasure) =
      ∫ q, Q q ⬝ᵥ A (chartProductCoordinates.symm (0, y₀)) *ᵥ Q q ∂halfPlaneMeasure := by
    have hz : ∀ᵐ q ∂halfPlaneMeasure, q ∉ K →
        Q q ⬝ᵥ A (chartProductCoordinates.symm (0, y₀)) *ᵥ Q q = 0 :=
      Eventually.of_forall fun q hq => by rw [image_eq_zero_of_notMem_tsupport hq]; simp
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hz]
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_le_self : halfPlaneMeasure.restrict K ≤ halfPlaneMeasure) hKH]
      with q hq
    have hq₀ : 0 ≤ q.1 := le_of_lt (show 0 < q.1 from hq)
    have hzC : ((0 : ℝ), y₀) ∈ r.closedPositive := ⟨⟨le_rfl, r.R_pos.le⟩, Ioo_subset_Icc_self hy₀⟩
    simp only [W, P, max_eq_right hq₀, Prod.eta, zero_smul, zero_add, B, clampRectangle_eq r hzC]
  rw [hbase] at hlim
  exact hlim.congr' heq

/-- A coefficient continuous throughout a trimmed chart can be frozen on
any rectangle in that chart. -/
theorem tendsto_surfaceChart_matrixCost_dilation
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {d : RelativelyCompactSurfaceChart M}
    (r : SurfaceBoundaryRectangle d) {y₀ : ℝ} (hy₀ : y₀ ∈ r.face)
    (A : ChartPlane → Mat₂) (hA : ContinuousOn A d.coordinateClosure)
    (Q : Plane → Covector) (hQ : ContinuousOn Q closedPhysicalHalfPlane) (hK : HasCompactSupport Q) :
    Tendsto (fun ε : ℝ => ∫ q, Q q ⬝ᵥ A (chartProductCoordinates.symm (ε • q + (0, y₀))) *ᵥ Q q
        ∂halfPlaneMeasure)
      (𝓝[Ioi 0] 0)
      (𝓝 (∫ q, Q q ⬝ᵥ A (chartProductCoordinates.symm (0, y₀)) *ᵥ Q q ∂halfPlaneMeasure)) :=
  tendsto_surfaceChart_matrixCost_dilation_of_closedPositive r hy₀ A
    (hA.comp chartProductCoordinates.symm.continuous.continuousOn
      r.inverse_maps_closedPositive_coordinateClosure) Q hQ hK

end PLaplaceGenus

#print axioms PLaplaceGenus.tendsto_surfaceChart_matrixCost_dilation
