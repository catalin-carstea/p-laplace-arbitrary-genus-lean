import HolomorphicTraceSecondReading
import HolomorphicTraceSecondTransport

/-!
# Lemma 9, surface 2: isothermal readings at every point of the chart face

The boundary results `exists_smooth_isothermalChart_at_innerBoundary` and
`exists_contDiffOn_extension_at_innerBoundary_smooth` are stated at points of the inner face
(radius `r/2`). At any point `q₀` of the face of the chart ball we apply them to a *sub-chart*
`subChartAt d q₀ r` (the same chart, centered at `q₀`, small radius), whose closed core agrees with
that of `d` near `q₀`.

* `exists_contDiff_faceExtension_ball`, `secondSurfaceComplexReading_of_homeomorph_ball`,
  `exists_secondSurface_isothermalReading_ball`: the face-ball versions.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Matrix Complex
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

local notation "E" => ChartPlane

namespace RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M]

/-- The chart `d` re-centered at `q₀` with radius `r`. -/
def subChartAt (d : RelativelyCompactSurfaceChart M) (q₀ : EuclideanHalfSpace 2) (r : ℝ)
    (hr : 0 < r) (hsub : closedBall q₀.val r ⊆ ball d.center.val d.radius) :
    RelativelyCompactSurfaceChart M where
  chart := d.chart
  center := q₀
  radius := r
  radius_pos := hr
  closedBall_subset_target := fun _ hz =>
    d.closedBall_subset_target (ball_subset_closedBall (hsub hz))

variable [ChartedSpace (EuclideanHalfSpace 2) M]

omit [ChartedSpace (EuclideanHalfSpace 2) M] in
theorem subChartAt_coordinateClosure_subset (d : RelativelyCompactSurfaceChart M)
    (q₀ : EuclideanHalfSpace 2) (r : ℝ) (hr : 0 < r)
    (hsub : closedBall q₀.val r ⊆ ball d.center.val d.radius) :
    (d.subChartAt q₀ r hr hsub).coordinateClosure ⊆ d.coordinateClosure := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x, closure_mono ?_ hx, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, hsub (ball_subset_closedBall hz), rfl⟩

omit [ChartedSpace (EuclideanHalfSpace 2) M] in
theorem coordinateClosure_nonneg (d : RelativelyCompactSurfaceChart M) {q : E}
    (hq : q ∈ d.coordinateClosure) : 0 ≤ q 0 := by
  obtain ⟨x, -, rfl⟩ := hq
  exact (d.chart x).property

variable [IsManifold (𝓡∂ 2) ∞ M]

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem mem_subChartAt_coordinateClosure (d : RelativelyCompactSurfaceChart M)
    (q₀ : EuclideanHalfSpace 2) (r : ℝ) (hr : 0 < r)
    (hsub : closedBall q₀.val r ⊆ ball d.center.val d.radius) {q : E}
    (hq : q ∈ d.coordinateClosure) (hqr : q ∈ ball q₀.val r) :
    q ∈ (d.subChartAt q₀ r hr hsub).coordinateClosure :=
  mem_coordinateClosure_of_mem_ball (c := fun _ : Unit => d.subChartAt q₀ r hr hsub) ()
    hqr (d.coordinateClosure_nonneg hq)

theorem exists_innerSource_subChartAt (d : RelativelyCompactSurfaceChart M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (q₀ : EuclideanHalfSpace 2) (r : ℝ) (hr : 0 < r)
    (hsub : closedBall q₀.val r ⊆ ball d.center.val d.radius) (h0 : q₀.val 0 = 0) :
    ∃ x ∈ (d.subChartAt q₀ r hr hsub).innerSource, x ∈ (𝓡∂ 2).boundary M ∧
      ((d.subChartAt q₀ r hr hsub).chart x).val = q₀.val := by
  have ht : q₀ ∈ d.chart.target :=
    d.closedBall_subset_target (ball_subset_closedBall (hsub (mem_closedBall_self hr.le)))
  have hx : d.chart (d.chart.symm q₀) = q₀ := d.chart.right_inv ht
  have hsrc : d.chart.symm q₀ ∈ d.chart.source := d.chart.map_target ht
  refine ⟨d.chart.symm q₀, ?_, ?_, ?_⟩
  · refine (d.subChartAt q₀ r hr hsub).mem_innerSource_iff.2 ⟨hsrc, ?_⟩
    change dist (d.chart (d.chart.symm q₀)).val q₀.val < r / 2
    rw [hx, dist_self]
    exact half_pos hr
  · refine (surfaceBoundaryPoint_iff_chart_zero hd hsrc).2 ?_
    rw [hx]; exact h0
  · change (d.chart (d.chart.symm q₀)).val = q₀.val
    rw [hx]

end RelativelyCompactSurfaceChart

open RelativelyCompactSurfaceChart in
/-- Every face point of a chart ball has a sub-chart radius. -/
theorem exists_subChart_radius {M : Type*} [TopologicalSpace M]
    (d : RelativelyCompactSurfaceChart M) {q : E} (hq : q ∈ ball d.center.val d.radius) :
    ∃ r > 0, closedBall q r ⊆ ball d.center.val d.radius := by
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_ball.mem_nhds hq)
  exact ⟨r, hr, hsub⟩

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)

include hc in
/-- **Smooth extension from the closed chart core near a compact set of face-ball points.** -/
theorem exists_contDiff_faceExtension_ball (k : ι) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) {S : Set E} (hS : IsCompact S)
    (hSb : ∀ q ∈ S, q ∈ ball (c k).center.val (c k).radius ∧ q 0 = 0) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      ∀ q ∈ S, g =ᶠ[𝓝[(c k).coordinateClosure] q] f ∘ (c k).coordinates.symm := by
  set K := (c k).coordinateClosure
  set F := f ∘ (c k).coordinates.symm
  have hF : ContDiffOn ℝ ∞ F K :=
    DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc hf k
  have hloc : ∀ q : S, ∃ U : Set E, IsOpen U ∧ (q : E) ∈ U ∧ ∃ g : E → ℝ,
      ContDiffOn ℝ ∞ g U ∧ EqOn g F (U ∩ K) := by
    rintro ⟨q, hq⟩
    obtain ⟨hqb, hq0⟩ := hSb q hq
    obtain ⟨r, hr, hsub⟩ := exists_subChart_radius (c k) hqb
    let q' : EuclideanHalfSpace 2 := ⟨q, hq0.ge⟩
    let d := (c k).subChartAt q' r hr hsub
    obtain ⟨x, hx, hxB, hxq⟩ := (c k).exists_innerSource_subChartAt (hc k) q' r hr hsub hq0
    have hdK : d.coordinateClosure ⊆ K := (c k).subChartAt_coordinateClosure_subset q' r hr hsub
    have h := d.exists_contDiffOn_extension_at_innerBoundary_smooth (hc k) x hx hxB
      (hF.mono hdK)
    simp only at h
    rw [hxq] at h
    obtain ⟨U, hU, hqU, g, hg, hgF⟩ := h
    refine ⟨U ∩ ball q r, hU.inter isOpen_ball, ⟨hqU, mem_ball_self hr⟩, g,
      hg.mono inter_subset_left, fun y hy => hgF ⟨hy.1.1, ?_⟩⟩
    exact (c k).mem_subChartAt_coordinateClosure q' r hr hsub hy.2 hy.1.2
  choose U hU hqU g hg hgF using hloc
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hS hU
    (fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, hqU _⟩)
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hsub : cthickening (δ / 2) S ⊆ ⋃ i, U i := by
    intro y hy
    rw [hS.cthickening_eq_biUnion_closedBall hδ2.le] at hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
    obtain ⟨i, hi⟩ := hball x hx
    refine mem_iUnion.2 ⟨i, hi ?_⟩
    exact mem_ball.2 ((mem_closedBall.1 hyx).trans_lt (half_lt_self hδ))
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_cthickening U
    hU hsub
  refine ⟨fun y => ∑ᶠ i, ρ i y • g i y, ?_, ?_⟩
  · have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun y => ∑ᶠ i, ρ i y • g i y := by
      refine ρ.contMDiff_finsum_smul fun i y hy => ?_
      exact ((hg i).contDiffAt ((hU i).mem_nhds (hρ i hy))).contMDiffAt
    exact contMDiff_iff_contDiff.1 hsm
  · intro q hq
    have hnhds : thickening (δ / 2) S ∈ 𝓝 q :=
      isOpen_thickening.mem_nhds (self_subset_thickening hδ2 S hq)
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with y hy hyK
    have hys : y ∈ cthickening (δ / 2) S := thickening_subset_cthickening _ _ hy
    have hcongr : (fun i => ρ i y • g i y) = fun i => ρ i y * F y := by
      funext i
      by_cases h0 : ρ i y = 0
      · simp [h0]
      · have hyU : y ∈ U i := hρ i (subset_tsupport _ (mem_support.2 h0))
        rw [smul_eq_mul, hgF i ⟨hyU, hyK⟩]
    rw [hcongr, ← finsum_mul, ρ.sum_eq_one hys, one_mul]

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem stripToFace_mem_ball_and_zero {d : RelativelyCompactSurfaceChart M} {x : ℝ}
    (hx : x ∈ stripWindow d) :
    stripToFace (x, 0) ∈ ball d.center.val d.radius ∧ stripToFace (x, 0) 0 = 0 :=
  ⟨hx, rfl⟩

include hc in
/-- **`SecondSurfaceComplexReading` on any face segment of the chart ball.** -/
theorem secondSurfaceComplexReading_of_homeomorph_ball (k : ι) {e : ℂ ≃ₜ ℂ}
    (hes : ContDiff ℝ 1 e.symm) {a b : ℝ} (hwin : Icc a b ⊆ stripWindow (c k)) :
    SecondSurfaceComplexReading (c k) (fun y => e (chartComplexIso y)) a b := by
  intro f hf
  have hS : IsCompact ((fun x : ℝ => stripToFace (x, 0)) '' Icc a b) :=
    isCompact_Icc.image contDiff_stripToFace_face.continuous
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_faceExtension_ball hc k hf hS (by
    rintro _ ⟨x, hx, rfl⟩
    exact stripToFace_mem_ball_and_zero (hwin hx))
  refine ⟨fun z => g (chartComplexIso.symm (e.symm z)), fun x hx => ⟨?_, ?_⟩⟩
  · have h1 : DifferentiableAt ℝ (fun z => chartComplexIso.symm (e.symm z))
        (e (chartComplexIso (stripToFace (x, 0)))) :=
      chartComplexIso.symm.toContinuousLinearEquiv.differentiableAt.comp _
        (hes.differentiable one_ne_zero _)
    have h2 : chartComplexIso.symm (e.symm (e (chartComplexIso (stripToFace (x, 0))))) =
        stripToFace (x, 0) := by simp
    have h3 : DifferentiableAt ℝ g
        (chartComplexIso.symm (e.symm (e (chartComplexIso (stripToFace (x, 0)))))) := by
      rw [h2]; exact hg.differentiable (by simp) _
    exact DifferentiableAt.comp (g := g) (f := fun z => chartComplexIso.symm (e.symm z)) _ h3 h1
  · filter_upwards [hgf _ ⟨x, hx, rfl⟩] with y hy
    simpa using hy

variable (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

include hc horient in
/-- **Surface-2 isothermal chart reading near any face-ball point.** -/
theorem exists_secondSurface_isothermalReading_ball (C₂ : SurfaceConductivityDensity c)
    (h₂ : C₂.IsSmooth c) (k : ι) {x₀ : ℝ} (hx₀ : x₀ ∈ stripWindow (c k)) :
    ∃ U : Set E, IsOpen U ∧ stripToFace (x₀, 0) ∈ U ∧ ∃ e : ℂ ≃ₜ ℂ, ContDiff ℝ 1 e ∧
      ContDiff ℝ 1 e.symm ∧ ∀ q ∈ U ∩ (c k).coordinateClosure,
        HasFDerivAt (fun y => e (chartComplexIso y)) (isothermalReadingDeriv e q) q ∧
        (chartComplexJacobian (isothermalReadingDeriv e q)).det ≠ 0 ∧
        chartComplexJacobian (isothermalReadingDeriv e q) * normalizedDensity (C₂.coeff k q) *
            (chartComplexJacobian (isothermalReadingDeriv e q))ᵀ =
          (chartComplexJacobian (isothermalReadingDeriv e q)).det • (1 : Mat₂) := by
  obtain ⟨hqb, hq0⟩ := stripToFace_mem_ball_and_zero hx₀
  set q := stripToFace (x₀, 0)
  obtain ⟨r, hr, hsub⟩ := exists_subChart_radius (c k) hqb
  let q' : EuclideanHalfSpace 2 := ⟨q, hq0.ge⟩
  let d := (c k).subChartAt q' r hr hsub
  obtain ⟨x, hx, hxB, hxq⟩ := (c k).exists_innerSource_subChartAt (hc k) q' r hr hsub hq0
  have hdK : d.coordinateClosure ⊆ (c k).coordinateClosure :=
    (c k).subChartAt_coordinateClosure_subset q' r hr hsub
  let N := C₂.normalized h₂ hc horient
  have hN := SurfaceConductivityDensity.normalized_isSmooth hc horient C₂ h₂
  obtain ⟨U, hU, hqU, e, he, hes, -, hiso⟩ :=
    d.exists_smooth_isothermalChart_at_innerBoundary (hc k) x hx hxB (A := N.coeff k)
      (fun i l => (hN k i l).mono hdK) (fun y hy => N.posDef k y (hdK hy))
      (fun y hy => SurfaceConductivityDensity.normalized_det hc horient C₂ h₂ k y (hdK hy))
  simp only at hqU
  rw [hxq] at hqU
  refine ⟨U ∩ ball q r, hU.inter isOpen_ball, ⟨hqU, mem_ball_self hr⟩, e, he, hes,
    fun y hy => ?_⟩
  have hy' : y ∈ U ∩ d.coordinateClosure :=
    ⟨hy.1.1, (c k).mem_subChartAt_coordinateClosure q' r hr hsub hy.2 hy.1.2⟩
  obtain ⟨hdet, hP⟩ := hiso y hy'
  rw [chartComplexJacobian_isothermalReadingDeriv]
  set P := complexRealJacobian (fderiv ℝ e (chartComplexIso y))
  refine ⟨?_, hdet.ne', ?_⟩
  · exact (he.differentiable one_ne_zero (chartComplexIso y)).hasFDerivAt.comp y
      chartComplexIso.toContinuousLinearEquiv.hasFDerivAt
  · have h := congrArg (fun A : Mat₂ => P.det • A) hP
    simp only [smul_smul, mul_inv_cancel₀ hdet.ne', one_smul] at h
    exact h

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_contDiff_faceExtension_ball
#print axioms PLaplaceGenus.secondSurfaceComplexReading_of_homeomorph_ball
#print axioms PLaplaceGenus.exists_secondSurface_isothermalReading_ball
