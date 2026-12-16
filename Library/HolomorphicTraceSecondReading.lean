import HolomorphicTraceSecondChart
import SurfaceJetsFromSmooth

/-!
# Lemma 9: complex readings of surface functions near a face segment

A smooth function on `M`, read in the chart `c k`, has a globally smooth extension `g` from the
closed chart core near any compact set of inner face points (Seeley extensions at each point,
`exists_contDiffOn_extension_at_innerBoundary_smooth`, glued with a smooth partition of unity on
a closed thickening given by the Lebesgue number lemma). Composing with the inverse of a `C¹`
isothermal homeomorphism `e` discharges the named hypothesis `SecondSurfaceComplexReading` for
`Φ₂ = e ∘ chartComplexIso`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Matrix Complex
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)

omit [T2Space M] in
include hc in
/-- Inner face points come from boundary points of the inner source. -/
theorem exists_innerSource_boundary_of_window (k : ι) {y : ℝ}
    (hy : y ∈ (c k).innerBoundaryWindow) :
    ∃ x ∈ (c k).innerSource, x ∈ (𝓡∂ 2).boundary M ∧
      ((c k).chart x).val = chartProductCoordinates.symm (0, y) := by
  obtain ⟨x, hx, hxq⟩ := hy
  have hsrc : x ∈ (c k).chart.source := ((c k).mem_innerSource_iff.mp hx).1
  have hq : ((c k).chart x).val = chartProductCoordinates.symm (0, y) := by
    rw [hxq, SurfaceBoundaryRectangle.chartProductCoordinates_symm_boundary]
    rfl
  refine ⟨x, hx, ?_, hq⟩
  refine (surfaceBoundaryPoint_iff_chart_zero (hc k) hsrc).2 ?_
  rw [hq]; rfl

include hc in
/-- **Smooth extension from the closed chart core near a compact set of inner face points.** -/
theorem exists_contDiff_faceExtension (k : ι) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) {S : Set E} (hS : IsCompact S)
    (hSw : ∀ q ∈ S, ∃ y ∈ (c k).innerBoundaryWindow, q = chartProductCoordinates.symm (0, y)) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      ∀ q ∈ S, g =ᶠ[𝓝[(c k).coordinateClosure] q] f ∘ (c k).coordinates.symm := by
  set K := (c k).coordinateClosure
  set F := f ∘ (c k).coordinates.symm
  have hF : ContDiffOn ℝ ∞ F K :=
    DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc hf k
  have hloc : ∀ q : S, ∃ U : Set E, IsOpen U ∧ (q : E) ∈ U ∧ ∃ g : E → ℝ,
      ContDiffOn ℝ ∞ g U ∧ EqOn g F (U ∩ K) := by
    rintro ⟨q, hq⟩
    obtain ⟨y, hy, rfl⟩ := hSw q hq
    obtain ⟨x, hx, hxB, hxq⟩ := exists_innerSource_boundary_of_window hc k hy
    have h := (c k).exists_contDiffOn_extension_at_innerBoundary_smooth (hc k) x hx hxB hF
    simp only at h
    rw [hxq] at h
    exact h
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

include hc in
/-- **Discharge of `SecondSurfaceComplexReading`** for the reading `e ∘ chartComplexIso` of a
`C¹` homeomorphism with `C¹` inverse, on a face segment in the inner window. -/
theorem secondSurfaceComplexReading_of_homeomorph (k : ι) {e : ℂ ≃ₜ ℂ}
    (hes : ContDiff ℝ 1 e.symm) {a b : ℝ}
    (hin : ∀ x ∈ Icc a b, -x ∈ (c k).innerBoundaryWindow) :
    SecondSurfaceComplexReading (c k) (fun y => e (chartComplexIso y)) a b := by
  intro f hf
  have hS : IsCompact ((fun x : ℝ => stripToFace (x, 0)) '' Icc a b) :=
    isCompact_Icc.image contDiff_stripToFace_face.continuous
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_faceExtension hc k hf hS (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hin x hx, rfl⟩)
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

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_innerSource_boundary_of_window
#print axioms PLaplaceGenus.exists_contDiff_faceExtension
#print axioms PLaplaceGenus.secondSurfaceComplexReading_of_homeomorph
