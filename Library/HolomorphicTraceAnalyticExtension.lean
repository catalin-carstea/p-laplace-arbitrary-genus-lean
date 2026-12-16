import HolomorphicTraceFirstStrip
import HolomorphicTraceSecondOuter
import IsothermalLiouvilleBridge

/-!
# Lemma 9, surface 2 analytic data: uniform smooth extensions from the closed chart core

A function on the chart plane that is smooth on the closed chart core `K` has a global smooth
extension agreeing with it on `K ∩ thickening δ S` for a compact set `S` of face-ball points and
some `δ > 0` (Seeley extensions on sub-charts glued with a partition of unity).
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

include hc in
/-- **Uniform smooth extension from the closed chart core near a compact set of face-ball
points.** -/
theorem exists_contDiff_coreExtension_uniform (k : ι) {F : E → ℝ}
    (hF : ContDiffOn ℝ ∞ F (c k).coordinateClosure) {S : Set E} (hS : IsCompact S)
    (hSb : ∀ q ∈ S, q ∈ ball (c k).center.val (c k).radius ∧ q 0 = 0) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ∃ δ > 0,
      ∀ y ∈ thickening δ S ∩ (c k).coordinateClosure, g y = F y := by
  set K := (c k).coordinateClosure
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
  refine ⟨fun y => ∑ᶠ i, ρ i y • g i y, ?_, δ / 2, hδ2, ?_⟩
  · have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun y => ∑ᶠ i, ρ i y • g i y := by
      refine ρ.contMDiff_finsum_smul fun i y hy => ?_
      exact ((hg i).contDiffAt ((hU i).mem_nhds (hρ i hy))).contMDiffAt
    exact contMDiff_iff_contDiff.1 hsm
  · rintro y ⟨hy, hyK⟩
    have hys : y ∈ cthickening (δ / 2) S := thickening_subset_cthickening _ _ hy
    have hcongr : (fun i => ρ i y • g i y) = fun i => ρ i y * F y := by
      funext i
      by_cases h0 : ρ i y = 0
      · simp [h0]
      · have hyU : y ∈ U i := hρ i (subset_tsupport _ (mem_support.2 h0))
        rw [smul_eq_mul, hgF i ⟨hyU, hyK⟩]
    change ∑ᶠ i, ρ i y • g i y = F y
    rw [hcongr, ← finsum_mul, ρ.sum_eq_one hys, one_mul]


include hc in
/-- **Glued readings on a fixed open set.** Let `B` be open, with its points of positive normal
coordinate in the chart domain, and every point of nonnegative normal coordinate within that
distance of the compact face-ball set `S`. Every function smooth on the closed core has a reading
`v`, smooth on `B`, equal to it on `B ∩ K`. The set `B` does not depend on the function. -/
theorem exists_contDiffOn_glued_reading (k : ι) {S : Set E} (hS : IsCompact S)
    (hSb : ∀ q ∈ S, q ∈ ball (c k).center.val (c k).radius ∧ q 0 = 0) {B : Set E}
    (hB : IsOpen B) (hBd : ∀ q ∈ B, 0 < q 0 → q ∈ (c k).domain)
    (hBS : ∀ q ∈ B, 0 ≤ q 0 → ∃ s ∈ S, dist q s ≤ q 0) {F : E → ℝ}
    (hF : ContDiffOn ℝ ∞ F (c k).coordinateClosure) :
    ∃ v : E → ℝ, ContDiffOn ℝ ∞ v B ∧ ∀ q ∈ B ∩ (c k).coordinateClosure, v q = F q := by
  obtain ⟨G, hG, δ, hδ, hGF⟩ := exists_contDiff_coreExtension_uniform hc k hF hS hSb
  have hdomK : ((c k).domain : Set E) ⊆ (c k).coordinateClosure :=
    (c k).domain_subset_coordinateClosure (hc k)
  have hagree : ∀ q ∈ B, 0 < q 0 → q 0 < δ → G q = F q := by
    intro q hq h0 hδq
    obtain ⟨s, hs, hds⟩ := hBS q hq h0.le
    exact hGF q ⟨mem_thickening_iff.2 ⟨s, hs, hds.trans_lt hδq⟩, hdomK (hBd q hq h0)⟩
  have hcont0 : Continuous fun q : E => q 0 := PiLp.continuous_apply 2 _ 0
  refine ⟨fun q => if q 0 < δ / 2 then G q else F q, ?_, ?_⟩
  · intro q hq
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hq0 : q 0 < δ
    · have hev : (fun q => if q 0 < δ / 2 then G q else F q) =ᶠ[𝓝 q] G := by
        filter_upwards [hB.mem_nhds hq, hcont0.continuousAt.eventually (gt_mem_nhds hq0)]
          with q' hq' hlt
        by_cases h2 : q' 0 < δ / 2
        · simp [h2]
        · simp only [h2, ite_false]
          exact (hagree q' hq' (by linarith) hlt).symm
      exact (hG.contDiffAt).congr_of_eventuallyEq hev
    · have hq0' : δ / 2 < q 0 := by linarith
      have hqd : q ∈ (c k).domain := hBd q hq (by linarith)
      have hev : (fun q => if q 0 < δ / 2 then G q else F q) =ᶠ[𝓝 q] F := by
        filter_upwards [hcont0.continuousAt.eventually (lt_mem_nhds hq0')] with q' hlt
        simp [not_lt.2 hlt.le]
      have hFq : ContDiffAt ℝ ∞ F q :=
        hF.contDiffAt (Filter.mem_of_superset ((c k).domain.isOpen.mem_nhds hqd) hdomK)
      exact hFq.congr_of_eventuallyEq hev
  · rintro q ⟨hq, hqK⟩
    have h0 : 0 ≤ q 0 := (c k).coordinateClosure_nonneg hqK
    by_cases h2 : q 0 < δ / 2
    · simp only [h2, ite_true]
      obtain ⟨s, hs, hds⟩ := hBS q hq h0
      exact hGF q ⟨mem_thickening_iff.2 ⟨s, hs, by linarith⟩, hqK⟩
    · simp [h2]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_contDiff_coreExtension_uniform
#print axioms PLaplaceGenus.exists_contDiffOn_glued_reading
