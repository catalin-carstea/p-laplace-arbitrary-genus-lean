import SurfaceBoundarySmoothSPD
import SurfaceFiniteBoundaryRegularityPatches

noncomputable section

open Set Filter Metric TopologicalSpace
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]

/-- Trim the prescribed chart at the actual boundary point so the same
closed chart core lies in an ambient smooth SPD extension of its read. -/
theorem exists_boundaryChart_with_smooth_spd_extension
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (he : e ∈ atlas (EuclideanHalfSpace 2) M)
    {x : M} (hx : x ∈ e.source) (hxB : (𝓡∂ 2).IsBoundaryPoint x)
    (A : ChartPlane → Mat₂) {U : Set ChartPlane} (hU : IsOpen U)
    (hq : (e x).val ∈ U)
    (hA : ContDiffOn ℝ ∞ A ({q : ChartPlane | 0 ≤ q 0} ∩ U))
    (hpos : ∀ q ∈ {q : ChartPlane | 0 ≤ q 0} ∩ U, (A q).PosDef) :
    ∃ (c : RelativelyCompactSurfaceChart M) (O : Opens ChartPlane)
      (G : ChartPlane → Mat₂),
      c.chart = e ∧ c.center = e x ∧ c.center.val 0 = 0 ∧
      x ∈ c.boundaryRegularityPatch ∧ closedBall c.center.val (c.radius / 2) ⊆ O ∧
      ContDiff ℝ ∞ G ∧ (∀ q ∈ O, (G q).PosDef) ∧
      (∀ q ∈ c.domain, G q = A q) ∧ ContDiffOn ℝ ∞ A c.domain := by
  have hz := (surfaceBoundaryPoint_iff_chart_zero he hx).1 hxB
  obtain ⟨G, hG, hnear⟩ := exists_smooth_spd_halfPlane_germ A hU hq hz hA hpos
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨d, hd, hcenter, _⟩ := exists_trimmedSurfaceChart e hx
  let c : RelativelyCompactSurfaceChart M :=
    { chart := d.chart
      center := d.center
      radius := min d.radius (r / 2)
      radius_pos := lt_min d.radius_pos (half_pos hr)
      closedBall_subset_target := fun y hy => d.closedBall_subset_target
        (closedBall_subset_closedBall (min_le_left _ _) hy) }
  have hc : c.chart = e := hd
  have hcx : c.center = e x := hcenter.trans (congrArg (fun a => a x) hd)
  have hrad : c.radius ≤ r / 2 := min_le_right _ _
  let O : Opens ChartPlane := ⟨ball (e x).val r, isOpen_ball⟩
  refine ⟨c, O, G, hc, hcx, hcx.symm ▸ hz, ?_, ?_, hG, ?_, ?_, ?_⟩
  · have hxs : x ∈ c.source := by
      have hx' : x ∈ c.chart.source := hc.symm ▸ hx
      refine ⟨c.center, show c.center.val ∈ ball c.center.val c.radius from mem_ball_self c.radius_pos, ?_⟩
      rw [hcx, ← hc]
      exact c.chart.left_inv hx'
    exact c.mem_boundaryRegularityPatch_of_center hxs (hcx.trans (congrArg (fun a => a x) hc.symm))
  · rw [hcx]
    exact closedBall_subset_ball (by linarith)
  · intro q hqO
    exact (hball hqO).1
  · intro q hqd
    have hqO : q ∈ O := by
      change q ∈ ball (e x).val r
      rw [← hcx]
      exact ball_subset_ball (by linarith) hqd.1
    exact (hball hqO).2 hqd.2.le
  · apply hG.contDiffOn.congr
    intro q hqd
    have hqO : q ∈ O := by
      change q ∈ ball (e x).val r
      rw [← hcx]
      exact ball_subset_ball (by linarith) hqd.1
    exact ((hball hqO).2 hqd.2.le).symm

/-- Compactness selects protected small patches from the actual smooth
weighted coefficient germs, preserving their preferred charts and reads. -/
theorem exists_finite_boundaryRegularityPatches_with_spd_extensions [CompactSpace M]
    (e : (𝓡∂ 2).boundary M → OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (he : ∀ x, e x ∈ atlas (EuclideanHalfSpace 2) M)
    (hx : ∀ x, x.val ∈ (e x).source)
    (A : (𝓡∂ 2).boundary M → ChartPlane → Mat₂)
    (U : (𝓡∂ 2).boundary M → Set ChartPlane)
    (hU : ∀ x, IsOpen (U x)) (hq : ∀ x, (e x x.val).val ∈ U x)
    (hA : ∀ x, ContDiffOn ℝ ∞ (A x) ({q : ChartPlane | 0 ≤ q 0} ∩ U x))
    (hpos : ∀ x q, q ∈ {q : ChartPlane | 0 ≤ q 0} ∩ U x → (A x q).PosDef) :
    ∃ (s : Finset ((𝓡∂ 2).boundary M)) (c : (i : s) → RelativelyCompactSurfaceChart M)
      (O : (i : s) → Opens ChartPlane) (G : (i : s) → ChartPlane → Mat₂),
      (((𝓡∂ 2).interior M) ∪ (⋃ i, (c i).boundaryRegularityPatch) = univ) ∧
      ∀ i, (c i).chart = e i.val ∧ (c i).center = e i.val i.val.val ∧
        (c i).center.val 0 = 0 ∧ closedBall (c i).center.val ((c i).radius / 2) ⊆ O i ∧
        ContDiff ℝ ∞ (G i) ∧ (∀ q ∈ O i, (G i q).PosDef) ∧
        (∀ q ∈ (c i).domain, G i q = A i.val q) ∧ ContDiffOn ℝ ∞ (A i.val) (c i).domain := by
  classical
  choose c O G hce hcCenter hcZero hpatch hCO hG hGpos hGread hAc using
    (fun x => exists_boundaryChart_with_smooth_spd_extension (e x) (he x) (hx x)
      x.property (A x) (hU x) (hq x) (hA x) (hpos x))
  obtain ⟨s, hs⟩ := exists_finite_boundaryRegularityPatches_subfamily c hpatch
  exact ⟨s, fun i => c i.val, fun i => O i.val, fun i => G i.val, hs,
    fun i => ⟨hce i.val, hcCenter i.val, hcZero i.val, hCO i.val, hG i.val,
      hGpos i.val, hGread i.val, hAc i.val⟩⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_boundaryChart_with_smooth_spd_extension

#print axioms PLaplaceGenus.exists_finite_boundaryRegularityPatches_with_spd_extensions
