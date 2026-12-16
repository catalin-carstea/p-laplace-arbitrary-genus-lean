import SurfaceDirichletLocalAssembly
import SurfaceJetsFromSmooth

noncomputable section

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 155000
set_option backward.isDefEq.respectTransparency false

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction NNReal ENNReal ContDiff Manifold Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0}

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem twoFinite : (2 : ℝ≥0∞) ≠ ⊤ := by simp
local notation "a" => toSobolevChartFamily c hc horient
local notation "U" => SobolevChartFamily.compatibleSubmodule (p := 2) (a) twoFinite
local notation "E" => ChartPlane

/-- A smooth chart representative of the weak solution supplies a local
Hölder patch around any corresponding interior point. -/
theorem nonempty_surfaceLocalHolderPatch_of_smoothInterior
    (hα : α ≤ 1) (u : U) (i : ι) (x : M) (hx : x ∈ (c i).source)
    (hxI : x ∈ (𝓡∂ 2).interior M)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f (c i).domain)
    (hval : (W1p.value (u.val i) : E → ℝ) =ᵐ[(a).chartMeasure i] f) :
    Nonempty (SurfaceLocalHolderPatch (α := α) c hc horient u x) := by
  let q := (c i).coordinates x
  have hq : q ∈ (c i).domain := by
    change q ∈ ((c i).domain : Set E)
    rw [← (c i).coordinates_image_source_interior (hc i)]
    exact ⟨x, ⟨hx, hxI⟩, rfl⟩
  obtain ⟨r, hr, hrK⟩ := nhds_basis_closedBall.mem_iff.mp ((c i).domain.isOpen.mem_nhds hq)
  let K := closedBall q r
  let V := (c i).source ∩ (c i).coordinates ⁻¹' ball q r
  have hcont : ContinuousOn (c i).coordinates (c i).source :=
    (c i).chart.continuousOn_extend.mono fun y hy => by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hy
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hsrc := (c i).isOpen_source.mem_nhds hy.1
    exact inter_mem hsrc (((hcont y hy.1).continuousAt hsrc).preimage_mem_nhds
      (isOpen_ball.mem_nhds hy.2))
  have hK := isCompact_closedBall q r
  have hKc := convex_closedBall q r
  have hKi : (interior K).Nonempty := ⟨q, by
    change q ∈ interior (closedBall q r)
    rw [interior_closedBall _ hr.ne']
    exact mem_ball_self hr⟩
  have hKU : UniqueDiffOn ℝ K := uniqueDiffOn_convex hKc hKi
  have hfK : ContDiffOn ℝ ∞ f K := hf.mono hrK
  have hdK : ContDiffOn ℝ ∞ (fderivWithin ℝ f K) K := hfK.fderivWithin hKU (by simp)
  have hhK : ContDiffOn ℝ 1 (fderivWithin ℝ (fderivWithin ℝ f K) K) K :=
    hdK.fderivWithin hKU (by simp)
  let Q := holderOfContDiffOnCompactConvex hK hKc hhK hα
  have hxV : x ∈ V := ⟨hx, mem_ball_self (x := q) hr⟩
  refine ⟨⟨i, V, hV, hxV, inter_subset_left,
    K, hK, hKc, hKU, fun _ hy => ball_subset_closedBall hy.2,
    f, hfK.of_le (by simp), ?_, ?_⟩⟩
  · refine ⟨‖Q‖₊, ?_⟩
    intro y hy z hz
    exact Q.holderWith_nnnorm ⟨y, hy⟩ ⟨z, hz⟩
  · refine ae_restrict_of_ae_restrict_of_subset ?_ hval
    change surfaceInteriorCoordinatePatch c i V ⊆ (c i).domain
    rw [← (c i).coordinates_image_source_interior (hc i)]
    exact image_mono (inter_subset_inter_left _ inter_subset_left)

#print axioms nonempty_surfaceLocalHolderPatch_of_smoothInterior

end PLaplaceGenus.DirichletHolder
