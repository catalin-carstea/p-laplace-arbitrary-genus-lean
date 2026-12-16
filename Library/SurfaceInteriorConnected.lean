import PreconnectedDenseInterior
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Convex.Topology

open Set Function Filter Metric
open scoped Manifold Topology

namespace PLaplaceGenus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The smooth manifold interior is dense, including at its boundary and
corner points. -/
theorem dense_manifoldInterior : Dense (I.interior M) := by
  intro x
  rw [_root_.mem_closure_iff]
  intro U hU hx
  let e := extChartAt I x
  let O := e.symm ⁻¹' U
  have hxS : x ∈ e.source := mem_extChartAt_source x
  have hO : O ∈ 𝓝 (e x) := (continuousAt_extChartAt_symm (I := I) x).preimage_mem_nhds
    (hU.mem_nhds (by rwa [e.left_inv hxS]))
  have hcl : e x ∈ closure (interior e.target) :=
    extChartAt_target_subset_closure_interior (I := I) (mem_extChartAt_target x)
  obtain ⟨z,hzO,hzi⟩ := (mem_closure_iff_nhds.mp hcl) O hO
  have hz : z ∈ e.target := interior_subset hzi
  refine ⟨e.symm z,hzO,?_⟩
  change I.IsInteriorPoint (e.symm z)
  apply (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero (chart_mem_atlas H x) ?_).2
  · change e (e.symm z) ∈ interior e.target
    rwa [e.right_inv hz]
  · simpa only [e, extChartAt_source] using e.map_target hz

/-- A connected smooth manifold stays connected after removing its
manifold boundary. Small chart neighborhoods meet its interior in
images of convex relatively open balls. -/
theorem isPreconnected_manifoldInterior [PreconnectedSpace M] :
    IsPreconnected (I.interior M) := by
  apply isPreconnected_of_dense_of_locally_preconnected_inter (dense_manifoldInterior (I := I))
  intro x
  let e := extChartAt I x
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    (extChartAt_target_eventuallyEqSet (I := I) (x := x))
  let B := ball (e x) r
  have hRead {z : E} (hz : z ∈ B) : z ∈ e.target ↔ z ∈ range I := hball hz
  have hInt {z : E} (hz : z ∈ B) : z ∈ interior e.target ↔ z ∈ interior (range I) := by
    have he : e.target =ᶠ[𝓝 z] range I := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact hRead hy
    exact he.mem_interior_iff
  let U := e.source ∩ e ⁻¹' B
  have hxS : x ∈ e.source := mem_extChartAt_source x
  have hOpenU : IsOpen U := by
    simpa only [U,e, extChartAt_source] using
      isOpen_extChartAt_preimage (I := I) (s := B) x isOpen_ball
  refine ⟨U,hOpenU,
    ⟨hxS,mem_ball_self hr⟩,?_⟩
  have he : e.symm '' (B ∩ interior (range I)) = U ∩ I.interior M := by
    ext y
    constructor
    · rintro ⟨z,⟨hzB,hzI⟩,rfl⟩
      have hzT : z ∈ e.target := (hRead hzB).mpr (interior_subset hzI)
      have hsrc : e.symm z ∈ e.source := e.map_target hzT
      have hzy : e (e.symm z) = z := e.right_inv hzT
      refine ⟨⟨hsrc,by change e (e.symm z) ∈ B; rwa [hzy]⟩,?_⟩
      change I.IsInteriorPoint (e.symm z)
      have hsrc' : e.symm z ∈ (chartAt H x).source := by
        simpa only [e,extChartAt_source] using hsrc
      apply (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero (chart_mem_atlas H x) hsrc').2
      change e (e.symm z) ∈ interior e.target
      rw [hzy]
      exact (hInt hzB).mpr hzI
    · rintro ⟨⟨hyS,hyB⟩,hyI⟩
      have hyS' : y ∈ (chartAt H x).source := by simpa only [e,extChartAt_source] using hyS
      have hyI' : e y ∈ interior e.target :=
        (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero (chart_mem_atlas H x) hyS').mp hyI
      exact ⟨e y,⟨hyB,(hInt hyB).mp hyI'⟩,e.left_inv hyS⟩
  rw [← he]
  exact ((convex_ball (e x) r).inter I.convex_range.interior).isPreconnected.image _
    ((continuousOn_extChartAt_symm x).mono fun z hz => (hRead hz.1).mpr (interior_subset hz.2))

end PLaplaceGenus

#print axioms PLaplaceGenus.isPreconnected_manifoldInterior
