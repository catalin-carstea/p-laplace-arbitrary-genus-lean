import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace PLaplaceGenus

noncomputable section

/-- A chart trimmed to a ball relative to the closed half-plane, with
its closed relative ball still in the original chart target. -/
structure RelativelyCompactSurfaceChart (M : Type*) [TopologicalSpace M] where
  chart : OpenPartialHomeomorph M (EuclideanHalfSpace 2)
  center : EuclideanHalfSpace 2
  radius : ℝ
  radius_pos : 0 < radius
  closedBall_subset_target :
    (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) ⁻¹'
      closedBall center.val radius ⊆ chart.target

namespace RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M]
variable (c : RelativelyCompactSurfaceChart M)

def source : Set M :=
  c.chart.symm '' ((Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) ⁻¹'
    ball c.center.val c.radius)

/-- The inner half-radius chart, where a supported local lift can be recovered. -/
def innerSource : Set M :=
  c.chart.symm '' ((Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) ⁻¹'
    ball c.center.val (c.radius / 2))

theorem innerSource_subset_source : c.innerSource ⊆ c.source :=
  image_mono (preimage_mono (ball_subset_ball (half_le_self c.radius_pos.le)))

theorem isOpen_innerSource : IsOpen c.innerSource :=
  c.chart.isOpen_image_symm_of_subset_target (isOpen_ball.preimage continuous_subtype_val)
    (fun _ hy => c.closedBall_subset_target
      (ball_subset_closedBall (ball_subset_ball (half_le_self c.radius_pos.le) hy)))

theorem mem_innerSource_iff {x : M} :
    x ∈ c.innerSource ↔ x ∈ c.chart.source ∧
      dist (c.chart x).val c.center.val < c.radius / 2 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : y ∈ c.chart.target := c.closedBall_subset_target
      (ball_subset_closedBall (ball_subset_ball (half_le_self c.radius_pos.le) hy))
    rw [c.chart.right_inv hy']
    exact ⟨c.chart.map_target hy', hy⟩
  · rintro ⟨hx, hdist⟩
    exact ⟨c.chart x, hdist, c.chart.left_inv hx⟩

/-- The part of the trimmed chart used to integrate over the surface interior. -/
def domain : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := ball c.center.val c.radius ∩ {x | 0 < x 0}
  is_open' := isOpen_ball.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))

theorem source_subset : c.source ⊆ c.chart.source := by
  rintro _ ⟨y, hy, rfl⟩
  exact c.chart.map_target (c.closedBall_subset_target (ball_subset_closedBall hy))

theorem isOpen_source : IsOpen c.source :=
  c.chart.isOpen_image_symm_of_subset_target (isOpen_ball.preimage continuous_subtype_val)
    (fun _ hy => c.closedBall_subset_target (ball_subset_closedBall hy))

theorem center_mem_source : c.chart.symm c.center ∈ c.source :=
  ⟨c.center, show c.center.val ∈ ball c.center.val c.radius from mem_ball_self c.radius_pos, rfl⟩

theorem convex_domain : Convex ℝ (c.domain : Set (EuclideanSpace ℝ (Fin 2))) :=
  (convex_ball _ _).inter (convex_halfSpace_gt ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).toLinearMap.isLinear) 0)

theorem bounded_domain : Bornology.IsBounded (c.domain : Set (EuclideanSpace ℝ (Fin 2))) :=
  isBounded_ball.subset inter_subset_left

theorem domain_nonempty : (c.domain : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
  have hc : c.center.val ∈ range (𝓡∂ 2) := mem_range_self c.center
  have hcl := (𝓡∂ 2).range_subset_closure_interior hc
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at hcl
  exact mem_closure_iff.1 hcl _ isOpen_ball (mem_ball_self c.radius_pos)

/-- The closure of the trimmed source is compact and lies in the larger chart. -/
theorem compact_closure_source [T2Space M] :
    IsCompact (closure c.source) ∧ closure c.source ⊆ c.chart.source := by
  let K := (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) ⁻¹'
    closedBall c.center.val c.radius
  have hK : IsCompact K := by
    have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} :=
      isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)
    exact hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall _ _)
  have hKsub : K ⊆ c.chart.target := c.closedBall_subset_target
  have himage : IsCompact (c.chart.symm '' K) :=
    hK.image_of_continuousOn (c.chart.symm.continuousOn.mono hKsub)
  have hcl : closure c.source ⊆ c.chart.symm '' K :=
    closure_minimal (image_mono fun _ hx => ball_subset_closedBall hx) himage.isClosed
  exact ⟨himage.of_isClosed_subset isClosed_closure hcl,
    hcl.trans (by rintro _ ⟨y, hy, rfl⟩; exact c.chart.map_target (hKsub hy))⟩

end RelativelyCompactSurfaceChart

/-- Shrink a chart at a prescribed point, retaining the point in its
inner half-radius source. -/
theorem exists_trimmedSurfaceChart {M : Type*} [TopologicalSpace M]
    (f : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) {x : M} (hx : x ∈ f.source) :
    ∃ c : RelativelyCompactSurfaceChart M,
      c.chart = f ∧ c.center = c.chart x ∧ x ∈ c.innerSource := by
  obtain ⟨O, hO, hpre⟩ := isOpen_induced_iff.1 f.open_target
  have hfx : f x ∈ f.target := f.map_source hx
  have hmem : (f x).val ∈ O := by rw [← hpre] at hfx; exact hfx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hmem)
  let c : RelativelyCompactSurfaceChart M := {
    chart := f
    center := f x
    radius := r / 2
    radius_pos := half_pos hr
    closedBall_subset_target := by
      intro y hy
      rw [← hpre]
      apply hball
      exact closedBall_subset_ball (half_lt_self hr) hy }
  refine ⟨c, rfl, rfl, ?_⟩
  refine ⟨f x, ?_, f.left_inv hx⟩
  change (f x).val ∈ ball (f x).val (c.radius / 2)
  exact mem_ball_self (half_pos c.radius_pos)

/-- The inner half-radius sources of a finite family of trimmed charts cover
the compact space. The family retains the prescribed chart center. -/
theorem exists_finite_surfaceCharts_innerSource {M : Type*} [TopologicalSpace M]
    [CompactSpace M] (e : M → OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (hsource : ∀ x, x ∈ (e x).source) (anchor : M) :
    ∃ s : Finset M, anchor ∈ s ∧
      ∃ c : (i : s) → RelativelyCompactSurfaceChart M,
        (∀ i, (c i).chart = e i.val) ∧
        (∀ i, (c i).center = (c i).chart i.val) ∧
        (⋃ i, (c i).source) = univ ∧ (⋃ i, (c i).innerSource) = univ := by
  classical
  choose c hc hcenter hmem using fun x => exists_trimmedSurfaceChart (e x) (hsource x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (c x).innerSource)
    (fun x => (c x).isOpen_innerSource) (fun x _ => mem_iUnion_of_mem x (hmem x))
  have hinner : (⋃ i : (↑(insert anchor s) : Set M), (c i.val).innerSource) = univ := by
    apply Subset.antisymm (subset_univ _)
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hs hx)
    obtain ⟨his, hxi⟩ := mem_iUnion.1 hi
    exact mem_iUnion_of_mem ⟨i, Finset.mem_insert_of_mem his⟩ hxi
  refine ⟨insert anchor s, Finset.mem_insert_self _ _, fun i => c i.val,
    fun i => hc i.val, fun i => hcenter i.val, Subset.antisymm (subset_univ _) ?_, hinner⟩
  rw [← hinner]
  exact iUnion_mono fun i => (c i.val).innerSource_subset_source

/-- A compact half-plane charted space admits a finite cover by trimmed
charts, retaining a prescribed chart center in the subcover. -/
theorem exists_finite_surfaceCharts {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (e : M → OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (hsource : ∀ x, x ∈ (e x).source) (anchor : M) :
    ∃ s : Finset M, anchor ∈ s ∧
      ∃ c : (i : s) → RelativelyCompactSurfaceChart M,
        (∀ i, (c i).chart = e i.val) ∧
        (∀ i, (c i).center = (c i).chart i.val) ∧
        (⋃ i, (c i).source) = univ := by
  obtain ⟨s, hs, c, hc, hcenter, hcover, _⟩ := exists_finite_surfaceCharts_innerSource e hsource anchor
  exact ⟨s, hs, c, hc, hcenter, hcover⟩

section Smooth

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

private theorem interiorPoint_iff_pos {e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) {x : M} (hx : x ∈ e.source) :
    (𝓡∂ 2).IsInteriorPoint x ↔ 0 < (e x).val 0 := by
  rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he hx]
  have hr := interior_range_modelWithCornersEuclideanHalfSpace 2
  constructor
  · intro h
    have h' := e.interior_extend_target_subset_interior_range h
    rw [hr] at h'
    exact h'
  · intro h
    apply e.mem_interior_extend_target (e.map_source hx)
    rw [hr]
    exact h

/-- In any smooth half-plane chart, the boundary is the zero slice of
the normal coordinate. -/
theorem surfaceBoundaryPoint_iff_chart_zero {e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) {x : M} (hx : x ∈ e.source) :
    (𝓡∂ 2).IsBoundaryPoint x ↔ (e x).val 0 = 0 := by
  rw [(𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x, interiorPoint_iff_pos he hx, not_lt]
  exact ⟨fun h => le_antisymm h (e x).property, fun h => h.le⟩

/-- The selected boundary chart can be centered on the flat boundary
of the half-plane. -/
theorem RelativelyCompactSurfaceChart.center_on_model_boundary
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {x : M} (hx : x ∈ c.chart.source) (hcenter : c.center = c.chart x)
    (hb : (𝓡∂ 2).IsBoundaryPoint x) : c.center.val 0 = 0 := by
  rw [hcenter]
  exact (surfaceBoundaryPoint_iff_chart_zero hc hx).1 hb

/-- The boundary of a compact bordered surface is covered by finitely many
inner chart sources, all centered on the boundary. -/
theorem exists_finite_boundarySurfaceCharts [CompactSpace M]
    (e : M → OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (hsource : ∀ x, x ∈ (e x).source) (hatlas : ∀ x, e x ∈ atlas (EuclideanHalfSpace 2) M) :
    ∃ (s : Finset ((𝓡∂ 2).boundary M)) (c : (i : s) → RelativelyCompactSurfaceChart M),
      (∀ i, (c i).chart = e i.val.val ∧ (c i).center = (c i).chart i.val.val ∧
        (c i).center.val 0 = 0) ∧ (𝓡∂ 2).boundary M ⊆ ⋃ i, (c i).innerSource := by
  classical
  let B := (𝓡∂ 2).boundary M
  have hB : IsCompact B := ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isCompact
  have hlocal (x : B) : ∃ c : RelativelyCompactSurfaceChart M,
      c.chart = e x.val ∧ c.center = c.chart x.val ∧ x.val ∈ c.innerSource :=
    exists_trimmedSurfaceChart (e x.val) (hsource x.val)
  choose c hc hcenter hmem using hlocal
  obtain ⟨s, hs⟩ := hB.elim_finite_subcover (fun x : B => (c x).innerSource)
    (fun x => (c x).isOpen_innerSource) (fun x hx => mem_iUnion_of_mem ⟨x, hx⟩ (hmem ⟨x, hx⟩))
  refine ⟨s, fun i => c i.val, ?_, ?_⟩
  · intro i
    refine ⟨hc i.val, hcenter i.val, ?_⟩
    exact (c i.val).center_on_model_boundary (hc i.val ▸ hatlas i.val.val)
      (hc i.val ▸ hsource i.val.val) (hcenter i.val) i.val.property
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hs hx)
    obtain ⟨his, hxi⟩ := mem_iUnion.1 hi
    exact mem_iUnion_of_mem ⟨i, his⟩ hxi

/-- Every nonempty open subset of the surface contains an interior point. -/
theorem dense_surfaceInterior : Dense ((𝓡∂ 2).interior M) := by
  refine dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ => ?_
  let e := chartAt (EuclideanHalfSpace 2) x
  have hxsrc : x ∈ e.source := mem_chart_source _ x
  have hV : IsOpen (e '' (U ∩ e.source)) :=
    e.isOpen_image_of_subset_source (hU.inter e.open_source) inter_subset_right
  obtain ⟨O, hO, hpre⟩ := isOpen_induced_iff.1 hV
  have hy : (e x).val ∈ O := by
    change e x ∈ Subtype.val ⁻¹' O
    exact hpre.symm ▸ mem_image_of_mem e ⟨hx, hxsrc⟩
  have hcl := (𝓡∂ 2).range_subset_closure_interior (mem_range_self (e x))
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at hcl
  obtain ⟨y, hyO, hypos⟩ := mem_closure_iff.1 hcl O hO hy
  let yH : EuclideanHalfSpace 2 := ⟨y, le_of_lt hypos⟩
  have hyH : yH ∈ e '' (U ∩ e.source) := hpre ▸ hyO
  obtain ⟨z, hz, hez⟩ := hyH
  exact ⟨z, hz.1, (interiorPoint_iff_pos (chart_mem_atlas _ x) hz.2).2 (hez.symm ▸ hypos)⟩

namespace RelativelyCompactSurfaceChart

variable (c d : RelativelyCompactSurfaceChart M)

noncomputable abbrev coordinates : PartialEquiv M (EuclideanSpace ℝ (Fin 2)) :=
  c.chart.extend (𝓡∂ 2)

/-- The coordinates of the trimmed surface interior are the open half-ball
used as the chart domain. -/
theorem coordinates_image_source_interior
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) :
    c.coordinates '' (c.source ∩ (𝓡∂ 2).interior M) = (c.domain : Set _) := by
  ext y
  constructor
  · rintro ⟨x, ⟨⟨z, hz, rfl⟩, hxint⟩, rfl⟩
    have hzt := c.closedBall_subset_target (ball_subset_closedBall hz)
    have hx := c.chart.map_target hzt
    have hpos := (interiorPoint_iff_pos hc hx).1 hxint
    change (c.chart (c.chart.symm z)).val ∈ ball c.center.val c.radius ∩ {x | 0 < x 0}
    rw [c.chart.right_inv hzt] at hpos ⊢
    exact ⟨hz, hpos⟩
  · intro hy
    have hy' : y ∈ ball c.center.val c.radius ∩ {x | 0 < x 0} := hy
    let z : EuclideanHalfSpace 2 := ⟨y, le_of_lt hy'.2⟩
    have hz : z ∈ (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) ⁻¹'
        ball c.center.val c.radius := hy'.1
    have hzt := c.closedBall_subset_target (ball_subset_closedBall hz)
    have hx := c.chart.map_target hzt
    have he : c.chart (c.chart.symm z) = z := c.chart.right_inv hzt
    refine ⟨c.chart.symm z, ⟨mem_image_of_mem _ hz, ?_⟩, ?_⟩
    · apply (interiorPoint_iff_pos hc hx).2
      rw [he]
      exact hy'.2
    · exact congrArg Subtype.val he

/-- The oriented transition maps are to be restricted to this source
overlap, written in the coordinates of the first chart. -/
def overlapInterior : Set (EuclideanSpace ℝ (Fin 2)) :=
  c.coordinates '' ((c.source ∩ d.source) ∩ (𝓡∂ 2).interior M)

theorem isOpen_overlapInterior (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) :
    IsOpen (c.overlapInterior d) := by
  apply isOpen_iff_mem_nhds.2
  rintro _ ⟨x, hx, rfl⟩
  have hsrc := c.source_subset hx.1.1
  have hpos := (interiorPoint_iff_pos hc hsrc).1 hx.2
  have hext : c.coordinates x ∈ interior (range (𝓡∂ 2)) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact hpos
  have hopen : IsOpen ((c.source ∩ d.source) ∩ (𝓡∂ 2).interior M) :=
    (c.isOpen_source.inter d.isOpen_source).inter ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))
  exact c.chart.extend_image_nhds_mem_nhds_of_mem_interior_range hsrc hext (hopen.mem_nhds hx)

theorem overlapInterior_subset_domain (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) :
    c.overlapInterior d ⊆ (c.domain : Set _) := by
  rw [← c.coordinates_image_source_interior hc]
  exact image_mono fun _ hx => ⟨hx.1.1, hx.2⟩

theorem overlapInterior_nonempty (h : (c.source ∩ d.source).Nonempty) :
    (c.overlapInterior d).Nonempty :=
  ((dense_surfaceInterior (M := M)).inter_open_nonempty _ (c.isOpen_source.inter d.isOpen_source) h).image _

noncomputable abbrev coordinateChange : PartialEquiv (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2)) :=
  (𝓡∂ 2).extendCoordChange c.chart d.chart

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem overlapInterior_subset_changeSource :
    c.overlapInterior d ⊆ (c.coordinateChange d).source := by
  rw [← OpenPartialHomeomorph.extend_image_source_inter]
  exact image_mono fun _ hx => ⟨c.source_subset hx.1.1, d.source_subset hx.1.2⟩

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem coordinateChange_image_overlapInterior :
    c.coordinateChange d '' c.overlapInterior d = d.overlapInterior c := by
  have hchange (x : M) (hx : x ∈ c.chart.source) :
      c.coordinateChange d (c.coordinates x) = d.coordinates x := by
    change d.coordinates (c.coordinates.symm (c.coordinates x)) = d.coordinates x
    have hx' : x ∈ c.coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using hx
    rw [c.coordinates.left_inv hx']
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩, (hchange x (c.source_subset hx.1.1)).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c.coordinates x, ⟨x, ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩, rfl⟩,
      hchange x (c.source_subset hx.1.2)⟩

/-- Smooth oriented transitions have uniform derivative and determinant
bounds on the overlap of the trimmed charts. -/
theorem coordinateChange_bounds [T2Space M]
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ x ∈ (c.coordinateChange d).source,
      0 < (fderivWithin ℝ (c.coordinateChange d) (c.coordinateChange d).source x).det) :
    DifferentiableOn ℝ (c.coordinateChange d) (c.overlapInterior d) ∧
    ∃ B δ : ℝ, 0 < δ ∧ ∀ x ∈ c.overlapInterior d,
      ‖fderiv ℝ (c.coordinateChange d) x‖ ≤ B ∧ δ ≤ (fderiv ℝ (c.coordinateChange d) x).det := by
  let K := c.coordinates '' (closure c.source ∩ closure d.source)
  let φ := c.coordinateChange d
  have hsub : closure c.source ∩ closure d.source ⊆ c.chart.source ∩ d.chart.source :=
    inter_subset_inter c.compact_closure_source.2 d.compact_closure_source.2
  have hK : IsCompact K :=
    (c.compact_closure_source.1.inter_right isClosed_closure).image_of_continuousOn
      (c.chart.continuousOn_extend.mono fun _ hx => by
        simpa only [OpenPartialHomeomorph.extend_source] using (hsub hx).1)
  have hKsub : K ⊆ φ.source := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact image_mono hsub
  have hoverlap : c.overlapInterior d ⊆ K :=
    image_mono fun _ hx => ⟨subset_closure hx.1.1, subset_closure hx.1.2⟩
  have hφ : ContDiffOn ℝ ∞ φ φ.source :=
    (𝓡∂ 2).contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas hc) (IsManifold.subset_maximalAtlas hd)
  have hD : ContinuousOn (fderivWithin ℝ φ φ.source) φ.source :=
    hφ.continuousOn_fderivWithin ((𝓡∂ 2).uniqueDiffOn_extendCoordChange_source) (by simp)
  have hdet : ContinuousOn (fun x => (fderivWithin ℝ φ φ.source x).det) K :=
    ContinuousLinearMap.continuous_det.comp_continuousOn (hD.mono hKsub)
  obtain ⟨δ, hδ, hδle⟩ := hK.exists_forall_le' hdet (fun x hx => horient x (hKsub hx))
  obtain ⟨B, hB⟩ := hK.bddAbove_image (hD.mono hKsub).norm
  refine ⟨(hφ.differentiableOn (by simp)).mono (c.overlapInterior_subset_changeSource d),
    B, δ, hδ, fun x hx => ?_⟩
  have hnhds : φ.source ∈ 𝓝 x :=
    Filter.mem_of_superset ((c.isOpen_overlapInterior d hc).mem_nhds hx)
      (c.overlapInterior_subset_changeSource d)
  rw [← fderivWithin_of_mem_nhds hnhds]
  exact ⟨hB ⟨x, hoverlap hx, rfl⟩, hδle x (hoverlap hx)⟩

theorem overlapInterior_volume_ne_zero (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (h : (c.source ∩ d.source).Nonempty) :
    MeasureTheory.volume (c.overlapInterior d) ≠ 0 :=
  (c.isOpen_overlapInterior d hc).measure_ne_zero _ (c.overlapInterior_nonempty d h)

end RelativelyCompactSurfaceChart

/-- The overlap paths required by the chart Poincaré argument are
available for a cover of a connected surface. -/
theorem surfaceCharts_overlap_paths {ι : Type*} [PreconnectedSpace M]
    (c : ι → RelativelyCompactSurfaceChart M) (hcover : (⋃ i, (c i).source) = univ)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) (root i : ι) :
    Relation.ReflTransGen
      (fun i j => MeasureTheory.volume ((c i).overlapInterior (c j)) ≠ 0) root i := by
  have hpre : IsPreconnected (⋃ i, (c i).source) := hcover ▸ isPreconnected_univ
  have hne (j : ι) : (c j).source.Nonempty := ⟨_, (c j).center_mem_source⟩
  exact Relation.ReflTransGen.mono
    (fun a b hab => (c a).overlapInterior_volume_ne_zero (c b) (hc a) hab) root i
    (hpre.transGen_of_iUnion (fun j => (c j).isOpen_source) root i
      (hne root) (hne i)).to_reflTransGen

end Smooth

end

end PLaplaceGenus
