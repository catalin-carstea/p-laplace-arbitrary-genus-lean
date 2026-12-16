import SurfaceCharts
import Proof.SurfaceCriticalCounting

noncomputable section

open Set Filter Metric TopologicalSpace
open scoped Manifold Topology ContDiff

namespace PLaplaceGenus

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

private abbrev E := EuclideanSpace ℝ (Fin 2)

/-- A closed coordinate disk contained in the surface interior, with a
specified interior center. -/
structure InteriorCoordinateDisk (x : M) where
  chart : OpenPartialHomeomorph M (EuclideanHalfSpace 2)
  chart_mem : chart ∈ atlas (EuclideanHalfSpace 2) M
  center_mem : x ∈ chart.source
  radius : ℝ
  radius_pos : 0 < radius
  ball_target :
    closedBall (chart.extend (𝓡∂ 2) x) radius ⊆ (chart.extend (𝓡∂ 2)).target
  maps_interior :
    MapsTo (chart.extend (𝓡∂ 2)).symm (closedBall (chart.extend (𝓡∂ 2) x) radius)
      ((𝓡∂ 2).interior M)

namespace InteriorCoordinateDisk

variable {x : M} (d : InteriorCoordinateDisk x)

def closedDisk : Set M :=
  (d.chart.extend (𝓡∂ 2)).symm '' closedBall (d.chart.extend (𝓡∂ 2) x) d.radius

def openDisk : Set M :=
  (d.chart.extend (𝓡∂ 2)).symm '' ball (d.chart.extend (𝓡∂ 2) x) d.radius

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem isCompact_closedDisk : IsCompact d.closedDisk :=
  (isCompact_closedBall _ _).image_of_continuousOn
    (d.chart.continuousOn_extend_symm.mono d.ball_target)

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem isOpen_openDisk : IsOpen d.openDisk := by
  let J := d.chart.extend (𝓡∂ 2)
  let B := ball (J x) d.radius
  have ht : B ⊆ J.target := ball_subset_closedBall.trans d.ball_target
  have he : J.symm '' B = d.chart.source ∩ J ⁻¹' B := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqs : J.symm q ∈ J.source := J.map_target (ht hq)
      refine ⟨by simpa only [J, OpenPartialHomeomorph.extend_source] using hqs, ?_⟩
      change J (J.symm q) ∈ B
      rwa [J.right_inv (ht hq)]
    · rintro ⟨hy, hq⟩
      exact ⟨J y, hq, J.left_inv (by simpa only [J, OpenPartialHomeomorph.extend_source] using hy)⟩
  change IsOpen (J.symm '' B)
  rw [he]
  exact (d.chart.continuousOn_extend.mono (by simp only [OpenPartialHomeomorph.extend_source]; exact Subset.rfl))
    |>.isOpen_inter_preimage d.chart.open_source isOpen_ball

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem openDisk_subset_closedDisk : d.openDisk ⊆ d.closedDisk :=
  image_mono ball_subset_closedBall

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem center_mem_openDisk : x ∈ d.openDisk :=
  ⟨d.chart.extend (𝓡∂ 2) x, mem_ball_self d.radius_pos,
    (d.chart.extend (𝓡∂ 2)).left_inv (by simpa only [OpenPartialHomeomorph.extend_source] using d.center_mem)⟩

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem closedDisk_subset_interior : d.closedDisk ⊆ (𝓡∂ 2).interior M :=
  d.maps_interior.image_subset

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- The closed coordinate disk is the closure of its open disk. -/
theorem closure_openDisk : closure d.openDisk = d.closedDisk := by
  apply subset_antisymm (closure_minimal d.openDisk_subset_closedDisk d.isCompact_closedDisk.isClosed)
  let J := d.chart.extend (𝓡∂ 2)
  have hb : closure (ball (J x) d.radius) = closedBall (J x) d.radius :=
    closure_ball _ d.radius_pos.ne'
  have hJ : ContinuousOn J.symm (closure (ball (J x) d.radius)) := by
    rw [hb]
    exact d.chart.continuousOn_extend_symm.mono d.ball_target
  have h := hJ.image_closure
  rw [hb] at h
  exact h

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- The manifold frontier of the excision is exactly its coordinate circle. -/
theorem frontier_openDisk_eq_coordinateSphere :
    frontier d.openDisk =
      (d.chart.extend (𝓡∂ 2)).symm '' sphere (d.chart.extend (𝓡∂ 2) x) d.radius := by
  rw [frontier, d.closure_openDisk, d.isOpen_openDisk.interior_eq]
  let J := d.chart.extend (𝓡∂ 2)
  let B := ball (J x) d.radius
  let D := closedBall (J x) d.radius
  change J.symm '' D \ J.symm '' B = J.symm '' sphere (J x) d.radius
  ext y
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hnot⟩
    have hnot' : q ∉ B := fun hB => hnot (mem_image_of_mem _ hB)
    exact ⟨q, mem_sphere.mpr (le_antisymm (mem_closedBall.mp hq) (not_lt.mp hnot')), rfl⟩
  · rintro ⟨q, hq, rfl⟩
    have hqD : q ∈ D := sphere_subset_closedBall hq
    refine ⟨mem_image_of_mem _ hqD, ?_⟩
    rintro ⟨q', hq', h⟩
    have he := J.symm.injOn (d.ball_target (ball_subset_closedBall hq')) (d.ball_target hqD) h
    exact (not_lt_of_ge (mem_sphere.mp hq).ge) (mem_ball.mp (he ▸ hq'))

end InteriorCoordinateDisk

/-- Finitely many interior points can be excised in disjoint coordinate
disks. Each closed disk meets the chosen set only at its own center. -/
theorem exists_disjoint_interiorCoordinateDisks {Z : Set M} (hZ : Z.Finite)
    (hZi : Z ⊆ (𝓡∂ 2).interior M) :
    ∃ d : (z : Z) → InteriorCoordinateDisk (z : M),
      Pairwise (fun z w => Disjoint (d z).closedDisk (d w).closedDisk) ∧
      ∀ z, (d z).closedDisk ∩ Z = {(z : M)} := by
  classical
  obtain ⟨U, hU, hdis⟩ := hZ.t2_separation
  have hd (z : Z) : ∃ d : InteriorCoordinateDisk (z : M), d.closedDisk ⊆ U z := by
    let e := chartAt (EuclideanHalfSpace 2) (z : M)
    let J := e.extend (𝓡∂ 2)
    have hsource : (z : M) ∈ e.source := mem_chart_source _ _
    have hzI : (z : M) ∈ (𝓡∂ 2).interior M := hZi z.property
    have hrange : J z ∈ interior (range (𝓡∂ 2)) := by
      exact interior_mono (e.extend_target_subset_range (I := 𝓡∂ 2))
        (((𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
          (chart_mem_atlas _ _) hsource).mp hzI)
    let V := (U z ∩ (𝓡∂ 2).interior M) ∩ e.source
    have hV : IsOpen V := ((hU z).2.inter ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))).inter
      e.open_source
    have hVz : (z : M) ∈ V := ⟨⟨(hU z).1, hzI⟩, hsource⟩
    have hJ : J '' V ∈ 𝓝 (J z) :=
      e.extend_image_nhds_mem_nhds_of_mem_interior_range hsource hrange (hV.mem_nhds hVz)
    obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.mem_iff.mp hJ
    have hb : closedBall (J z) r ⊆ J.target :=
      hrV.trans (image_subset_iff.mpr fun y hy => J.map_source
        (by simpa only [J, OpenPartialHomeomorph.extend_source] using hy.2))
    have hJinv (q : E) (hq : q ∈ closedBall (J z) r) : J.symm q ∈ V := by
      obtain ⟨y, hy, rfl⟩ := hrV hq
      rw [J.left_inv (by simpa only [J, OpenPartialHomeomorph.extend_source] using hy.2)]
      exact hy
    exact ⟨⟨e, chart_mem_atlas _ _, hsource, r, hr, hb, fun q hq => (hJinv q hq).1.2⟩,
      image_subset_iff.mpr fun q hq => (hJinv q hq).1.1⟩
  choose d hd using hd
  refine ⟨d, ?_, fun z => ?_⟩
  · intro z w hne
    exact (hdis z.property w.property (fun h => hne (Subtype.ext h))).mono (hd z) (hd w)
  · refine subset_antisymm (fun x hx => ?_) ?_
    · change x = (z : M)
      by_contra hne
      exact (Set.disjoint_left.mp (hdis hx.2 z.property hne)) (hU x).1 (hd z hx.1)
    · exact singleton_subset_iff.mpr ⟨(d z).openDisk_subset_closedDisk (d z).center_mem_openDisk,
        z.property⟩

#print axioms exists_disjoint_interiorCoordinateDisks

end PLaplaceGenus
