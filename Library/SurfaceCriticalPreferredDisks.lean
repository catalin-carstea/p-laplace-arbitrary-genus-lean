import SurfaceCriticalDisks
noncomputable section
open Set Filter Metric TopologicalSpace
open scoped Manifold Topology ContDiff
namespace PLaplaceGenus
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
private abbrev E := EuclideanSpace ℝ (Fin 2)
theorem exists_disjoint_interiorCoordinateDisks_chartAt {Z : Set M} (hZ : Z.Finite)
    (hZi : Z ⊆ (𝓡∂ 2).interior M) :
    ∃ d : (z : Z) → InteriorCoordinateDisk (z : M),
      Pairwise (fun z w => Disjoint (d z).closedDisk (d w).closedDisk) ∧
      (∀ z, (d z).chart = chartAt (EuclideanHalfSpace 2) (z : M)) ∧
      ∀ z, (d z).closedDisk ∩ Z = {(z : M)} := by
  classical
  obtain ⟨U, hU, hdis⟩ := hZ.t2_separation
  have hd (z : Z) : ∃ d : InteriorCoordinateDisk (z : M), d.chart = chartAt (EuclideanHalfSpace 2) (z : M) ∧ d.closedDisk ⊆ U z := by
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
      rfl, image_subset_iff.mpr fun q hq => (hJinv q hq).1.1⟩
  choose d hd using hd
  refine ⟨d, ?_, fun z => (hd z).1, fun z => ?_⟩
  · intro z w hne
    exact (hdis z.property w.property (fun h => hne (Subtype.ext h))).mono (hd z).2 (hd w).2
  · refine subset_antisymm (fun x hx => ?_) ?_
    · change x = (z : M)
      by_contra hne
      exact (Set.disjoint_left.mp (hdis hx.2 z.property hne)) (hU x).1 ((hd z).2 hx.1)
    · exact singleton_subset_iff.mpr ⟨(d z).openDisk_subset_closedDisk (d z).center_mem_openDisk,
        z.property⟩

#print axioms exists_disjoint_interiorCoordinateDisks_chartAt
end PLaplaceGenus
