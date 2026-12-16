import SurfaceDevelopingOrientedAtlas
import SurfacePreferredDevelopingSign

noncomputable section

set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false

open Function Matrix Metric Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "E" => ChartPlane
local notation "IE" => 𝓡 2

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M]

/-- A preferred atlas positively oriented by the developing map yields
one finite Sobolev atlas and a boundary-centered subfamily of that same
atlas for the measured current. -/
theorem exists_measuredPreferredAtlas_of_developing
    (k : M → E) (hk : ContMDiff HS IE ∞ k)
    (l : Manifold.OrientationLift HS M (Fin 2))
    (hl : l.modelOrientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)
    (hko : ∀ x, Manifold.Orientation.IsOrientationPreservingAt (Manifold.Orientation.mk l)
      (Manifold.Orientation.model (I := IE) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation (by simp)) k x)
    (hPreferred : ∀ y q, q ∈ (extChartAt HS y).target →
      0 < (fderivWithin ℝ (k ∘ (extChartAt HS y).symm) (extChartAt HS y).target q).det)
    (anchor : ((HS).boundary M)) :
    ∃ (s : Finset M) (sB : Finset ((HS).boundary M))
      (c : (s ⊕ sB) → RelativelyCompactSurfaceChart M),
      (∀ i, (c i).chart ∈ atlas H M) ∧
      (∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
        0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det) ∧
      (⋃ i, (c i).innerSource) = univ ∧
      (∃ root, (c root).center.val 0 = 0) ∧
      (∃ ρ : SmoothPartitionOfUnity (s ⊕ sB) HS M univ, ρ.IsSubordinate (fun i => (c i).source)) ∧
      (∀ i q, q ∈ (c i).domain → 0 < (fderiv ℝ (k ∘ (c i).coordinates.symm) q).det) ∧
      (∀ j : sB, (c (Sum.inr j)).chart = chartAt H j.val.val) ∧
      (∀ x : ((HS).boundary M), ∃ j : sB, x.val ∈ (c (Sum.inr j)).innerSource) ∧
      (∀ (j : sB) (x : ((HS).boundary M)), x.val ∈ (c (Sum.inr j)).innerSource →
        ∀ hx : x.val ∈ (chartAt H j.val.val).source, l.sign j.val.val ⟨x.val,hx⟩ = 1) := by
  obtain ⟨s,hAnchor,c₀,hChart,hCenter,_,hInner⟩ :=
    exists_finite_surfaceCharts_innerSource (chartAt H) (mem_chart_source H) anchor.val
  obtain ⟨sB,cB,hChartB,hBoundary⟩ :=
    exists_finite_boundarySurfaceCharts (fun x : M => chartAt H x)
      (mem_chart_source H) (chart_mem_atlas H)
  let c : (s ⊕ sB) → RelativelyCompactSurfaceChart M := Sum.elim c₀ cB
  let center : s ⊕ sB → M := Sum.elim Subtype.val (fun j => j.val.val)
  have hcEq (i : s ⊕ sB) : (c i).chart = chartAt H (center i) := by
    cases i with
    | inl i => exact hChart i
    | inr j => exact (hChartB j).1
  have hc (i : s ⊕ sB) : (c i).chart ∈ atlas H M :=
    hcEq i ▸ chart_mem_atlas H (center i)
  have hRead (i : s ⊕ sB) (q : E) (hq : q ∈ (c i).coordinates.target) :
      0 < (fderivWithin ℝ (k ∘ (c i).coordinates.symm) (c i).coordinates.target q).det := by
    simpa only [coordinates,hcEq i,extChartAt] using hPreferred (center i) q (by
      simpa only [coordinates,hcEq i,extChartAt] using hq)
  have hOrient (i j : s ⊕ sB) (q : E) (hq : q ∈ ((c i).coordinateChange (c j)).source) :
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det :=
    surfaceDeveloping_pos_transition k hk (c i).chart (c j).chart
      (IsManifold.subset_maximalAtlas (hc i)) (IsManifold.subset_maximalAtlas (hc j))
      (hRead i) (hRead j) hq
  have hCover : (⋃ i, (c i).innerSource) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hInner.symm ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨Sum.inl i,hi⟩
  have hSourceCover : (⋃ i, (c i).source) = univ := by
    apply Subset.antisymm (subset_univ _)
    rw [← hCover]
    exact iUnion_mono fun i => (c i).innerSource_subset_source
  obtain ⟨ρ,hρ⟩ := exists_surfaceChart_partition c hSourceCover
  let r : s := ⟨anchor.val,hAnchor⟩
  have hRoot : (c (Sum.inl r)).center.val 0 = 0 :=
    (c₀ r).center_on_model_boundary (hc (Sum.inl r)) (hChart r ▸ mem_chart_source H anchor.val)
      (hCenter r) anchor.property
  refine ⟨s,sB,c,hc,hOrient,hCover,⟨Sum.inl r,hRoot⟩,⟨ρ,hρ⟩,?_,fun j => (hChartB j).1,?_,?_⟩
  · intro i q hq
    let y : H := ⟨q,hq.2.le⟩
    have hTarget : q ∈ (c i).coordinates.target := by
      rw [OpenPartialHomeomorph.extend_target']
      exact ⟨y,(c i).closedBall_subset_target (Metric.ball_subset_closedBall hq.1),rfl⟩
    have hInterior : q ∈ interior (c i).coordinates.target := by
      rw [coordinates,OpenPartialHomeomorph.extend_target'] at hTarget
      obtain ⟨z,hz,rfl⟩ := hTarget
      apply (c i).chart.mem_interior_extend_target hz
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      exact hq.2
    rw [← fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hInterior)]
    exact hRead i q hTarget
  · intro x
    exact mem_iUnion.mp (hBoundary x.property)
  · intro j x _ hx
    have hTarget : extChartAt HS j.val.val x.val ∈ (extChartAt HS j.val.val).target :=
      (extChartAt HS j.val.val).map_source (by simpa only [extChartAt_source] using hx)
    exact preferredSurface_sign_eq_one_of_developing_detWithin l hl k j.val.val x.val hx
      (hko x.val) (extChartAt_target_subset_range j.val.val)
      (uniqueDiffOn_extChartAt_target j.val.val _ hTarget) (hPreferred j.val.val _ hTarget)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_measuredPreferredAtlas_of_developing
