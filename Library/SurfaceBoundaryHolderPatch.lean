import SurfaceFlatWeakDirichletJet
import SurfaceDirichletLocalAssembly
import ClosedJetOneSidedReadings

noncomputable section
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function MeasureTheory TopologicalSpace Matrix TauCeti TauCeti.PDE
open scoped NNReal ENNReal Manifold ContDiff BigOperators Distributions Gradient InnerProductSpace
namespace PLaplaceGenus.DirichletHolder
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup
variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0}
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem oneLT : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem twoFinite : (2 : ℝ≥0∞) ≠ ⊤ := by simp
local notation "a" => toSobolevChartFamily c hc horient
local notation "U" => SobolevChartFamily.compatibleSubmodule (p := 2) a twoFinite
local notation "T" => surfaceBoundaryTraceL c hc horient oneLT twoFinite
local notation "E" => ChartPlane

omit [Fintype ι] in
/-- A boundary-centered half-ball jet gives a surface-local Hölder patch
on the inverse image of its Euclidean ball. -/
theorem nonempty_surfaceLocalHolderPatch_of_flatJet
    (u : U) (j : ι) (x : M) (hx : x ∈ (c j).source) {r : ℝ} (hr : 0 < r)
    (hq : ((c j).chart x).val 0 = 0)
    (J : dirichletGraph (F := ℝ) α (shiftedFlatHalfBallCore 0 ((c j).chart x).val r)
      (shiftedFlatHalfBallOpen 0 ((c j).chart x).val r)
      {y | (y : E) ∈ ball ((c j).chart x).val r ∧ (y : E) 0 = 0})
    (hJ : domainRead (shiftedFlatHalfBallCore 0 ((c j).chart x).val r) J.val.1
      =ᵐ[volume.restrict (shiftedFlatHalfBallOpen 0 ((c j).chart x).val r)] (W1p.value (u.val j) : E → ℝ)) :
    Nonempty (SurfaceLocalHolderPatch (α := α) c hc horient u x) := by
  let q : E := ((c j).chart x).val
  let S := shiftedFlatHalfBallCore 0 q r
  let O := shiftedFlatHalfBallOpen 0 q r
  let W := (c j).source ∩ (c j).coordinates ⁻¹' ball q r
  have hcoord : ContinuousOn (c j).coordinates (c j).source :=
    (c j).chart.continuousOn_extend.mono fun _ hy => by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c j).source_subset hy
  have hW : IsOpen W := hcoord.isOpen_inter_preimage (c j).isOpen_source isOpen_ball
  have hxW : x ∈ W := ⟨hx, by change q ∈ ball q r; exact mem_ball_self hr⟩
  have hWc : W ⊆ (c j).source := inter_subset_left
  have hmap : MapsTo (c j).coordinates W S := fun y hy => by
    refine ⟨ball_subset_closedBall hy.2, ?_⟩
    change 0 ≤ ((c j).chart y).val 0
    exact ((c j).chart y).property
  have hO : IsOpen O := isOpen_shiftedFlatHalfBallOpen 0 q r
  have hOcv : Convex ℝ O := (convex_ball _ _).inter
    (convex_halfSpace_gt (flatCoordinateL 0).toLinearMap.isLinear 0)
  have hScl : S = closure O := (closure_shiftedFlatHalfBallOpen hq hr).symm
  have hScv : Convex ℝ S := hScl ▸ hOcv.closure
  have hSc : IsCompact S := (isCompact_closedBall q r).of_isClosed_subset
    (hScl ▸ isClosed_closure) inter_subset_left
  have hO' : O.Nonempty := by
    have hqL := (𝓡∂ 2).range_subset_closure_interior
      (mem_range_self ((c j).chart x))
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at hqL
    exact mem_closure_iff.1 hqL _ isOpen_ball (mem_ball_self hr)
  have hUi : (interior S).Nonempty :=
    hO'.mono (interior_maximal (shiftedFlatHalfBallOpen_subset_core 0 q r) hO)
  have hUd : UniqueDiffOn ℝ S := uniqueDiffOn_convex hScv hUi
  have hPatch : surfaceInteriorCoordinatePatch c j W ⊆ O := by
    rintro _ ⟨y, ⟨hyW, hyI⟩, rfl⟩
    refine ⟨hyW.2, ?_⟩
    have hy : (c j).coordinates y ∈ ((c j).domain : Set E) := by
      rw [← (c j).coordinates_image_source_interior (hc j)]
      exact ⟨y, ⟨hWc hyW, hyI⟩, rfl⟩
    exact hy.2
  obtain ⟨h2, hh⟩ := dirichletGraph_contDiffOn_two_and_holderWithin hOcv hScl hUd J
  exact ⟨⟨j, W, hW, hxW, hWc, S, hSc, hScv, hUd, hmap, domainRead S J.val.1,
    h2, hh, ae_restrict_of_ae_restrict_of_subset hPatch hJ.symm⟩⟩

/-- The actual surface weak equation gives a local Hölder patch at a physical boundary point. -/
theorem nonempty_surfaceLocalHolderPatch_of_flatBoundary
    (hα : 0 < α) (hα₁ : α < 1)
    (reference : SurfaceMetricInCharts c) (C : SurfaceConductivityDensity c)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (F : SurfaceHolder c α) (u : U)
    (hu : ∀ w : (T).ker,
      surfaceDensityFlux hc horient C ρ u.val (w : U).val =
        -(∑ i, ∫ x, chartReferenceForcing reference ρ F i x *
          W1p.value ((w : U).val i) x ∂(a).chartMeasure i))
    (htrace : T u = 0)
    (j : ι) (x : M) (hx : x ∈ (c j).innerSource)
    (hxB : x ∈ (𝓡∂ 2).boundary M)
    (hC : ∀ k l, ContDiffOn ℝ 3 (fun q => C.coeff j q k l) (c j).coordinateClosure)
    (hF : ContDiffOn ℝ 2 (fun y => -(Real.sqrt (reference.coeff j y).det *
      domainRead (c j).coordinateClosure (F.val j) y)) (c j).coordinateClosure) :
    Nonempty (SurfaceLocalHolderPatch (α := α) c hc horient u x) := by
  obtain ⟨r, hr, _, J, hJ⟩ :=
    surfaceDensityPoisson_chart_flatBoundary_dirichletJet_of_zeroTrace hc horient hα hα₁
      reference C hcover ρ hρ F u hu htrace j x hx hxB hC hF
  exact nonempty_surfaceLocalHolderPatch_of_flatJet (c := c) hc horient u j x
    ((c j).innerSource_subset_source hx) hr
    ((surfaceBoundaryPoint_iff_chart_zero (hc j) ((c j).mem_innerSource_iff.mp hx).1).1 hxB)
    J hJ

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.nonempty_surfaceLocalHolderPatch_of_flatJet
#print axioms PLaplaceGenus.DirichletHolder.nonempty_surfaceLocalHolderPatch_of_flatBoundary
