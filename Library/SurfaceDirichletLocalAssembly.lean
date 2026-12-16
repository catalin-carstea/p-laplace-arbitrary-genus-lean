import SurfaceLocalRepresentative
import SurfaceLocalHolderJets
import SurfaceWeakDirichletJet

noncomputable section

set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

open Filter Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction NNReal ENNReal ContDiff Manifold Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0}

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem oneLT : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem twoFinite : (2 : ℝ≥0∞) ≠ ⊤ := by simp
local notation "a" => toSobolevChartFamily c hc horient
local notation "U" => SobolevChartFamily.compatibleSubmodule (p := 2) (a) twoFinite
local notation "T" => surfaceBoundaryTraceL c hc horient oneLT twoFinite
local notation "D" => SurfaceDirichletJets α c
local notation "E" => ChartPlane

/-- A local classical representative of a weak surface section. The
coordinate patch includes its physical face whenever the center is on the
boundary. The almost-everywhere comparison is on the regular interior. -/
structure SurfaceLocalHolderPatch (u : U) (x : M) where
  index : ι
  source : Set M
  isOpen_source : IsOpen source
  mem_source : x ∈ source
  source_subset : source ⊆ (c index).source
  core : Set E
  isCompact_core : IsCompact core
  convex_core : Convex ℝ core
  uniqueDiffOn_core : UniqueDiffOn ℝ core
  mapsTo_core : MapsTo (c index).coordinates source core
  value : E → ℝ
  contDiffOn_value : ContDiffOn ℝ 2 value core
  holder_second : ∃ C : ℝ≥0,
    HolderOnWith C α (fderivWithin ℝ (fderivWithin ℝ value core) core) core
  ae_value : (W1p.value (u.val index) : E → ℝ)
    =ᵐ[volume.restrict (surfaceInteriorCoordinatePatch c index source)] value

/-- Local classical representatives assemble into the actual homogeneous
Dirichlet jet for a zero-trace surface Sobolev section. -/
theorem exists_surfaceDirichletJet_of_localHolderPatches
    (hα : α ≤ 1) (hcover : (⋃ i, (c i).innerSource) = univ)
    (u : U) (hT : T u = 0)
    (patch : ∀ x, SurfaceLocalHolderPatch (α := α) c hc horient u x) :
    ∃ z : D, ∀ i, (W1p.value (u.val i) : E → ℝ) =ᵐ[(a).chartMeasure i]
      surfaceJetChartValue c z i := by
  let idx x := (patch x).index
  let W x := (patch x).source
  let S x := (patch x).core
  let v x := (patch x).value
  let g (x : M) := v x ∘ (c (idx x)).coordinates
  have hW : ∀ x, IsOpen (W x) := fun x => (patch x).isOpen_source
  have hWc : ∀ x, W x ⊆ (c (idx x)).source := fun x => (patch x).source_subset
  have hmap : ∀ x, MapsTo (c (idx x)).coordinates (W x) (S x) :=
    fun x => (patch x).mapsTo_core
  have hgC : ∀ x, ContinuousOn (g x) (W x) := by
    intro x
    have hcoord : ContinuousOn (c (idx x)).coordinates (W x) :=
      (c (idx x)).chart.continuousOn_extend.mono fun _ hy => by
        simpa only [coordinates, OpenPartialHomeomorph.extend_source] using
          (c (idx x)).source_subset (hWc x hy)
    exact (patch x).contDiffOn_value.continuousOn.comp hcoord (hmap x)
  have hg (x : M) : (W1p.value (u.val (idx x)) : E → ℝ)
      =ᵐ[volume.restrict (surfaceInteriorCoordinatePatch c (idx x) (W x))]
        g x ∘ (c (idx x)).coordinates.symm := by
    have hOpen : IsOpen (surfaceInteriorCoordinatePatch c (idx x) (W x)) :=
      surfaceInteriorCoordinatePatch_isOpen c hc (idx x) (hW x) (hWc x)
    filter_upwards [(patch x).ae_value,
      ae_restrict_mem (μ := (volume : Measure E)) hOpen.measurableSet] with q hq hDom
    rw [hq]
    obtain ⟨y, hy, rfl⟩ := hDom
    have hyS : y ∈ (c (idx x)).coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using
        (c (idx x)).source_subset (hWc x hy.1)
    change v x ((c (idx x)).coordinates y) =
      v x ((c (idx x)).coordinates ((c (idx x)).coordinates.symm ((c (idx x)).coordinates y)))
    rw [(c (idx x)).coordinates.left_inv hyS]
  have hWcover : (⋃ x, W x) = univ := by
    apply eq_univ_of_forall
    exact fun x => mem_iUnion.mpr ⟨x, (patch x).mem_source⟩
  obtain ⟨f, _, hf, hu⟩ := exists_continuous_surface_of_localRepresentatives c hc horient twoFinite
    u idx W g hW hWc hgC hg hWcover
  have hchart := exists_surfaceChartJets_of_localHolder c hc hα idx W hW hWc hWcover S
    (fun x => (patch x).isCompact_core) (fun x => (patch x).convex_core)
    (fun x => (patch x).uniqueDiffOn_core) hmap v (fun x => (patch x).contDiffOn_value)
    (fun x => (patch x).holder_second) hf
  choose J hJ using hchart
  apply exists_surfaceDirichletJet_of_weak_chartJets c hc horient hcover u hT J
  intro i
  filter_upwards [hu i, ae_restrict_mem (μ := (volume : Measure E)) (c i).domain.isOpen.measurableSet]
    with q hq hq'
  have hK := (c i).domain_subset_coordinateClosure (hc i) hq'
  rw [hq, domainRead_of_mem _ _ hK, hJ i ⟨q, hK⟩]
  rfl

#print axioms exists_surfaceDirichletJet_of_localHolderPatches

end PLaplaceGenus.DirichletHolder
