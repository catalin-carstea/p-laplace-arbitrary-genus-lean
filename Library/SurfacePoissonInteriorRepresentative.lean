import SurfaceLocalRepresentative
import SurfacePoissonChartSmooth

noncomputable section

set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 160000

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem twoFinite : (2 : ℝ≥0∞) ≠ ⊤ := by simp

local notation "a" => toSobolevChartFamily c hc horient
local notation "U" => SobolevChartFamily.compatibleSubmodule (p := 2) a twoFinite
local notation "E" => ChartPlane

/-- Smooth local Sobolev representatives glue to a single smooth
interior function on the surface. -/
theorem exists_surfaceSmoothInterior_of_chartRepresentatives
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (u : U) (v : ι → E → ℝ)
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i) (c i).domain)
    (hvalue : ∀ i, (W1p.value (u.val i) : E → ℝ) =ᵐ[volume.restrict (c i).domain] v i) :
    ∃ f : M → ℝ, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f ((𝓡∂ 2).interior M) ∧
      ∀ i q, q ∈ (c i).domain → f ((c i).coordinates.symm q) = v i q := by
  classical
  let W (i : ι) := (c i).source ∩ ((𝓡∂ 2).interior M)
  let g (i : ι) := v i ∘ (c i).coordinates
  have hopen : IsOpen ((𝓡∂ 2).interior M) := (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)
  have hW (i : ι) : IsOpen (W i) := (c i).isOpen_source.inter hopen
  have hdom (i : ι) : (c i).coordinates '' W i = (c i).domain :=
    (c i).coordinates_image_source_interior (hc i)
  have hg (i : ι) (x : M) (hx : x ∈ W i) :
      ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (g i) x := by
    have hq : (c i).coordinates x ∈ (c i).domain := by
      change (c i).coordinates x ∈ ((c i).domain : Set E)
      rw [← hdom i]
      exact mem_image_of_mem _ hx
    have hlocal := (hv i _ hq).contDiffAt ((c i).domain.isOpen.mem_nhds hq)
    exact hlocal.contMDiffAt.comp x ((c i).chart.contMDiffAt_extend
      (IsManifold.subset_maximalAtlas (hc i)) ((c i).source_subset hx.1))
  have hva (i : ι) : (W1p.value (u.val i) : E → ℝ) =ᵐ[
      volume.restrict (surfaceInteriorCoordinatePatch c i (W i))] g i ∘ (c i).coordinates.symm := by
    have hpatch : surfaceInteriorCoordinatePatch c i (W i) = (c i).domain := by
      simpa only [surfaceInteriorCoordinatePatch, W, inter_assoc, inter_self] using hdom i
    rw [hpatch]
    filter_upwards [hvalue i, ae_restrict_mem (c i).domain.isOpen.measurableSet] with q hq hqd
    have ht := (c i).coordinateClosure_subset_extendedTarget
      ((c i).domain_subset_coordinateClosure (hc i) hqd)
    simp only [Function.comp_apply, g, (c i).coordinates.right_inv ht]
    exact hq
  have hagree := localRepresentatives_eq_on_interior c hc horient twoFinite u id W g hW
    (fun _ => inter_subset_left) (fun i x hx => (hg i x hx).continuousAt.continuousWithinAt) hva
  have hselection (x : ((𝓡∂ 2).interior M)) : ∃ i, x.val ∈ W i := by
    have hx : x.val ∈ ⋃ i, (c i).innerSource := by rw [hcover]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨i, (c i).innerSource_subset_source hi, x.property⟩
  let f (x : M) := if hx : x ∈ ((𝓡∂ 2).interior M) then g (Classical.choose (hselection ⟨x,hx⟩)) x else 0
  have hf (i : ι) : EqOn f (g i) (W i) := by
    intro x hx
    rw [show f x = g (Classical.choose (hselection ⟨x,hx.2⟩)) x by
      simp only [f, dite_eq_left hx.2]]
    exact hagree _ i x (Classical.choose_spec (hselection ⟨x,hx.2⟩)) hx hx.2
  refine ⟨f, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hselection ⟨x,hx⟩
    refine ((hg i x hi).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(hW i).mem_nhds hi] with y hy
    exact hf i hy
  · intro i q hq
    obtain ⟨x, hx, rfl⟩ := show q ∈ (c i).coordinates '' W i from (hdom i).symm ▸ hq
    have hs : x ∈ (c i).coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hx.1
    rw [(c i).coordinates.left_inv hs]
    exact hf i hx

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceSmoothInterior_of_chartRepresentatives
