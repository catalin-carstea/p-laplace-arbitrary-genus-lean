import Mathlib.Geometry.Manifold.ContMDiff.Basic

noncomputable section

open Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceExtension

variable {E F H K X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace K Y]

/-- A smooth germ mapping its base point into an open set has a lift to
the open subtype on a neighborhood of that point. -/
theorem exists_openLift {g : X → Y} {x : X} {U : Opens Y}
    (hg : ContMDiffAt I J ∞ g x) (hU : g x ∈ U) :
    ∃ G : X → U, ContMDiffAt I J ∞ G x ∧ Subtype.val ∘ G =ᶠ[𝓝 x] g := by
  classical
  let G (z : X) : U := if h : g z ∈ U then ⟨g z, h⟩ else ⟨g x, hU⟩
  have hG : Subtype.val ∘ G =ᶠ[𝓝 x] g := by
    filter_upwards [hg.continuousAt.eventually (U.isOpen.mem_nhds hU)] with z hz
    have hz' : g z ∈ U := hz
    simp [G, hz']
  exact ⟨G, (ContMDiffAt.subtypeVal_comp_iff U G x).1
    (hg.congr_of_eventuallyEq hG), hG⟩

end PLaplaceGenus.SurfaceExtension
