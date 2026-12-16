import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

noncomputable section

open Filter Set Manifold
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus

variable {E F H J M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace J]
  {I : ModelWithCorners ℝ E H} {K : ModelWithCorners ℝ F J}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace J N]
  {k : ℕ∞ω} {f g : M → N} {x : M}

/-- The local diffeomorphism property depends only on the germ of the map. -/
theorem isLocalDiffeomorphAt_congr_germ (hf : IsLocalDiffeomorphAt I K k f x)
    (hg : g =ᶠ[𝓝 x] f) : IsLocalDiffeomorphAt I K k g x := by
  obtain ⟨e, hx, he⟩ := hf
  obtain ⟨U, hUeq, hU, hxU⟩ := mem_nhds_iff.mp hg
  let e₀ := e.toOpenPartialHomeomorph.restr U
  have hs : e₀.source = e.source ∩ U := e.toOpenPartialHomeomorph.restr_source' U hU
  have ht : e₀.target ⊆ e.target := by
    intro y hy
    have := e₀.map_target hy
    rw [hs] at this
    have heq : e (e₀.symm y) = y := e₀.right_inv hy
    rw [← heq]
    exact e.map_source this.1
  let e' : PartialDiffeomorph I K M N k :=
    { toPartialEquiv := e₀.toPartialEquiv
      open_source := e₀.open_source
      open_target := e₀.open_target
      contMDiffOn_toFun := e.contMDiffOn.mono (by rw [hs]; exact inter_subset_left)
      contMDiffOn_invFun := e.contMDiffOn_invFun.mono ht }
  refine ⟨e', ?_, ?_⟩
  · change x ∈ e₀.source
    rw [hs]
    exact ⟨hx, hxU⟩
  · intro y hy
    change y ∈ e₀.source at hy
    rw [hs] at hy
    exact (hUeq hy.2).trans (he hy.1)

end PLaplaceGenus

#print axioms PLaplaceGenus.isLocalDiffeomorphAt_congr_germ
