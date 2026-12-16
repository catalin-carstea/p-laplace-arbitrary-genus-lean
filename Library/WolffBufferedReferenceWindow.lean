import WolffLocalDevelopingArea
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section

open Function Metric Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]

/-- A compact reference forcing window stays buffered after passing
from the smaller physical subdomain to the larger one. -/
theorem exists_buffered_referenceWindow
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {Ω : Opens E} {K : Set E} (hK : IsCompact K)
    (hΩK : (Ω : Set E) ⊆ K) (hKD : K ⊆ c.domain)
    {D₁ D₂ : Set M} (hD₂ : IsOpen D₂) (hD₁₂ : closure D₁ ⊆ D₂)
    (hΩD₁ : c.coordinates.symm '' (Ω : Set E) ⊆ D₁) :
    ∃ (V : Opens E) (K₀ K₁ : Set E),
      IsCompact K₀ ∧ IsCompact K₁ ∧ closure (Ω : Set E) ⊆ interior K₀ ∧
      K₀ ⊆ V ∧ (V : Set E) ⊆ K₁ ∧ K₁ ⊆ c.domain ∧
      c.coordinates.symm '' K₁ ⊆ D₂ := by
  let B := referenceInteriorBranch c hc
  let r : E → M := c.coordinates.symm
  have hClK : closure (Ω : Set E) ⊆ K := closure_minimal hΩK hK.isClosed
  have hClC : IsCompact (closure (Ω : Set E)) := hK.of_isClosed_subset isClosed_closure hClK
  have hr : ContinuousOn r c.domain := B.continuousOn_invFun
  have hClR : MapsTo r (closure (Ω : Set E)) (closure D₁) := by
    intro x hx
    have hAt : ContinuousAt r x := hr.continuousAt (c.domain.isOpen.mem_nhds (hKD (hClK hx)))
    exact closure_mono hΩD₁ (ContinuousWithinAt.mem_closure_image hAt.continuousWithinAt hx)
  let T := (c.domain : Set E) ∩ r ⁻¹' D₂
  have hT : IsOpen T := B.isOpen_inter_preimage_symm hD₂
  have hClT : closure (Ω : Set E) ⊆ T := fun x hx =>
    ⟨hKD (hClK hx),hD₁₂ (hClR hx)⟩
  obtain ⟨δ,hδ,hThick⟩ := hClC.exists_cthickening_subset_open hT hClT
  let K₀ := cthickening (δ/2) (closure (Ω : Set E))
  let K₁ := cthickening δ (closure (Ω : Set E))
  let V : Opens E := ⟨thickening δ (closure (Ω : Set E)),isOpen_thickening⟩
  refine ⟨V,K₀,K₁,hClC.cthickening,hClC.cthickening,?_,
    cthickening_subset_thickening' hδ (half_lt_self hδ) _,
    thickening_subset_cthickening _ _,hThick.trans inter_subset_left,?_⟩
  · exact (self_subset_thickening (half_pos hδ) _).trans
      (thickening_subset_interior_cthickening _ _)
  · rintro _ ⟨x,hx,rfl⟩
    exact (hThick hx).2

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_buffered_referenceWindow
