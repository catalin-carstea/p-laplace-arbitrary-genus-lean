import WolffFixedForcingAtlas
import WolffBufferedReferenceWindow

noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "I" => 𝓡∂ 2
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Use the regular windows of the actual smaller sublevel for
extension placement and put the closed forcing windows in fixed
compact buffers strictly inside the larger domain. -/
theorem exists_referenceForcingBuffers
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (hCover : (⋃ i, (c i).innerSource) = univ)
    (f : M → ℝ) (hf : ContMDiff I IR ∞ f) (a : ℝ)
    {D₂ : Set M} (hD₂ : IsOpen D₂) (hC₂ : IsCompact (closure D₂))
    (hI₂ : closure D₂ ⊆ (I).interior M)
    (hIn : closure {x | f x < a} ⊆ D₂)
    (hReg : ∀ x, f x = a → mfderiv I IR f x ≠ 0) :
    ∃ (Ω A V : ι → Opens E) (K₀ K₁ : ι → Set E),
      (∀ i, (A i : Set E) ⊆ (c i).domain) ∧
      (∀ i q, q ∈ A i → (q ∈ Ω i ↔ f ((c i).coordinates.symm q) < a)) ∧
      (∀ i, (c i).coordinates.symm '' (Ω i : Set E) ⊆ {x | f x < a}) ∧
      (∀ x ∈ closure {x | f x < a}, ∃ i q, q ∈ A i ∧
        (c i).coordinates.symm q = x ∧ ForcingDomainRegularAt (Ω i) q) ∧
      (∀ i, IsCompact (K₀ i) ∧ IsCompact (K₁ i) ∧
        closure (Ω i : Set E) ⊆ interior (K₀ i) ∧ K₀ i ⊆ V i ∧
        (V i : Set E) ⊆ K₁ i ∧ K₁ i ⊆ (c i).domain ∧
        (c i).coordinates.symm '' K₁ i ⊆ D₂) ∧
      {x | f x < a} = ⋃ i, (c i).coordinates.symm '' (Ω i : Set E) := by
  classical
  obtain ⟨Ω,A,K,hK,hΩ,hΩA,hReg'⟩ :=
    exists_fixedForcingWindows c hc hCover f hf a hD₂ hC₂ hI₂ hIn hReg
  have hΩD (i : ι) : (c i).coordinates.symm '' (Ω i : Set E) ⊆ {x | f x < a} := by
    rintro _ ⟨q,hq,rfl⟩
    exact (hΩ i q (hΩA i hq)).mp hq
  choose V K₀ K₁ hV using fun i =>
    exists_buffered_referenceWindow (c i) (hc i) (hK i).1
      (fun q hq => (hK i).2.1 (hΩA i hq)) (hK i).2.2.1 hD₂ hIn (hΩD i)
  refine ⟨Ω,A,V,K₀,K₁,fun i => (hK i).2.1.trans (hK i).2.2.1,
    hΩ,hΩD,hReg',hV,?_⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i,q,hq,hqx,_⟩ := hReg' x (subset_closure hx)
    exact mem_iUnion.mpr ⟨i,q,(hΩ i q hq).mpr (hqx.symm ▸ hx),hqx⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact hΩD i hi

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_referenceForcingBuffers
