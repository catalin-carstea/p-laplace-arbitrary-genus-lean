import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Sets.Opens

open Set TopologicalSpace

namespace PLaplaceGenus.Wolff

/-- Pull back the open placement and closed physical support of one
forcing patch to a target read window. The closed set here only models
the support within that window. -/
theorem exists_forcingPatch_overlap_and_support
    {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    (U : Opens E) {f : E → M} (hf : ContinuousOn f U)
    {W K₀ : Set M} (hW : IsOpen W) (hK₀ : IsClosed K₀) (hKW : K₀ ⊆ W) :
    ∃ (V : Opens E) (K : Set E),
      V ≤ U ∧ IsClosed K ∧
      (∀ x ∈ U, x ∈ V ↔ f x ∈ W) ∧
      (U : Set E) ∩ K ⊆ V ∧
      ∀ x ∈ U, x ∈ K ↔ f x ∈ K₀ := by
  let V : Opens E := ⟨(U : Set E) ∩ f ⁻¹' W, hf.isOpen_inter_preimage U.isOpen hW⟩
  let K : Set E := ((U : Set E) ∩ f ⁻¹' K₀ᶜ)ᶜ
  have hK : IsClosed K := (hf.isOpen_inter_preimage U.isOpen hK₀.isOpen_compl).isClosed_compl
  have hVK (x : E) (hx : x ∈ U) : x ∈ K ↔ f x ∈ K₀ := by
    classical
    change ¬(x ∈ U ∧ ¬f x ∈ K₀) ↔ f x ∈ K₀
    simp only [hx, true_and, not_not]
  refine ⟨V, K, inter_subset_left, hK, fun x hx => ⟨fun hv => hv.2, fun hw => ⟨hx, hw⟩⟩,
    ?_, hVK⟩
  intro x hx
  exact ⟨hx.1, hKW ((hVK x hx.1).mp hx.2)⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_forcingPatch_overlap_and_support
