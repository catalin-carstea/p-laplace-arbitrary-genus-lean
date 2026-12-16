import WolffDevelopingWindowAtlas

noncomputable section

open Function MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M ι : Type*} [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M]

/-- Move the Euclidean windows of a fixed physical atlas. Its
unmodulated and modulated inverse branches cover the same open set. -/
theorem exists_remapped_fixedDomainAtlas
    (μ : Measure M) (Φ : M → E) (hΦ : Measurable Φ)
    (e g : ι → OpenPartialHomeomorph M E) (F : ι → E ≃ₜ E)
    (hRead : ∀ i, ((g i).symm : E → M) = (e i).symm ∘ (F i).symm)
    (hEq : ∀ i, EqOn (g i) Φ (g i).source)
    (hArea : ∀ i, Measure.map (g i).symm ((volume : Measure E).restrict (g i).target) =
      μ.restrict (g i).source)
    (D : Opens M) (hD : Nonempty D)
    (Ω : ι → Opens E) (hΩ : ∀ i, F i '' (Ω i : Set E) ⊆ (g i).target)
    (hCover : (D : Set M) = ⋃ i, (e i).symm '' (Ω i : Set E)) :
    ∃ (Ω' : ι → Opens E) (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω'),
      (∀ i, (Ω' i : Set E) = F i '' (Ω i : Set E)) ∧
      (∀ i, (Ω' i : Set E) ⊆ (g i).target) ∧
      ∀ i x, x ∈ Ω' i → (A.read i x : M) = (e i).symm ((F i).symm x) := by
  let Ω' (i : ι) : Opens E :=
    ⟨F i '' (Ω i : Set E),(F i).isOpenMap _ (Ω i).isOpen⟩
  have himage (i : ι) : (g i).symm '' (Ω' i : Set E) = (e i).symm '' (Ω i : Set E) := by
    change (g i).symm '' (F i '' (Ω i : Set E)) = _
    rw [image_image,hRead i]
    apply EqOn.image_eq
    intro q _
    simp only [Function.comp_apply,(F i).symm_apply_apply]
  have hCover' : (D : Set M) = ⋃ i, (g i).symm '' (Ω' i : Set E) := by
    rw [hCover]
    simp only [himage]
  obtain ⟨A,hA⟩ := exists_developingAtlas_on_window_union μ Φ hΦ g Ω' hΩ hEq hArea D hD hCover'
  exact ⟨Ω',A,fun _ => rfl,hΩ,fun i x hx => (hA i x hx).trans (congrFun (hRead i) x)⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_remapped_fixedDomainAtlas
