import Mathlib.Algebra.FiveLemma

noncomputable section

namespace PLaplaceGenus

variable {R : Type*} [CommRing R]
  {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*}
  [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄] [AddCommGroup A₅]
  [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄] [AddCommGroup B₅]
  [Module R A₁] [Module R A₂] [Module R A₃] [Module R A₄] [Module R A₅]
  [Module R B₁] [Module R B₂] [Module R B₃] [Module R B₄] [Module R B₅]

/-- The five lemma with a unit rescaling in the third square of the
diagram. This is the sign convention needed for the cap connecting map. -/
theorem bijective_of_exact_rows_with_unit
    (f₁ : A₁ →ₗ[R] A₂) (f₂ : A₂ →ₗ[R] A₃) (f₃ : A₃ →ₗ[R] A₄) (f₄ : A₄ →ₗ[R] A₅)
    (g₁ : B₁ →ₗ[R] B₂) (g₂ : B₂ →ₗ[R] B₃) (g₃ : B₃ →ₗ[R] B₄) (g₄ : B₄ →ₗ[R] B₅)
    (i₁ : A₁ →ₗ[R] B₁) (i₂ : A₂ →ₗ[R] B₂) (i₃ : A₃ →ₗ[R] B₃) (i₄ : A₄ →ₗ[R] B₄)
    (i₅ : A₅ →ₗ[R] B₅) (u : Rˣ)
    (hc₁ : g₁.comp i₁ = i₂.comp f₁) (hc₂ : g₂.comp i₂ = i₃.comp f₂)
    (hc₃ : (u : R) • (g₃.comp i₃) = i₄.comp f₃) (hc₄ : g₄.comp i₄ = i₅.comp f₄)
    (hf₁ : Function.Exact f₁ f₂) (hf₂ : Function.Exact f₂ f₃) (hf₃ : Function.Exact f₃ f₄)
    (hg₁ : Function.Exact g₁ g₂) (hg₂ : Function.Exact g₂ g₃) (hg₃ : Function.Exact g₃ g₄)
    (hi₁ : Function.Surjective i₁) (hi₂ : Function.Bijective i₂)
    (hi₄ : Function.Bijective i₄) (hi₅ : Function.Injective i₅) :
    Function.Bijective i₃ := by
  let g₃' := (u : R) • g₃
  have h2 : Function.Exact g₂ g₃' := by
    intro x
    change (u : R) • g₃ x = 0 ↔ x ∈ Set.range g₂
    rw [← hg₂ x, ← Units.smul_def]
    exact smul_eq_zero_iff_eq u
  have h3 : Function.Exact g₃' g₄ := by
    intro x
    constructor
    · intro hx
      have h : g₄ ((↑u⁻¹ : R) • x) = 0 := by rw [map_smul,hx,smul_zero]
      obtain ⟨y,hy⟩ := (hg₃ _).mp h
      refine ⟨y,?_⟩
      change (u : R) • g₃ y = x
      rw [hy,smul_smul,← Units.val_mul,mul_inv_cancel,Units.val_one,one_smul]
    · rintro ⟨y,rfl⟩
      change g₄ ((u : R) • g₃ y) = 0
      rw [map_smul,hg₃.apply_apply_eq_zero y,smul_zero]
  have h3sq : g₃'.comp i₃ = i₄.comp f₃ := by
    rw [show g₃'.comp i₃ = (u : R) • (g₃.comp i₃) by rfl]
    exact hc₃
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    f₁ f₂ f₃ f₄ g₁ g₂ g₃' g₄ i₁ i₂ i₃ i₄ i₅ hc₁ hc₂ h3sq hc₄
    hf₁ hf₂ hf₃ hg₁ h2 h3 hi₁ hi₂ hi₄ hi₅

end PLaplaceGenus

#print axioms PLaplaceGenus.bijective_of_exact_rows_with_unit
