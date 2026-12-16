import WolffRoughFluxPiolaTest
import TauCeti.Analysis.Sobolev.Leibniz

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal ContDiff BigOperators Distributions

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The weak flux pairing, with the positive-coordinate-divergence sign
convention. -/
def wolffFluxTestIntegrand {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) (F : E → E) (x : E) : ℝ :=
  ∑ i, lineDeriv ℝ (φ : E → ℝ) x (chartAxis i) * F x i

/-- A physical flux and its weak divergence density, tested in the same
Euclidean adapted chart. -/
structure WolffTestedFluxDivergence (Ω : Opens E) (F : E → E) (D : E → ℝ) : Prop where
  locallyIntegrable_component : ∀ i, LocallyIntegrableOn (fun x => F x i) Ω volume
  locallyIntegrable_density : LocallyIntegrableOn D Ω volume
  test : ∀ φ : 𝓓(Ω, ℝ), (∫ x in (Ω : Set E), wolffFluxTestIntegrand φ F x) =
    -(∫ x in (Ω : Set E), (φ : E → ℝ) x * D x)

private theorem WolffTestedFluxDivergence.integrable_test
    {Ω : Opens E} {F : E → E} {D : E → ℝ}
    (hF : WolffTestedFluxDivergence Ω F D) (φ : 𝓓(Ω, ℝ)) :
    Integrable (wolffFluxTestIntegrand φ F) ((volume : Measure E).restrict Ω) := by
  unfold wolffFluxTestIntegrand
  apply integrable_finsetSum
  intro i _
  exact ((integrable_lineDeriv_smul_of_locallyIntegrableOn
    (hF.locallyIntegrable_component i) φ (chartAxis i)).restrict)

private theorem WolffTestedFluxDivergence.integrable_density
    {Ω : Opens E} {F : E → E} {D : E → ℝ}
    (hF : WolffTestedFluxDivergence Ω F D) (φ : 𝓓(Ω, ℝ)) :
    Integrable (fun x => (φ : E → ℝ) x * D x) ((volume : Measure E).restrict Ω) :=
  (TestFunction.integrable_smul φ hF.locallyIntegrable_density).restrict

private theorem integral_three {μ : Measure E} {f g k : E → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hk : Integrable k μ) :
    (∫ x, f x + g x + k x ∂μ) = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) + ∫ x, k x ∂μ := by
  calc
    _ = (∫ x, f x + g x ∂μ) + ∫ x, k x ∂μ := integral_add (hf.add hg) hk
    _ = _ := congrArg (· + ∫ x, k x ∂μ) (integral_add hf hg)

/-- Undo the smooth positive normalization factor in a tested correction
equation, and use the physical divergence identities of its three terms. -/
theorem physical_weak_flux_of_tested_normalized_correction
    {Ω : Opens E} (scale : E → ℝ) (hscale : ContDiffOn ℝ ∞ scale Ω) (hpos : ∀ x ∈ Ω, 0 < scale x)
    (F₀ F₁ F₂ F : E → E) (D₀ D₁ D₂ n₀ n₁ n₂ : E → ℝ)
    (hD₀ : WolffTestedFluxDivergence Ω F₀ D₀)
    (hD₁ : WolffTestedFluxDivergence Ω F₁ D₁)
    (hD₂ : WolffTestedFluxDivergence Ω F₂ D₂)
    (hF : F =ᵐ[(volume : Measure E).restrict Ω] fun x => F₀ x + F₁ x + F₂ x)
    (hn₀ : n₀ =ᵐ[(volume : Measure E).restrict Ω] fun x => scale x * D₀ x)
    (hn₁ : n₁ =ᵐ[(volume : Measure E).restrict Ω] fun x => scale x * D₁ x)
    (hn₂ : n₂ =ᵐ[(volume : Measure E).restrict Ω] fun x => scale x * D₂ x)
    (heq : ∀ ψ : 𝓓(Ω, ℝ),
      (∫ x in (Ω : Set E), (ψ : E → ℝ) x * (n₀ x + n₁ x + n₂ x)) = 0) :
    ∀ φ : 𝓓(Ω, ℝ), (∫ x in (Ω : Set E), wolffFluxTestIntegrand φ F x) = 0 := by
  intro φ
  have hInv : ContDiffOn ℝ ∞ (fun x => (scale x)⁻¹) Ω :=
    hscale.inv (fun x hx => (hpos x hx).ne')
  obtain ⟨ψ, hψ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn hInv φ
  have hsum : (∫ x in (Ω : Set E), (φ : E → ℝ) x * (D₀ x + D₁ x + D₂ x)) = 0 := by
    calc
      _ = ∫ x in (Ω : Set E), (ψ : E → ℝ) x * (n₀ x + n₁ x + n₂ x) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hn₀, hn₁, hn₂] with x hx h0 h1 h2
        rw [h0, h1, h2, hψ]
        change _ = ((scale x)⁻¹ * (φ : E → ℝ) x) *
          (scale x * D₀ x + scale x * D₁ x + scale x * D₂ x)
        rw [← mul_add, ← mul_add]
        field_simp [(hpos x hx).ne']
      _ = 0 := heq ψ
  have hT : wolffFluxTestIntegrand φ F =ᵐ[(volume : Measure E).restrict Ω]
      fun x => wolffFluxTestIntegrand φ F₀ x + wolffFluxTestIntegrand φ F₁ x +
        wolffFluxTestIntegrand φ F₂ x := by
    filter_upwards [hF] with x hx
    simp only [wolffFluxTestIntegrand, hx, WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [integral_congr_ae hT]
  rw [integral_three (hD₀.integrable_test φ) (hD₁.integrable_test φ) (hD₂.integrable_test φ),
    hD₀.test φ, hD₁.test φ, hD₂.test φ]
  simp only [mul_add] at hsum
  have hzero := (integral_three (hD₀.integrable_density φ) (hD₁.integrable_density φ)
    (hD₂.integrable_density φ)).symm.trans hsum
  linarith

#print axioms physical_weak_flux_of_tested_normalized_correction
end PLaplaceGenus.Wolff
