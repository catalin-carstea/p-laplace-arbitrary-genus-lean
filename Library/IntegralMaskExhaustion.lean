module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PLaplaceGenus

/-- Uniformly bounded integrals over increasing masks give integrability
of the whole nonnegative function once the masks retain its support. -/
public theorem integrable_of_bounded_integral_mask_exhaustion
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) (h₀ : ∀ᵐ x ∂μ, 0 ≤ f x)
    {s : ℕ → Set X} (hs : ∀ n, MeasurableSet (s n)) (hmono : Monotone s)
    (hcover : ∀ᵐ x ∂μ, f x ≠ 0 → ∃ n, x ∈ s n)
    (hInt : ∀ n, IntegrableOn f (s n) μ)
    {C : ℝ} (hbound : ∀ n, (∫ x in s n, f x ∂μ) ≤ C) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C := by
  let F (n : ℕ) := (s n).indicator f
  have hFn (n : ℕ) : Integrable (F n) μ := (integrable_indicator_iff (hs n)).mpr (hInt n)
  have hF₀ (n : ℕ) : 0 ≤ᵐ[μ] F n :=
    h₀.mono fun x hx => by
      change 0 ≤ F n x
      by_cases h : x ∈ s n <;> simp [F, h, hx]
  have hFm : ∀ᵐ x ∂μ, Monotone (fun n => F n x) := by
    filter_upwards [h₀] with x hx i j hij
    by_cases hi : x ∈ s i
    · simp [F, hi, hmono hij hi]
    · by_cases hj : x ∈ s j <;> simp [F, hi, hj, hx]
  have hFlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    filter_upwards [hcover] with x hx
    apply tendsto_const_nhds.congr'
    by_cases hzero : f x = 0
    · exact Eventually.of_forall fun n => by
        by_cases h : x ∈ s n <;> simp [F, h, hzero]
    · obtain ⟨N, hN⟩ := hx hzero
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (indicator_of_mem (hmono hn hN) f).symm
  have hLimENN := lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hFn n).aemeasurable.ennreal_ofReal)
    (hFm.mono fun _ hx _ _ hij => ENNReal.ofReal_le_ofReal (hx hij))
    (hFlim.mono fun _ hx => ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx)
  have hleENN : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C := by
    apply le_of_tendsto' hLimENN
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hFn n) (hF₀ n), integral_indicator (hs n)]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hI : Integrable f μ :=
    ⟨hf, (hasFiniteIntegral_iff_ofReal h₀).mpr (hleENN.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI, le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone hFn hI hFm hFlim)
    (fun n => ?_)⟩
  simpa only [F, integral_indicator (hs n)] using hbound n

end PLaplaceGenus

#print axioms PLaplaceGenus.integrable_of_bounded_integral_mask_exhaustion
