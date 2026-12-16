import Proof.PeriodAmplitude
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace PLaplaceGenus

variable {K ι : Type*} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- A positive amplitude on a single aligned arc gives any prescribed
increment along its ray and leaves the other periods unchanged. -/
theorem exists_period_ray_adjustment [DecidableEq ι]
    (μ : ι → Measure K) [∀ i, IsFiniteMeasure (μ i)] (D : ι → C(K, ℂ))
    (i : ι) (ρ d : C(K, ℝ)) (ζ : ℂ) (hρ : ∀ x, 0 ≤ ρ x) (hd : ∀ x, 0 ≤ d x)
    {x₀ : K} (hx : x₀ ∈ (μ i).support) (hρx : 0 < ρ x₀) (hdx : 0 < d x₀)
    (hAlign : ∀ x, ρ x ≠ 0 → D i x = (d x : ℂ) * ζ)
    (hsep : ∀ j, j ≠ i → ∀ᵐ x ∂μ j, ρ x = 0) (b : ℝ) (hb : 0 ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ j,
      (∫ x, ((Real.exp (t * ρ x) - 1 : ℝ) : ℂ) * D j x ∂μ j) =
        if j = i then (b : ℂ) * ζ else 0 := by
  obtain ⟨t,ht,hint⟩ := exists_period_amplitude ρ d hρ hd hx hρx hdx b hb
  refine ⟨t,ht,fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    have he (x : K) : ((Real.exp (t * ρ x) - 1 : ℝ) : ℂ) * D i x =
        (((Real.exp (t * ρ x) - 1) * d x : ℝ) : ℂ) * ζ := by
      by_cases h : ρ x = 0
      · simp [h]
      · rw [hAlign x h, Complex.ofReal_mul, mul_assoc]
    simp_rw [he]
    rw [integral_mul_const, integral_complex_ofReal, hint]
    simp
  · have hae : (fun x => ((Real.exp (t * ρ x) - 1 : ℝ) : ℂ) * D j x) =ᵐ[μ j] 0 := by
      filter_upwards [hsep j hj] with x hx'
      simp [hx']
    simpa [hj] using integral_congr_ae hae

/-- Independent supported amplitudes contribute additively to each period. -/
theorem integral_exp_sum_sub_one_of_pairwise_support
    [Fintype ι] (μ : Measure K) [IsFiniteMeasure μ] (D : C(K, ℂ))
    (r : ι → C(K, ℝ))
    (hs : ∀ x, Pairwise (fun i j => r i x = 0 ∨ r j x = 0)) :
    (∫ x, ((Real.exp (∑ i, r i x) - 1 : ℝ) : ℂ) * D x ∂μ) =
      ∑ i, ∫ x, ((Real.exp (r i x) - 1 : ℝ) : ℂ) * D x ∂μ := by
  classical
  have hexp (x : K) : (Real.exp (∑ i, r i x) - 1) =
      ∑ i, (Real.exp (r i x) - 1) := by
    by_cases hx : ∃ i, r i x ≠ 0
    · obtain ⟨i,hi⟩ := hx
      rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
      · intro j _ hj
        simp [(hs x hj).resolve_right hi]
      · simp
      · intro j _ hj
        exact (hs x hj).resolve_right hi
      · simp
    · have hzero (i : ι) : r i x = 0 := not_ne_iff.mp (fun h => hx ⟨i,h⟩)
      simp [hzero]
  simp_rw [hexp, Complex.ofReal_sum, Finset.sum_mul]
  rw [integral_finsetSum]
  intro i _
  have hc : Continuous (fun x : K => ((Real.exp (r i x) - 1 : ℝ) : ℂ) * D x) :=
    (Complex.continuous_ofReal.comp ((Real.continuous_exp.comp (r i).continuous).sub
      continuous_const)).mul D.continuous
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_period_ray_adjustment
#print axioms PLaplaceGenus.integral_exp_sum_sub_one_of_pairwise_support
