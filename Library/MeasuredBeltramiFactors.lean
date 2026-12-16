import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

open Set Function Complex
open scoped ComplexConjugate

noncomputable section

namespace PLaplaceGenus

/-- Split a bounded differential residual into measurable principal
and lower-order coefficients, allowing either input to vanish. -/
theorem exists_measurable_beltrami_factors_of_measurable_inequality
    {E : Type*} [MeasurableSpace E] {Ω : Set E} {F G H : E → ℂ}
    (hFm : Measurable F) (hGm : Measurable G) (hHm : Measurable H)
    {k d : ℝ} (hk : 0 ≤ k) (hd : 0 ≤ d)
    (hI : ∀ x ∈ Ω, ‖H x‖ ≤ k * ‖G x‖ + d * ‖F x‖) :
    ∃ μ α : E → ℂ, Measurable μ ∧ Measurable α ∧
      ∀ x ∈ Ω, ‖μ x‖ ≤ k ∧ ‖α x‖ ≤ d ∧ H x = μ x * G x + α x * F x := by
  let R := fun x => k * ‖G x‖ + d * ‖F x‖
  let coef := fun (w : ℝ) (P : E → ℂ) x => ((w * ‖P x‖ / R x : ℝ) : ℂ) * H x / P x
  have hRm : Measurable R :=
    (measurable_const.mul hGm.norm).add (measurable_const.mul hFm.norm)
  have hcoefm (w : ℝ) (P : E → ℂ) (hP : Measurable P) : Measurable (coef w P) :=
    ((Complex.continuous_ofReal.measurable.comp ((measurable_const.mul hP.norm).div hRm)).mul hHm).div hP
  refine ⟨coef k G, coef d F, hcoefm k G hGm, hcoefm d F hFm, ?_⟩
  intro x hx
  have hRx : 0 ≤ R x := add_nonneg (mul_nonneg hk (norm_nonneg _)) (mul_nonneg hd (norm_nonneg _))
  have hHxR : ‖H x‖ ≤ R x := hI x hx
  by_cases hR : R x = 0
  · have hzero : H x = 0 := norm_le_zero_iff.mp (hR ▸ hHxR)
    simp [coef, hR, hzero, hk, hd]
  have hRp : 0 < R x := lt_of_le_of_ne hRx (Ne.symm hR)
  have hbound (w : ℝ) (hw : 0 ≤ w) (P : E → ℂ) : ‖coef w P x‖ ≤ w := by
    by_cases hP : P x = 0
    · simp [coef, hP, hw]
    have hPp : 0 < ‖P x‖ := norm_pos_iff.mpr hP
    rw [show coef w P x = ((w * ‖P x‖ / R x : ℝ) : ℂ) * H x / P x from rfl,
      norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (mul_nonneg hw hPp.le) hRp.le)]
    apply (div_le_iff₀ hPp).2
    calc
      w * ‖P x‖ / R x * ‖H x‖ ≤ w * ‖P x‖ / R x * R x :=
        mul_le_mul_of_nonneg_left hHxR (div_nonneg (mul_nonneg hw hPp.le) hRp.le)
      _ = w * ‖P x‖ := div_mul_cancel₀ _ hR
  have hread (w : ℝ) (P : E → ℂ) :
      coef w P x * P x = ((w * ‖P x‖ / R x : ℝ) : ℂ) * H x := by
    by_cases hP : P x = 0
    · simp [hP]
    exact div_mul_cancel₀ _ hP
  refine ⟨hbound k hk G, hbound d hd F, ?_⟩
  rw [hread, hread, ← add_mul, ← Complex.ofReal_add, ← add_div]
  change H x = ((R x / R x : ℝ) : ℂ) * H x
  rw [div_self hR, Complex.ofReal_one, one_mul]

/-- Continuous readings on an open domain give the measurable
decomposition without requirements on their extension off the domain. -/
theorem exists_measurable_beltrami_factors_of_differential_inequality
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {f Z L : E → ℂ}
    (hf : ContinuousOn f Ω) (hZ : ContinuousOn Z Ω) (hL : ContinuousOn L Ω)
    {k d : ℝ} (hk : 0 ≤ k) (hd : 0 ≤ d)
    (hI : ∀ x ∈ Ω, ‖L x‖ ≤ k * ‖Z x‖ + d * ‖f x‖) :
    ∃ μ α : E → ℂ, Measurable μ ∧ Measurable α ∧
      ∀ x ∈ Ω, ‖μ x‖ ≤ k ∧ ‖α x‖ ≤ d ∧ L x = μ x * Z x + α x * f x := by
  classical
  let F := Ω.indicator f
  let G := Ω.indicator Z
  let H := Ω.indicator L
  have hm (g : E → ℂ) (hg : ContinuousOn g Ω) : Measurable (Ω.indicator g) :=
    hg.measurable_piecewise continuous_zero.continuousOn hΩ.measurableSet
  obtain ⟨μ, α, hμ, hα, hEq⟩ := exists_measurable_beltrami_factors_of_measurable_inequality
    (Ω := Ω) (hm f hf) (hm Z hZ) (hm L hL) hk hd (fun x hx => by
      simpa only [indicator_of_mem hx] using hI x hx)
  refine ⟨μ, α, hμ, hα, fun x hx => ?_⟩
  simpa only [indicator_of_mem hx] using hEq x hx

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_measurable_beltrami_factors_of_differential_inequality

#print axioms PLaplaceGenus.exists_measurable_beltrami_factors_of_measurable_inequality
