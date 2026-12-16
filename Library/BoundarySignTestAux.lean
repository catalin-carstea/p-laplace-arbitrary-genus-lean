import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Auxiliary lemmas for the one-sided boundary oscillation lemma
-/

namespace PLaplaceGenus

open Set Filter Topology MeasureTheory Complex

/-- The `x`-partial derivative read off as a derivative along a horizontal line. -/
theorem bst_fderiv_fst {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ f p (1, 0) = deriv (fun x => f (x, p.2)) p.1 := by
  have hl : HasDerivAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact ((hf.hasFDerivAt.comp_hasDerivAt (l := f) (f := fun x : ℝ => (x, p.2)) p.1 hl).deriv).symm

/-- The `y`-partial derivative read off as a derivative along a vertical line. -/
theorem bst_fderiv_snd {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ f p (0, 1) = deriv (fun y => f (p.1, y)) p.2 := by
  have hl : HasDerivAt (fun y : ℝ => (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact ((hf.hasFDerivAt.comp_hasDerivAt (l := f) (f := fun y : ℝ => (p.1, y)) p.2 hl).deriv).symm

/-- Uniform bound `(1 + s) e^{-γ s} ≤ 1/γ` for `0 < γ ≤ 1`, `s ≥ 0`. -/
theorem bst_one_add_mul_exp_le {γ s : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    (1 + s) * Real.exp (-(γ * s)) ≤ 1 / γ := by
  have h1 : γ * (1 + s) ≤ Real.exp (γ * s) := by
    have := Real.add_one_le_exp (γ * s)
    nlinarith
  rw [Real.exp_neg, le_div_iff₀ hγ]
  have hpos := Real.exp_pos (γ * s)
  calc (1 + s) * (Real.exp (γ * s))⁻¹ * γ = (γ * (1 + s)) * (Real.exp (γ * s))⁻¹ := by ring
    _ ≤ Real.exp (γ * s) * (Real.exp (γ * s))⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hpos.ne'

/-- The vertical decay integral tends to zero. -/
theorem bst_decay_tendsto {γ η : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    Tendsto (fun t : ℝ => ∫ y in Icc 0 η, (1 + t * y) * Real.exp (-(γ * (t * y))))
      atTop (𝓝 0) := by
  simp only [integral_Icc_eq_integral_Ioc]
  have h0 : (∫ _ in Ioc 0 η, (0 : ℝ)) = 0 := by simp
  rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _ in Ioc 0 η, (0 : ℝ)) by rw [h0]]
  refine tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ))
    (μ := volume.restrict (Ioc 0 η))
    (F := fun t y => (1 + t * y) * Real.exp (-(γ * (t * y)))) (f := fun _ => (0 : ℝ))
    (fun _ => 1 / γ) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t => (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards [eventually_ge_atTop 0] with t ht
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun y hy => ?_)
    have hty : 0 ≤ t * y := mul_nonneg ht hy.1.le
    rw [Real.norm_of_nonneg (by positivity)]
    exact bst_one_add_mul_exp_le (s := t * y) hγ hγ1
  · exact integrableOn_const (by simp)
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun y hy => ?_)
    have hs : Tendsto (fun t : ℝ => γ * y * t) atTop atTop :=
      tendsto_id.const_mul_atTop (by have := hy.1; positivity)
    have hlim : Tendsto (fun s : ℝ => Real.exp (-s) + γ⁻¹ * (s ^ 1 * Real.exp (-s))) atTop
        (𝓝 (0 + γ⁻¹ * 0)) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.add
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul _)
    simp only [mul_zero, add_zero] at hlim
    refine (hlim.comp hs).congr fun t => ?_
    simp only [Function.comp, pow_one]
    field_simp

/-- Pointwise bound for the divergence integrand of the oscillating test form. -/
theorem bst_pointwise_bound {E D1 β μ μ0 φd : ℂ} {χ χd θd t y e C r Mμ L Mθ Mφ : ℝ}
    (hE : ‖E‖ ≤ e) (hχ : |χ| ≤ r ^ 2) (hχd : |χd| ≤ 2 * r) (hD1 : ‖D1‖ ≤ C) (hβ : ‖β‖ ≤ C)
    (hμ : ‖μ‖ ≤ Mμ) (hμμ : ‖μ - μ0‖ ≤ L * y) (hθ : |θd| ≤ Mθ) (hφ : ‖φd‖ ≤ Mφ)
    (ht : 0 ≤ t) (hy : 0 ≤ y) (hC : 0 ≤ C) (hr : 0 ≤ r) (hL : 0 ≤ L) (hMθ : 0 ≤ Mθ)
    (hMφ : 0 ≤ Mφ) :
    ‖(χ : ℂ) * E * D1 + β * (μ * ((χd : ℂ) * E + (χ : ℂ) * E * (-I * t * (θd + y * φd)))
        - (χ : ℂ) * E * (-I * t * (μ0 * θd)))‖
      ≤ (r ^ 2 * C + C * (Mμ * (2 * r)) + C * (r ^ 2 * (L * Mθ + Mμ * Mφ))) * (1 + t * y) * e := by
  have he : 0 ≤ e := (norm_nonneg _).trans hE
  have hMμ : 0 ≤ Mμ := (norm_nonneg _).trans hμ
  have key : (χ : ℂ) * E * D1 + β * (μ * ((χd : ℂ) * E + (χ : ℂ) * E * (-I * t * (θd + y * φd)))
        - (χ : ℂ) * E * (-I * t * (μ0 * θd))) =
      (χ : ℂ) * E * D1 + β * E * (μ * χd + (χ : ℂ) * (-I * t) *
        ((μ - μ0) * θd + y * μ * φd)) := by ring
  rw [key]
  have hIt : ‖-I * (t : ℂ)‖ = t := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  have h1 : ‖(χ : ℂ) * E * D1‖ ≤ r ^ 2 * e * C := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
  have h2 : ‖(μ - μ0) * θd + y * μ * φd‖ ≤ L * y * Mθ + y * (Mμ * Mφ) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hy, mul_assoc]
    gcongr
  have h3 : ‖μ * χd + (χ : ℂ) * (-I * t) * ((μ - μ0) * θd + y * μ * φd)‖ ≤
      Mμ * (2 * r) + r ^ 2 * t * (L * y * Mθ + y * (Mμ * Mφ)) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, hIt, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr
  have h4 : ‖β * E * (μ * χd + (χ : ℂ) * (-I * t) * ((μ - μ0) * θd + y * μ * φd))‖ ≤
      C * e * (Mμ * (2 * r) + r ^ 2 * t * (L * y * Mθ + y * (Mμ * Mφ))) := by
    rw [norm_mul, norm_mul]
    gcongr
  refine (norm_add_le _ _).trans ((add_le_add h1 h4).trans ?_)
  have : 0 ≤ e * (t * y) * (r ^ 2 * C + C * (Mμ * (2 * r))) := by positivity
  have : 0 ≤ C * (r ^ 2 * (L * Mθ + Mμ * Mφ)) * e := by positivity
  nlinarith

end PLaplaceGenus

#print axioms PLaplaceGenus.bst_decay_tendsto
#print axioms PLaplaceGenus.bst_pointwise_bound
