import WeightedChartGradientBeltrami

open Complex

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

/-- The elliptic Wirtinger inequality controls its energy by the
signed Jacobian and the square of the zeroth-order input. -/
theorem exists_beltrami_distortion_constants {k d : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (hd : 0 ≤ d) :
    ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧
      ∀ x y r : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ r → y ≤ k * x + d * r →
        x ^ 2 + y ^ 2 ≤ C * (x ^ 2 - y ^ 2) + D * r ^ 2 := by
  let θ := (1 - k ^ 2) / 2
  have hθ : 0 < θ := by
    have h := (sq_lt_sq₀ hk zero_le_one).2 hk1
    dsimp only [θ]
    linarith
  have hθsmall : θ ≤ 1 / 2 := by dsimp only [θ]; nlinarith [sq_nonneg k]
  let K := d ^ 2 * (1 + k ^ 2 / θ)
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  refine ⟨2 / θ - 1, (2 / θ) * K, sub_pos.mpr ((lt_div_iff₀ hθ).2 (by linarith)),
    mul_nonneg (by positivity) hK, ?_⟩
  intro x y r hx hy hr hI
  have hP := add_nonneg (mul_nonneg hk hx) (mul_nonneg hd hr)
  have hY : y ^ 2 ≤ (k * x + d * r) ^ 2 := (sq_le_sq₀ hy hP).2 hI
  have hYoung : 2 * k * x * (d * r) ≤ θ * x ^ 2 + (k ^ 2 / θ) * (d * r) ^ 2 := by
    apply (mul_le_mul_iff_right₀ hθ).mp
    have hh : θ * ((k ^ 2 / θ) * (d * r) ^ 2) = k ^ 2 * (d * r) ^ 2 := by
      field_simp
    rw [mul_add, hh]
    nlinarith [sq_nonneg (θ * x - k * (d * r))]
  have hA : y ^ 2 ≤ (k ^ 2 + θ) * x ^ 2 + K * r ^ 2 := by
    dsimp only [K]
    linarith only [hY, hYoung]
  have hA' : y ^ 2 ≤ (1 - θ) * x ^ 2 + K * r ^ 2 := by
    rw [show 1 - θ = k ^ 2 + θ by dsimp only [θ]; ring]
    exact hA
  have hB : θ * x ^ 2 ≤ x ^ 2 - y ^ 2 + K * r ^ 2 := by linarith
  have hX := mul_le_mul_of_nonneg_left hB (show 0 ≤ 2 / θ by positivity)
  rw [show (2 / θ) * (θ * x ^ 2) = 2 * x ^ 2 by field_simp] at hX
  linarith only [hX]

/-- Cartesian Jacobian of the complex field with the orientation in
which the ordered half-plane coordinates were chosen. -/
def beltramiChartComplexJacobian (f : E → ℂ) (x : E) : ℝ :=
  (fderiv ℝ f x (e 0)).re * (fderiv ℝ f x (e 1)).im -
    (fderiv ℝ f x (e 1)).re * (fderiv ℝ f x (e 0)).im

theorem chartComplexJacobian_eq_wirtinger_energy (f : E → ℂ) (x : E) :
    beltramiChartComplexJacobian f x = ‖chartWirtingerZ f x‖ ^ 2 - ‖chartWirtingerBarZ f x‖ ^ 2 := by
  simp only [beltramiChartComplexJacobian, chartWirtingerZ, chartWirtingerBarZ, Complex.sq_norm]
  rw [Complex.normSq_div, Complex.normSq_div]
  simp only [Complex.normSq_ofNat, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add, zero_sub]
  ring

theorem chart_partial_squared_energy_eq_wirtinger (f : E → ℂ) (x : E) :
    ‖fderiv ℝ f x (e 0)‖ ^ 2 + ‖fderiv ℝ f x (e 1)‖ ^ 2 =
      2 * (‖chartWirtingerZ f x‖ ^ 2 + ‖chartWirtingerBarZ f x‖ ^ 2) := by
  simp only [chartWirtingerZ, chartWirtingerBarZ, Complex.sq_norm]
  rw [Complex.normSq_div, Complex.normSq_div]
  simp only [Complex.normSq_ofNat, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add, zero_sub]
  ring

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_beltrami_distortion_constants
#print axioms PLaplaceGenus.chartComplexJacobian_eq_wirtinger_energy
#print axioms PLaplaceGenus.chart_partial_squared_energy_eq_wirtinger
