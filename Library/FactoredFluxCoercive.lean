import FactoredFluxSmoothness

open Set Function Metric
open scoped ContDiff InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial derivative is positive definite at every nonzero vector for
all exponents greater than minus one. -/
theorem radialGradientPower_fderiv_quadratic_lower
    {s : ℝ} {z : E} (hz : z ≠ 0) (v : E) :
    (min 1 (1 + s) * ‖z‖ ^ s) * ‖v‖ ^ 2 ≤
      ⟪v, fderiv ℝ (radialGradientPower s) z v⟫_ℝ := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [(hasFDerivAt_radialGradientPower_ne_zero hz).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, inner_add_right, real_inner_smul_right,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, real_inner_comm v z, smul_eq_mul]
  by_cases h : 0 ≤ s
  · rw [min_eq_left (by linarith)]
    have hp := Real.rpow_nonneg hzn.le (s - 2)
    nlinarith [mul_nonneg (mul_nonneg h hp) (sq_nonneg ⟪v,z⟫_ℝ)]
  · rw [min_eq_right (by linarith)]
    have hcs : ⟪v,z⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs ⟪v,z⟫_ℝ]
      exact pow_le_pow_left₀ (abs_nonneg _) ((by simpa only [mul_comm] using abs_real_inner_le_norm v z)) 2
    have hs' : s * ‖z‖ ^ (s - 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (Real.rpow_nonneg hzn.le _)
    have hmul := mul_le_mul_of_nonpos_left hcs hs'
    have hpow : ‖z‖ ^ (s - 2) * ‖z‖ ^ (2 : ℕ) = ‖z‖ ^ s := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hzn]
      congr 1
      norm_num
    calc
      _ = ‖z‖ ^ s * ‖v‖ ^ 2 + (s * ‖z‖ ^ (s - 2)) * (‖z‖ ^ 2 * ‖v‖ ^ 2) := by
        linear_combination (s * ‖v‖ ^ 2) * hpow.symm
      _ ≤ _ := by nlinarith

variable [CompleteSpace E]

theorem factoredGradientFlux_fderiv_quadratic_lower
    {s : ℝ} {L : E →L[ℝ] E} {z : E} (hz : L z ≠ 0) (v : E) :
    (min 1 (1 + s) * ‖L z‖ ^ s) * ‖L v‖ ^ 2 ≤
      ⟪v, fderiv ℝ (factoredGradientFlux s L) z v⟫_ℝ := by
  have hrad := (hasFDerivAt_radialGradientPower_ne_zero (a := s) hz).comp z L.hasFDerivAt
  have hflux : HasFDerivAt (factoredGradientFlux s L) _ z := L.adjoint.hasFDerivAt.comp z hrad
  rw [hflux.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  simpa only [(hasFDerivAt_radialGradientPower_ne_zero (a := s) hz).fderiv] using
    radialGradientPower_fderiv_quadratic_lower (s := s) hz (L v)

theorem exists_factoredGradientFlux_fderiv_quadratic_lower_of_compact
    {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (hKn : K.Nonempty)
    {L : X → E →L[ℝ] E} {a : X → E}
    (hL : ContinuousOn L K) (ha : ContinuousOn a K)
    {s : ℝ} (hs : -1 < s) (hN : ∀ x ∈ K, L x (a x) ≠ 0)
    {m : ℝ} (hm : 0 < m) (hLower : ∀ x ∈ K, ∀ v : E, m * ‖v‖ ≤ ‖L x v‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v : E,
      c * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (factoredGradientFlux s (L x)) (a x) v⟫_ℝ := by
  let f := fun x => min 1 (1 + s) * ‖L x (a x)‖ ^ s
  have hf : ContinuousOn f K := continuousOn_const.mul
    ((hL.clm_apply ha).norm.rpow_const (fun x hx => Or.inl (norm_ne_zero_iff.mpr (hN x hx))))
  obtain ⟨x₀, hx₀, hMin⟩ := hK.exists_isMinOn hKn hf
  have hf₀ : 0 < f x₀ := by
    apply mul_pos (lt_min one_pos (by linarith))
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (hN x₀ hx₀)) _
  refine ⟨f x₀ * m ^ 2, mul_pos hf₀ (sq_pos_of_pos hm), fun x hx v => ?_⟩
  calc
    _ = f x₀ * (m * ‖v‖) ^ 2 := by ring
    _ ≤ f x * ‖L x v‖ ^ 2 := mul_le_mul (hMin hx)
      (pow_le_pow_left₀ (by positivity) (hLower x hx v) 2) (sq_nonneg _) (hf₀.le.trans (hMin hx))
    _ ≤ _ := factoredGradientFlux_fderiv_quadratic_lower (hN x hx) v

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_factoredGradientFlux_fderiv_quadratic_lower_of_compact
