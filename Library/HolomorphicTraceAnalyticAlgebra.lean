import HolomorphicTraceAnalyticExtension

/-!
# Lemma 9, surface 2 analytic data: the isothermal Hodge star is complex linear

For an isothermal derivative `L` of the normalized density `N` (`P N Pᵀ = det P • 1`,
`P = chartComplexJacobian L`) and a covector `ξ`, the complex covector `ξ + i ⋆_N ξ` is a complex
multiple of `L`. Consequently a function whose real derivative composed with `L` is `ξ + i ⋆_N ξ`
has `∂̄ = 0`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Matrix Complex
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

local notation "E" => ChartPlane

/-- **Isothermal Hodge-star relation.** -/
theorem isothermal_star_relation {L : E →L[ℝ] ℂ} {N : Mat₂}
    (hd : (chartComplexJacobian L).det ≠ 0)
    (hP : chartComplexJacobian L * N * (chartComplexJacobian L)ᵀ =
      (chartComplexJacobian L).det • (1 : Mat₂)) (ξ : Fin 2 → ℝ) :
    ((ξ 0 : ℂ) - I * ((N *ᵥ ξ) 1 : ℂ)) * L (EuclideanSpace.single 1 1) =
      ((ξ 1 : ℂ) + I * ((N *ᵥ ξ) 0 : ℂ)) * L (EuclideanSpace.single 0 1) := by
  set A := L (EuclideanSpace.single 0 1)
  set B := L (EuclideanSpace.single 1 1)
  have hdet : (chartComplexJacobian L).det = A.re * B.im - B.re * A.im := by
    simp [chartComplexJacobian, det_fin_two, A, B]
  rw [hdet] at hP hd
  have e00 := congrFun (congrFun hP 0) 0
  have e01 := congrFun (congrFun hP 0) 1
  have e10 := congrFun (congrFun hP 1) 0
  have e11 := congrFun (congrFun hP 1) 1
  simp only [chartComplexJacobian, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_one, mul_zero] at e00 e01 e10 e11
  have hM00 : A.re * N 0 0 + B.re * N 1 0 = B.im := by
    apply mul_left_cancel₀ hd
    linear_combination B.im * e00 - B.re * e01
  have hM01 : A.re * N 0 1 + B.re * N 1 1 = -A.im := by
    apply mul_left_cancel₀ hd
    linear_combination A.re * e01 - A.im * e00
  have hM10 : A.im * N 0 0 + B.im * N 1 0 = -B.re := by
    apply mul_left_cancel₀ hd
    linear_combination B.im * e10 - B.re * e11
  have hM11 : A.im * N 0 1 + B.im * N 1 1 = A.re := by
    apply mul_left_cancel₀ hd
    linear_combination A.re * e11 - A.im * e10
  have hn0 : (N *ᵥ ξ) 0 = N 0 0 * ξ 0 + N 0 1 * ξ 1 := mulVec_two N ξ 0
  have hn1 : (N *ᵥ ξ) 1 = N 1 0 * ξ 0 + N 1 1 * ξ 1 := mulVec_two N ξ 1
  apply Complex.ext
  · simp only [mul_re, sub_re, ofReal_re, mul_im, I_re, I_im, ofReal_im, sub_im, add_re,
      add_im]
    rw [hn0, hn1]
    simp only [zero_mul, one_mul, zero_sub, mul_zero, sub_zero, add_zero, zero_add]
    linear_combination ξ 0 * hM10 + ξ 1 * hM11
  · simp only [mul_re, sub_re, ofReal_re, mul_im, I_re, I_im, ofReal_im, sub_im, add_re,
      add_im]
    rw [hn0, hn1]
    simp only [zero_mul, one_mul, zero_sub, mul_zero, sub_zero, add_zero, zero_add]
    linear_combination (-ξ 0) * hM00 - ξ 1 * hM01

/-- **`∂̄ = 0` from a complex-proportional derivative.** If `D ∘ L = Λ` with `L` surjective,
`L (1,0) ≠ 0` and `Λ(0,1) L(1,0) = Λ(1,0) L(0,1)`, then `D I = I D 1`. -/
theorem clm_I_eq_of_proportional {D : ℂ →L[ℝ] ℂ} {L Λ : ℝ × ℝ →L[ℝ] ℂ}
    (hL : Surjective L) (hX : L (1, 0) ≠ 0) (hDL : ∀ w, D (L w) = Λ w)
    (hprop : Λ (0, 1) * L (1, 0) = Λ (1, 0) * L (0, 1)) :
    D I = I * D 1 := by
  set lam := Λ (1, 0) / L (1, 0)
  have hw : ∀ w, D (L w) = lam * L w := by
    intro w
    have hdec : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hDL, hdec, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    have h1 : Λ (1, 0) = lam * L (1, 0) := by
      simp only [lam]; field_simp
    have h2 : Λ (0, 1) = lam * L (0, 1) := by
      simp only [lam]
      field_simp
      linear_combination hprop
    rw [h1, h2]
    simp only [Complex.real_smul]
    ring
  have hz : ∀ z, D z = lam * z := by
    intro z
    obtain ⟨w, rfl⟩ := hL z
    exact hw w
  rw [hz, hz]
  ring

/-- `∂̄ H = 0` from `D H ∘ L = Λ` and the proportionality relation. -/
theorem dzbar_eq_zero_of_proportional {H : ℂ → ℂ} {z : ℂ} {L Λ : ℝ × ℝ →L[ℝ] ℂ}
    (hL : Surjective L) (hX : L (1, 0) ≠ 0) (hDL : ∀ w, fderiv ℝ H z (L w) = Λ w)
    (hprop : Λ (0, 1) * L (1, 0) = Λ (1, 0) * L (0, 1)) :
    dzbar H z = 0 := by
  rw [htb_dzbar_eq_half_fderiv, clm_I_eq_of_proportional hL hX hDL hprop]
  ring_nf
  simp [I_sq]

end PLaplaceGenus

#print axioms PLaplaceGenus.isothermal_star_relation
#print axioms PLaplaceGenus.clm_I_eq_of_proportional
#print axioms PLaplaceGenus.dzbar_eq_zero_of_proportional
