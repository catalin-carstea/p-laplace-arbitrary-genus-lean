module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.LinearAlgebra.Complex.Determinant

public section

open Complex TauCeti
open scoped ComplexConjugate

noncomputable section

namespace PLaplaceGenus

/-- Real Jacobian of a plane differential in its two Wirtinger parts. -/
theorem det_wirtingerPartsCLM (a b : ℂ) :
    (wirtingerPartsCLM a b).det = Complex.normSq a - Complex.normSq b := by
  rw [ContinuousLinearMap.det, LinearMap.det_complex]
  simp only [ContinuousLinearMap.coe_coe, wirtingerPartsCLM_apply, smul_eq_mul,
    map_one, one_mul, Complex.conj_I, neg_mul, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add,
    Complex.normSq_apply]
  ring

theorem wirtingerPartsCLM_comp (a b A B : ℂ) :
    (wirtingerPartsCLM a b).comp (wirtingerPartsCLM A B) =
      wirtingerPartsCLM (A * a + conj B * b) (B * a + conj A * b) := by
  ext w : 1
  simp only [ContinuousLinearMap.comp_apply, wirtingerPartsCLM_apply, smul_eq_mul, map_add,
    map_mul, Complex.conj_conj]
  ring

private theorem wirtingerPartsCLM_one_zero : wirtingerPartsCLM (1 : ℂ) 0 = ContinuousLinearMap.id ℝ ℂ := by
  ext w : 1
  simp [wirtingerPartsCLM_apply, smul_eq_mul]

/-- The inverse coefficient pair with the exact real determinant denominator. -/
theorem wirtingerPartsCLM_inverse {a b : ℂ} (h : Complex.normSq a - Complex.normSq b ≠ 0) :
    let J : ℂ := Complex.normSq a - Complex.normSq b
    (wirtingerPartsCLM (conj a / J) (-b / J)).comp (wirtingerPartsCLM a b) =
      ContinuousLinearMap.id ℝ ℂ ∧
    (wirtingerPartsCLM a b).comp (wirtingerPartsCLM (conj a / J) (-b / J)) =
      ContinuousLinearMap.id ℝ ℂ := by
  let J : ℂ := Complex.normSq a - Complex.normSq b
  have hJ : J ≠ 0 := by
    change ((Complex.normSq a : ℂ) - (Complex.normSq b : ℂ)) ≠ 0
    exact_mod_cast h
  have hJc : conj J = J := by simp [J]
  have hJa : J = conj a * a - conj b * b := by
    simp only [J, Complex.normSq_eq_conj_mul_self]
  change (wirtingerPartsCLM (conj a / J) (-b / J)).comp (wirtingerPartsCLM a b) =
    ContinuousLinearMap.id ℝ ℂ ∧
    (wirtingerPartsCLM a b).comp (wirtingerPartsCLM (conj a / J) (-b / J)) =
      ContinuousLinearMap.id ℝ ℂ
  simp only [wirtingerPartsCLM_comp, ← wirtingerPartsCLM_one_zero, wirtingerPartsCLM_inj,
    map_div₀, map_neg, Complex.conj_conj, hJc]
  change (a * (conj a / J) + conj b * (-b / J) = 1 ∧
      b * (conj a / J) + conj a * (-b / J) = 0) ∧
    ((conj a / J) * a + (-conj b / J) * b = 1 ∧
      (-b / J) * a + (a / J) * b = 0)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · field_simp
    rw [hJa]
    ring
  · field_simp
    ring
  · field_simp
    rw [hJa]
    ring
  · field_simp
    ring

end PLaplaceGenus

#print axioms PLaplaceGenus.det_wirtingerPartsCLM
#print axioms PLaplaceGenus.wirtingerPartsCLM_inverse
