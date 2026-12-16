import SecondLemma7TransferResidual
import HolomorphicTraceBoundPlanar

/-!
# Lemma 7 for surface 2: the pointwise algebra of the comparison

* `compare_norm_le_four_dz` : `‖df‖ ≤ 4 ‖f_z‖` for real `f`.
* `compare_opNorm_le_two_cov` : `‖T‖ ≤ 2 ‖(T e₀, T e₁)‖` on the chart plane.
* `compare_pointwise` : the two-sided comparison of `‖(L ∘ D) e_l‖` with `‖σ a‖ γ^{-1/2}` from
  bounds on `‖D‖`, `‖D⁻¹‖`, `σ`, `γ`.
-/
open Set Filter Function Complex
open scoped Manifold ContDiff Topology
set_option linter.unusedSectionVars false
namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem compare_norm_le_four_dz {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    ‖fderiv ℝ f z‖ ≤ 4 * ‖dz (fun w => (f w : ℂ)) z‖ := by
  set L := fderiv ℝ f z
  have h : HasFDerivAt (fun w => (f w : ℂ)) (ofRealCLM.comp L) z :=
    ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt
  have hdz : 2 * dz (fun w => (f w : ℂ)) z = (L 1 : ℂ) - I * (L I : ℂ) := by
    rw [htb_dz_eq_half_fderiv, h.fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ofRealCLM_apply]
    field_simp
  have hn : ‖2 * dz (fun w => (f w : ℂ)) z‖ = 2 * ‖dz (fun w => (f w : ℂ)) z‖ := by
    rw [norm_mul]; simp
  have h1 : |L 1| ≤ 2 * ‖dz (fun w => (f w : ℂ)) z‖ := by
    have := Complex.abs_re_le_norm (2 * dz (fun w => (f w : ℂ)) z)
    have hre : (2 * dz (fun w => (f w : ℂ)) z).re = L 1 := by rw [hdz]; simp
    rw [hre, hn] at this; exact this
  have hI : |L I| ≤ 2 * ‖dz (fun w => (f w : ℂ)) z‖ := by
    have := Complex.abs_im_le_norm (2 * dz (fun w => (f w : ℂ)) z)
    have him : (2 * dz (fun w => (f w : ℂ)) z).im = -L I := by rw [hdz]; simp
    rw [him, hn, abs_neg] at this; exact this
  refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_)
  have hw : L w = w.re * L 1 + w.im * L I := by
    have hw' : w = w.re • (1 : ℂ) + w.im • I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hw']
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hw, Real.norm_eq_abs]
  calc |w.re * L 1 + w.im * L I| ≤ |w.re| * |L 1| + |w.im| * |L I| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ ‖w‖ * (2 * ‖dz (fun w => (f w : ℂ)) z‖) + ‖w‖ * (2 * ‖dz (fun w => (f w : ℂ)) z‖) := by
        gcongr
        · exact Complex.abs_re_le_norm w
        · exact Complex.abs_im_le_norm w
    _ = 4 * ‖dz (fun w => (f w : ℂ)) z‖ * ‖w‖ := by ring

theorem compare_opNorm_le_two_cov (T : E →L[ℝ] ℝ) :
    ‖T‖ ≤ 2 * ‖(fun l : Fin 2 => T (EuclideanSpace.single l 1))‖ := by
  set v := (fun l : Fin 2 => T (EuclideanSpace.single l 1))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have hy : y = y 0 • EuclideanSpace.single 0 (1 : ℝ) + y 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  have h0 : |T (EuclideanSpace.single 0 1)| ≤ ‖v‖ := by
    simpa [v] using norm_le_pi_norm v 0
  have h1 : |T (EuclideanSpace.single 1 1)| ≤ ‖v‖ := by
    simpa [v] using norm_le_pi_norm v 1
  have hy0 : |y 0| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 0
  have hy1 : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 1
  conv_lhs => rw [hy]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs]
  calc |y 0 * T (EuclideanSpace.single 0 1) + y 1 * T (EuclideanSpace.single 1 1)|
      ≤ |y 0| * |T (EuclideanSpace.single 0 1)| + |y 1| * |T (EuclideanSpace.single 1 1)| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ ‖y‖ * ‖v‖ + ‖y‖ * ‖v‖ := by gcongr
    _ = 2 * ‖v‖ * ‖y‖ := by ring


theorem compare_exp_neg_half_log (γ : ℝ) :
    Real.exp (-(1 / 2) * Real.log γ) = (Real.exp ((1 / 2) * Real.log γ))⁻¹ := by
  rw [← Real.exp_neg]; ring_nf

theorem compare_exp_half_log_le {γ γ' : ℝ} (hγ : 0 < γ) (h : γ ≤ γ') :
    Real.exp ((1 / 2) * Real.log γ) ≤ Real.exp ((1 / 2) * Real.log γ') := by
  gcongr

/-- **Pointwise comparison.** -/
theorem compare_pointwise {L : ℂ →L[ℝ] ℝ} {D : E →L[ℝ] ℂ} {Dinv : ℂ →L[ℝ] E}
    (hinv : ∀ w, D (Dinv w) = w) {a : ℂ} (ha1 : ‖a‖ ≤ ‖L‖) (ha2 : ‖L‖ ≤ 4 * ‖a‖)
    {σ γ B1 B2 σl σu γl γu : ℝ} (hσl : 0 < σl) (hσ : σl ≤ σ) (hσu : σ ≤ σu) (hγl : 0 < γl)
    (hγ : γl ≤ γ) (hγu : γ ≤ γu) (hB1 : ‖D‖ ≤ B1) (hB2 : ‖Dinv‖ ≤ B2) :
    ‖(fun l : Fin 2 => L (D (EuclideanSpace.single l 1)))‖ ≤
        (4 * B1 * Real.exp ((1 / 2) * Real.log γu) / σl) *
          (‖(σ : ℂ) * a‖ * Real.exp (-(1 / 2) * Real.log γ)) ∧
      ‖(σ : ℂ) * a‖ * Real.exp (-(1 / 2) * Real.log γ) ≤
        (σu * (2 * B2) * Real.exp (-(1 / 2) * Real.log γl)) *
          ‖(fun l : Fin 2 => L (D (EuclideanSpace.single l 1)))‖ := by
  set cov := (fun l : Fin 2 => L (D (EuclideanSpace.single l 1)))
  have hσ0 : 0 < σ := hσl.trans_le hσ
  have hγ0 : 0 < γ := hγl.trans_le hγ
  have hB1' : 0 ≤ B1 := (norm_nonneg _).trans hB1
  have hB2' : 0 ≤ B2 := (norm_nonneg _).trans hB2
  have hna : ‖(σ : ℂ) * a‖ = σ * ‖a‖ := by
    rw [norm_mul]; simp [abs_of_pos hσ0]
  set eγ := Real.exp ((1 / 2) * Real.log γ)
  have heγ : 0 < eγ := Real.exp_pos _
  have heγu : eγ ≤ Real.exp ((1 / 2) * Real.log γu) := compare_exp_half_log_le hγ0 hγu
  have heγl : Real.exp ((1 / 2) * Real.log γl) ≤ eγ := compare_exp_half_log_le hγl hγ
  have hcovLD : ‖cov‖ ≤ ‖L.comp D‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => ?_
    calc ‖cov l‖ = ‖(L.comp D) (EuclideanSpace.single l 1)‖ := rfl
      _ ≤ ‖L.comp D‖ * ‖(EuclideanSpace.single l (1 : ℝ) : E)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖L.comp D‖ := by simp
  have hLD : ‖L.comp D‖ ≤ 2 * ‖cov‖ := compare_opNorm_le_two_cov (L.comp D)
  have hL : ‖L‖ ≤ ‖L.comp D‖ * B2 := by
    have e : L = (L.comp D).comp Dinv := by ext w; simp [hinv]
    calc ‖L‖ = ‖(L.comp D).comp Dinv‖ := by rw [← e]
      _ ≤ ‖L.comp D‖ * ‖Dinv‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖L.comp D‖ * B2 := by gcongr
  rw [compare_exp_neg_half_log, compare_exp_neg_half_log, hna]
  constructor
  · calc ‖cov‖ ≤ ‖L‖ * B1 := hcovLD.trans
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr))
      _ ≤ 4 * ‖a‖ * B1 := by gcongr
      _ ≤ 4 * ‖a‖ * B1 * ((Real.exp ((1 / 2) * Real.log γu) / eγ) * (σ / σl)) := by
          refine le_mul_of_one_le_right (by positivity) ?_
          exact one_le_mul_of_one_le_of_one_le ((one_le_div heγ).2 heγu) ((one_le_div hσl).2 hσ)
      _ = 4 * B1 * Real.exp ((1 / 2) * Real.log γu) / σl * (σ * ‖a‖ * eγ⁻¹) := by
          field_simp
  · calc σ * ‖a‖ * eγ⁻¹ ≤ σu * ‖L‖ * (Real.exp ((1 / 2) * Real.log γl))⁻¹ := by
          gcongr
          · exact mul_nonneg (hσ0.le.trans hσu) (norm_nonneg _)
          · exact hσ0.le.trans hσu
      _ ≤ σu * (2 * ‖cov‖ * B2) * (Real.exp ((1 / 2) * Real.log γl))⁻¹ := by
          gcongr
          · exact hσ0.le.trans hσu
          · exact hL.trans (by gcongr)
      _ = σu * (2 * B2) * (Real.exp ((1 / 2) * Real.log γl))⁻¹ * ‖cov‖ := by ring

end PLaplaceGenus

#print axioms PLaplaceGenus.compare_norm_le_four_dz
#print axioms PLaplaceGenus.compare_opNorm_le_two_cov
#print axioms PLaplaceGenus.compare_pointwise
