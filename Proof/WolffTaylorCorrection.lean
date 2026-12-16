import Proof.ParametricIntegration
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Set
open scoped ContDiff Interval BigOperators

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A perturbation multiplied by the j-th wavelength power changes the
residual by that power times a smooth factor with the exact leading differential. -/
theorem exists_scaled_correction_factor (F : ℝ × E → ℝ) (x d : ℝ → E)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hd : ContDiff ℝ (⊤ : ℕ∞) d) {j : ℕ} (hj : 0 < j) :
    ∃ W : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) W ∧
      (∀ h, F (h, x h + h ^ j • d h) - F (h, x h) = h ^ j * W h) ∧
      W 0 = fderiv ℝ F (0, x 0) (0, d 0) := by
  let path (z : ℝ × ℝ) : ℝ × E := (z.1, x z.1 + (z.2 * z.1 ^ j) • d z.1)
  let H (z : ℝ × ℝ) := fderiv ℝ F (path z) (0, d z.1)
  let W (h : ℝ) := ∫ s in (0 : ℝ)..1, H (h,s)
  have hp : ContDiff ℝ (⊤ : ℕ∞) path :=
    contDiff_fst.prodMk ((hx.comp contDiff_fst).add
      ((contDiff_snd.mul (contDiff_fst.pow j)).smul (hd.comp contDiff_fst)))
  have hH : ContDiff ℝ (⊤ : ℕ∞) H :=
    ((hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp hp).clm_apply
      (contDiff_const.prodMk (hd.comp contDiff_fst))
  refine ⟨W, contDiff_unit_interval_integral H hH, ?_, ?_⟩
  · intro h
    have hpath (s : ℝ) : HasDerivAt (fun t => path (h,t)) (0, h ^ j • d h) s := by
      have ha := ((hasDerivAt_id s).mul_const (h ^ j)).smul_const (d h)
      simpa only [id_eq, one_mul, path] using HasDerivAt.prodMk (hasDerivAt_const s h) (ha.const_add (x h))
    have hD (s : ℝ) : HasDerivAt (fun t => F (path (h,t))) (h ^ j * H (h,s)) s := by
      have hcomp := (hF.differentiable (by simp) (path (h,s))).hasFDerivAt.comp_hasDerivAt s (hpath s)
      rw [show ((0 : ℝ), h ^ j • d h) = (h ^ j : ℝ) • ((0 : ℝ), d h) by
        simp only [Prod.smul_mk, smul_zero], map_smul] at hcomp
      exact hcomp
    have hCont : Continuous (fun s : ℝ => h ^ j * H (h,s)) :=
      continuous_const.mul (hH.continuous.comp (continuous_const.prodMk continuous_id))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hD s) (hCont.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul] at hFTC
    simpa [path, W] using hFTC.symm
  · simp [W, H, path, zero_pow hj.ne']

set_option linter.deprecated false in
/-- The first nonzero Taylor coefficient of a smooth factor multiplied by
a wavelength power is its value at zero. -/
theorem iteratedDeriv_wavelength_pow_mul_at_zero (W : ℝ → ℝ) (n j : ℕ)
    (hW : ContDiffAt ℝ n W 0) (hn : n ≤ j) :
    iteratedDeriv n (fun h : ℝ => h ^ j * W h) 0 =
      if n = j then (j.factorial : ℝ) * W 0 else 0 := by
  have hpow : ContDiffAt ℝ n (fun h : ℝ => h ^ j) 0 := (contDiff_id.pow j).contDiffAt
  rw [iteratedDeriv_fun_mul hpow hW]
  simp only [iteratedDeriv_fun_pow_zero]
  by_cases hnj : n = j
  · subst n
    rw [if_pos rfl, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  · rw [if_neg hnj]
    apply Finset.sum_eq_zero
    intro i hi
    have hlt : i < j := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans_lt (lt_of_le_of_ne hn hnj)
    simp [hlt.ne]

/-- Adding a j-th order profile leaves the lower coefficients unchanged
and changes the j-th coefficient by the linearized residual. -/
theorem iteratedDeriv_of_scaled_correction
    (F : ℝ × E → ℝ) (x d : ℝ → E)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hd : ContDiff ℝ (⊤ : ℕ∞) d) {j n : ℕ} (hj : 0 < j) (hn : n ≤ j) :
    iteratedDeriv n (fun h => F (h, x h + h ^ j • d h)) 0 =
      iteratedDeriv n (fun h => F (h, x h)) 0 +
        if n = j then (j.factorial : ℝ) * fderiv ℝ F (0, x 0) (0, d 0) else 0 := by
  obtain ⟨W, hW, he, hW₀⟩ := exists_scaled_correction_factor F x d hF hx hd hj
  let f (h : ℝ) := F (h, x h + h ^ j • d h)
  let g (h : ℝ) := F (h, x h)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    hF.comp (contDiff_id.prodMk (hx.add ((contDiff_id.pow j).smul hd)))
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hF.comp (contDiff_id.prodMk hx)
  have hle : (n : ℕ∞ω) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hdiff : (f - g) = fun h : ℝ => h ^ j * W h := funext he
  have h := iteratedDeriv_wavelength_pow_mul_at_zero W n j (hW.of_le hle).contDiffAt hn
  rw [← hdiff, iteratedDeriv_sub (hf.of_le hle).contDiffAt (hg.of_le hle).contDiffAt,
    hW₀, sub_eq_iff_eq_add] at h
  simpa only [add_comm] using h

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_scaled_correction_factor
#print axioms PLaplaceGenus.Wolff.iteratedDeriv_wavelength_pow_mul_at_zero
#print axioms PLaplaceGenus.Wolff.iteratedDeriv_of_scaled_correction
