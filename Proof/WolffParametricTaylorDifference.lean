import Proof.WolffTaylorCorrection

open scoped ContDiff Interval

namespace PLaplaceGenus.Wolff

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A parameter perturbation divisible by a wavelength power retains
that power after smooth composition, jointly in every frozen parameter. -/
theorem exists_parametric_scaled_correction_factor
    (F : (ℝ × P) × E → ℝ) (x d : ℝ × P → E)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hd : ContDiff ℝ (⊤ : ℕ∞) d) {j : ℕ} (hj : 0 < j) :
    ∃ W : ℝ × P → ℝ, ContDiff ℝ (⊤ : ℕ∞) W ∧
      (∀ z, F (z,x z + z.1 ^ j • d z) - F (z,x z) = z.1 ^ j * W z) ∧
      ∀ q, W (0,q) = fderiv ℝ F ((0,q),x (0,q)) (0,d (0,q)) := by
  let L (z : (ℝ × P) × ℝ) : (ℝ × P) × E :=
    (z.1, x z.1 + (z.2 * z.1.1 ^ j) • d z.1)
  let H (z : (ℝ × P) × ℝ) := fderiv ℝ F (L z) (0,d z.1)
  let W (z : ℝ × P) := ∫ t in (0 : ℝ)..1, H (z,t)
  have hL : ContDiff ℝ (⊤ : ℕ∞) L :=
    contDiff_fst.prodMk ((hx.comp contDiff_fst).add
      ((contDiff_snd.mul ((contDiff_fst.comp contDiff_fst).pow j)).smul
        (hd.comp contDiff_fst)))
  have hH : ContDiff ℝ (⊤ : ℕ∞) H :=
    ((hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp hL).clm_apply
      (contDiff_const.prodMk (hd.comp contDiff_fst))
  refine ⟨W, contDiff_unit_interval_integral H hH, fun z => ?_, fun q => ?_⟩
  · have hpath (t : ℝ) :
        HasDerivAt (fun v => L (z,v)) (0,z.1 ^ j • d z) t := by
      have ht := ((hasDerivAt_id t).mul_const (z.1 ^ j)).smul_const (d z)
      simpa only [id_eq, one_mul, L] using
        (hasDerivAt_const t z).prodMk (ht.const_add (x z))
    have hD (t : ℝ) :
        HasDerivAt (fun v => F (L (z,v))) (z.1 ^ j * H (z,t)) t := by
      have h := (hF.differentiable (by simp) (L (z,t))).hasFDerivAt.comp_hasDerivAt t (hpath t)
      rw [show ((0 : ℝ × P),z.1 ^ j • d z) = (z.1 ^ j : ℝ) • ((0 : ℝ × P),d z) by
        simp only [Prod.smul_mk, smul_zero], map_smul] at h
      exact h
    have hCont : Continuous (fun t : ℝ => z.1 ^ j * H (z,t)) :=
      continuous_const.mul (hH.continuous.comp (continuous_const.prodMk continuous_id))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hD t) (hCont.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul] at hFTC
    simpa [L,W] using hFTC.symm
  · simp [W,H,L,zero_pow hj.ne']

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_parametric_scaled_correction_factor
