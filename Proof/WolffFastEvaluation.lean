import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PLaplaceGenus.Wolff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The graph of the fast phase in one developing coordinate patch. -/
noncomputable def fastPhaseGraph (Y : E →L[ℝ] ℝ) (h : ℝ) : E →L[ℝ] E × ℝ :=
  (ContinuousLinearMap.id ℝ E).prod (h⁻¹ • Y)

theorem mul_norm_fastPhaseGraph_le (Y : E →L[ℝ] ℝ) {h : ℝ}
    (hh : 0 < h) (h₁ : h ≤ 1) :
    h * ‖fastPhaseGraph Y h‖ ≤ max 1 ‖Y‖ := by
  rw [mul_comm, ← le_div_iff₀ hh]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change max ‖x‖ ‖h⁻¹ • Y x‖ ≤ (max 1 ‖Y‖ / h) * ‖x‖
  apply max_le
  · have hsmall : 1 ≤ max 1 ‖Y‖ / h := (le_div_iff₀ hh).2
      (by simpa only [one_mul] using h₁.trans (le_max_left ..))
    simpa using mul_le_mul_of_nonneg_right hsmall (norm_nonneg x)
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), div_eq_mul_inv, mul_comm (max 1 ‖Y‖)]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Y.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg x))) (inv_nonneg.mpr hh.le)

/-- Each scaled derivative after fast evaluation is bounded by the
ordinary product derivative with a constant independent of the wavelength. -/
theorem scaled_iteratedFDeriv_fastPhase_le (Y : E →L[ℝ] ℝ) {h : ℝ}
    (hh : 0 < h) (h₁ : h ≤ 1) {f : E × ℝ → F} {n : ℕ}
    (hf : ContDiff ℝ n f) (x : E) :
    h ^ n * ‖iteratedFDeriv ℝ n (f ∘ fastPhaseGraph Y h) x‖ ≤
      (max 1 ‖Y‖) ^ n * ‖iteratedFDeriv ℝ n f (fastPhaseGraph Y h x)‖ := by
  rw [(fastPhaseGraph Y h).iteratedFDeriv_comp_right hf x le_rfl]
  have hnorm := (iteratedFDeriv ℝ n f (fastPhaseGraph Y h x)).norm_compContinuousLinearMap_le
    (fun _ => fastPhaseGraph Y h)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hnorm
  calc
    _ ≤ h ^ n * (‖iteratedFDeriv ℝ n f (fastPhaseGraph Y h x)‖ * ‖fastPhaseGraph Y h‖ ^ n) :=
      mul_le_mul_of_nonneg_left hnorm (pow_nonneg hh.le _)
    _ = (h * ‖fastPhaseGraph Y h‖) ^ n * ‖iteratedFDeriv ℝ n f (fastPhaseGraph Y h x)‖ := by
      rw [mul_pow]
      ring
    _ ≤ _ := by gcongr; exact mul_norm_fastPhaseGraph_le Y hh h₁

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.scaled_iteratedFDeriv_fastPhase_le
