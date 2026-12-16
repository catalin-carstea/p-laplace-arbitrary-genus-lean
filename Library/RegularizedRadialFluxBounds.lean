import RegularizedRadialFluxDerivative
import Mathlib.Analysis.Calculus.MeanValue

open Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Monotonicity of the positively regularized radial p-flux in the
subquadratic range. Adding a scalar viscosity makes it strongly monotone. -/
theorem regularizedRadialFlux_monotone
    {s ε : ℝ} (hε : 0 < ε) (hs₀ : -(1 / 2 : ℝ) ≤ s) (hs₁ : s ≤ 0) (a b : E) :
    0 ≤ inner ℝ (regularizedRadialFlux s ε b - regularizedRadialFlux s ε a) (b - a) := by
  let d := b - a
  let P (t : ℝ) := a + t • d
  let R := regularizedRadialFlux (E := E) s ε
  let f (t : ℝ) := inner ℝ d (R (P t))
  have hf (t : ℝ) : HasDerivAt f (inner ℝ d (fderiv ℝ R (P t) d)) t := by
    have hP : HasDerivAt P d t := by
      simpa only [P, id_eq, one_smul] using ((hasDerivAt_id t).smul_const d).const_add a
    have hR : HasFDerivAt R (fderiv ℝ R (P t)) (P t) :=
      (hasFDerivAt_regularizedRadialFlux (s := s) hε (P t)).differentiableAt.hasFDerivAt
    exact (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t (hR.comp_hasDerivAt t hP)
  have hMono : Monotone f := monotone_of_deriv_nonneg (fun t => (hf t).differentiableAt) fun t => by
    rw [(hf t).deriv, real_inner_comm]
    exact regularizedRadialFlux_fderiv_nonnegative hε hs₀ hs₁ (P t) d
  have h := hMono (show (0 : ℝ) ≤ 1 by norm_num)
  have hP₀ : P 0 = a := by simp [P]
  have hP₁ : P 1 = b := by dsimp [P, d]; rw [one_smul]; abel
  change inner ℝ d (R (P 0)) ≤ inner ℝ d (R (P 1)) at h
  rw [hP₀, hP₁] at h
  change 0 ≤ inner ℝ (R b - R a) d
  rw [inner_sub_left, show inner ℝ (R b) d = inner ℝ d (R b) from real_inner_comm _ _,
    show inner ℝ (R a) d = inner ℝ d (R a) from real_inner_comm _ _]
  exact sub_nonneg.2 h

/-- For fixed positive regularization the radial p-flux is globally
Lipschitz even at zero gradient. This bound is used only at fixed
regularization before the uniform Cordes estimate. -/
theorem regularizedRadialFlux_fderiv_norm_le
    {s ε : ℝ} (hε : 0 < ε) (hs : s ≤ 0) (x : E) :
    ‖fderiv ℝ (regularizedRadialFlux s ε) x‖ ≤ (1 + 2 * |s|) * ε ^ s := by
  let r := ε + ‖x‖ ^ 2
  have hr₀ : 0 < r := by dsimp [r]; positivity
  have hr : ε ≤ r := le_add_of_nonneg_right (sq_nonneg _)
  have hR : r ^ (s - 1) * r = r ^ s := by
    calc
      _ = r ^ (s - 1) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ ((s - 1) + 1) := (Real.rpow_add hr₀ _ _).symm
      _ = _ := by rw [sub_add_cancel]
  have hP : 0 ≤ (1 + 2 * |s|) * ε ^ s := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hP
  intro v
  rw [(hasFDerivAt_regularizedRadialFlux hε x (s := s)).fderiv]
  change ‖r ^ s • v + ((2 * s * r ^ (s - 1)) * inner ℝ x v) • x‖ ≤ _
  calc
    _ ≤ ‖r ^ s • v‖ + ‖((2 * s * r ^ (s - 1)) * inner ℝ x v) • x‖ := norm_add_le _ _
    _ ≤ r ^ s * ‖v‖ + (2 * |s| * r ^ (s - 1)) * (‖x‖ * ‖v‖) * ‖x‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr₀.le _),
        abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      gcongr
      exact abs_real_inner_le_norm x v
    _ = r ^ s * ‖v‖ + (2 * |s| * r ^ (s - 1)) * ‖x‖ ^ 2 * ‖v‖ := by ring
    _ ≤ r ^ s * ‖v‖ + (2 * |s| * r ^ (s - 1)) * r * ‖v‖ := by
      gcongr
      dsimp [r]
      linarith
    _ = (1 + 2 * |s|) * r ^ s * ‖v‖ := by
      rw [show 2 * |s| * r ^ (s - 1) * r = 2 * |s| * (r ^ (s - 1) * r) by ring, hR]
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hε hr hs) (by positivity))
        (norm_nonneg _)

theorem regularizedRadialFlux_norm_sub_le
    {s ε : ℝ} (hε : 0 < ε) (hs : s ≤ 0) (a b : E) :
    ‖regularizedRadialFlux s ε b - regularizedRadialFlux s ε a‖ ≤
      ((1 + 2 * |s|) * ε ^ s) * ‖b - a‖ :=
  (convex_univ : Convex ℝ (Set.univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (hasFDerivAt_regularizedRadialFlux (s := s) hε x).differentiableAt)
    (fun x _ => regularizedRadialFlux_fderiv_norm_le hε hs x) (Set.mem_univ a) (Set.mem_univ b)

end PLaplaceGenus

#print axioms PLaplaceGenus.regularizedRadialFlux_monotone
#print axioms PLaplaceGenus.regularizedRadialFlux_norm_sub_le
