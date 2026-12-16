import RegularizedRadialFluxBounds
import Mathlib.Analysis.Convex.Deriv

open Function Set InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The regularized p-energy normalized to vanish at zero. Its gradient
is the positive radial regularization used in the weak current. -/
def regularizedRadialEnergy (s ε : ℝ) (x : E) : ℝ :=
  ((ε + ‖x‖ ^ 2) ^ (s + 1) - ε ^ (s + 1)) / (2 * (s + 1))

theorem hasFDerivAt_regularizedRadialEnergy
    {s ε : ℝ} (hε : 0 < ε) (hs : -1 < s) (x : E) :
    HasFDerivAt (regularizedRadialEnergy s ε) (innerSL ℝ (regularizedRadialFlux s ε x)) x := by
  let r := ε + ‖x‖ ^ 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hQ : HasFDerivAt (fun y : E => ε + ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
    by simpa only [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add ε
  have hP := (Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := s + 1)).comp_hasFDerivAt x hQ
  have hP' : HasFDerivAt (fun y : E => (ε + ‖y‖ ^ 2) ^ (s + 1))
      ((2 * (s + 1) * r ^ s) • innerSL ℝ x) x := by
    change HasFDerivAt (fun y : E => (ε + ‖y‖ ^ 2) ^ (s + 1))
      (((s + 1) * r ^ (s + 1 - 1)) • (2 : ℝ) • innerSL ℝ x) x at hP
    rwa [add_sub_cancel_right, smul_smul, show (s + 1) * r ^ s * 2 = 2 * (s + 1) * r ^ s by ring] at hP
  have h := (hP'.sub_const (ε ^ (s + 1))).const_smul (2 * (s + 1))⁻¹
  have hfun : ((2 * (s + 1))⁻¹ • (fun y : E =>
      (ε + ‖y‖ ^ 2) ^ (s + 1) - ε ^ (s + 1))) = regularizedRadialEnergy s ε := by
    funext y
    rw [Pi.smul_apply, regularizedRadialEnergy, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hfun] at h
  convert h using 1
  apply ContinuousLinearMap.ext
  intro v
  change (innerSL ℝ (r ^ s • x)) v = _
  simp only [innerSL_apply_apply, real_inner_smul_left, smul_apply, smul_eq_mul]
  field_simp [show s + 1 ≠ 0 by linarith]

/-- The radially regularized energy is convex along each affine line. -/
theorem convexOn_regularizedRadialEnergy_line
    {s ε : ℝ} (hε : 0 < ε) (hs₀ : -(1 / 2 : ℝ) ≤ s) (hs₁ : s ≤ 0) (a d : E) :
    ConvexOn ℝ univ (fun t : ℝ => regularizedRadialEnergy s ε (a + t • d)) := by
  let P (t : ℝ) := a + t • d
  let R := regularizedRadialFlux (E := E) s ε
  let F := regularizedRadialEnergy (E := E) s ε ∘ P
  have hP (t : ℝ) : HasDerivAt P d t := by
    simpa only [P, id_eq, one_smul] using ((hasDerivAt_id t).smul_const d).const_add a
  have hF (t : ℝ) : HasDerivAt F (inner ℝ (R (P t)) d) t :=
    (hasFDerivAt_regularizedRadialEnergy hε (by linarith) (P t) (s := s)).comp_hasDerivAt t (hP t)
  have hF' (t : ℝ) : HasDerivAt (fun z => inner ℝ (R (P z)) d)
      (inner ℝ (fderiv ℝ R (P t) d) d) t := by
    have hr : HasFDerivAt R (fderiv ℝ R (P t)) (P t) :=
      (hasFDerivAt_regularizedRadialFlux (s := s) hε (P t)).differentiableAt.hasFDerivAt
    convert (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t (hr.comp_hasDerivAt t (hP t)) using 1
    · funext z
      exact real_inner_comm _ _
    · exact real_inner_comm _ _
  have hm : Monotone (fun t => deriv F t) := by
    have hM := monotone_of_deriv_nonneg (fun t => (hF' t).differentiableAt) fun t => by
      rw [(hF' t).deriv]
      exact regularizedRadialFlux_fderiv_nonnegative hε hs₀ hs₁ (P t) d
    intro x y hxy
    change deriv F x ≤ deriv F y
    rw [(hF x).deriv, (hF y).deriv]
    exact hM hxy
  exact Monotone.convexOn_univ_of_deriv (fun t => (hF t).differentiableAt) hm

end PLaplaceGenus

#print axioms PLaplaceGenus.hasFDerivAt_regularizedRadialEnergy
#print axioms PLaplaceGenus.convexOn_regularizedRadialEnergy_line
