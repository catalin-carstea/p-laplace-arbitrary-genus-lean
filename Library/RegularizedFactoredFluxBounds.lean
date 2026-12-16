import RegularizedRadialFluxBounds
import Mathlib.Analysis.InnerProductSpace.Adjoint

open InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Smooth positive regularization of a factorized weighted p-current,
with a scalar viscosity to give coercivity in the W¹,² approximations. -/
def regularizedFactoredFlux (s ε δ : ℝ) (L : E →L[ℝ] E) (a : E) : E :=
  L.adjoint (regularizedRadialFlux s ε (L a)) + δ • a

theorem regularizedFactoredFlux_strong_monotone
    {s ε δ : ℝ} (hε : 0 < ε) (hs₀ : -(1 / 2 : ℝ) ≤ s) (hs₁ : s ≤ 0)
    (L : E →L[ℝ] E) (a b : E) :
    δ * ‖b - a‖ ^ 2 ≤
      inner ℝ (regularizedFactoredFlux s ε δ L b - regularizedFactoredFlux s ε δ L a) (b - a) := by
  unfold regularizedFactoredFlux
  rw [show L.adjoint (regularizedRadialFlux s ε (L b)) + δ • b -
      (L.adjoint (regularizedRadialFlux s ε (L a)) + δ • a) =
      L.adjoint (regularizedRadialFlux s ε (L b) - regularizedRadialFlux s ε (L a)) + δ • (b - a) by
        rw [map_sub, smul_sub]
        abel]
  rw [inner_add_left, adjoint_inner_left, map_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_left (regularizedRadialFlux_monotone hε hs₀ hs₁ (L a) (L b))

theorem regularizedFactoredFlux_norm_sub_le
    {s ε δ : ℝ} (hε : 0 < ε) (hs : s ≤ 0) (hδ : 0 ≤ δ)
    {M : ℝ} (hM : 0 ≤ M) (L : E →L[ℝ] E) (hL : ‖L‖ ≤ M) (a b : E) :
    ‖regularizedFactoredFlux s ε δ L b - regularizedFactoredFlux s ε δ L a‖ ≤
      (M ^ 2 * ((1 + 2 * |s|) * ε ^ s) + δ) * ‖b - a‖ := by
  let K := (1 + 2 * |s|) * ε ^ s
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let r := regularizedRadialFlux (E := E) s ε (L b) - regularizedRadialFlux s ε (L a)
  have hEq : regularizedFactoredFlux s ε δ L b - regularizedFactoredFlux s ε δ L a =
      L.adjoint r + δ • (b - a) := by
    simp only [regularizedFactoredFlux, r, map_sub, smul_sub]
    abel
  have hr := regularizedRadialFlux_norm_sub_le hε hs (L a) (L b)
  change ‖r‖ ≤ K * ‖L b - L a‖ at hr
  rw [← map_sub] at hr
  have hrM : ‖r‖ ≤ K * (M * ‖b - a‖) :=
    hr.trans (mul_le_mul_of_nonneg_left ((L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) hK)
  rw [hEq]
  calc
    _ ≤ ‖L.adjoint r‖ + ‖δ • (b - a)‖ := norm_add_le _ _
    _ ≤ M * ‖r‖ + δ * ‖b - a‖ := by
      rw [norm_smul, Real.norm_of_nonneg hδ]
      have h := L.adjoint.le_opNorm r
      rw [LinearIsometryEquiv.norm_map] at h
      exact add_le_add (h.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) le_rfl
    _ ≤ M * (K * (M * ‖b - a‖)) + δ * ‖b - a‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hrM hM) le_rfl
    _ = _ := by dsimp [K]; ring

theorem regularizedFactoredFlux_factor_sub_le
    {s ε δ : ℝ} (hε : 0 < ε) (hs : s ≤ 0)
    {M : ℝ} (hM : 0 ≤ M) (L V : E →L[ℝ] E) (hL : ‖L‖ ≤ M) (hV : ‖V‖ ≤ M) (a : E) :
    ‖regularizedFactoredFlux s ε δ V a - regularizedFactoredFlux s ε δ L a‖ ≤
      (2 * M * ((1 + 2 * |s|) * ε ^ s)) * ‖V - L‖ * ‖a‖ := by
  let K := (1 + 2 * |s|) * ε ^ s
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let R := regularizedRadialFlux (E := E) s ε
  let b := R (V a) - R (L a)
  have hEq : regularizedFactoredFlux s ε δ V a - regularizedFactoredFlux s ε δ L a =
      V.adjoint b + (V - L).adjoint (R (L a)) := by
    simp only [regularizedFactoredFlux, b, map_sub, sub_apply]
    abel
  have hB := regularizedRadialFlux_norm_sub_le hε hs (L a) (V a)
  change ‖b‖ ≤ K * ‖V a - L a‖ at hB
  have hB' : ‖b‖ ≤ K * (‖V - L‖ * ‖a‖) :=
    hB.trans (mul_le_mul_of_nonneg_left ((V - L).le_opNorm a) hK)
  have hR := regularizedRadialFlux_norm_sub_le hε hs (0 : E) (L a)
  have hR' : ‖R (L a)‖ ≤ K * (M * ‖a‖) := by
    change ‖R (L a) - R 0‖ ≤ K * ‖L a - 0‖ at hR
    have h0 : R 0 = 0 := by simp [R, regularizedRadialFlux]
    rw [h0, sub_zero, sub_zero] at hR
    exact hR.trans (mul_le_mul_of_nonneg_left
      ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) hK)
  have h₁ := V.adjoint.le_opNorm b
  have h₂ := (V - L).adjoint.le_opNorm (R (L a))
  rw [LinearIsometryEquiv.norm_map] at h₁ h₂
  rw [hEq]
  calc
    _ ≤ ‖V.adjoint b‖ + ‖(V - L).adjoint (R (L a))‖ := norm_add_le _ _
    _ ≤ M * (K * (‖V - L‖ * ‖a‖)) + ‖V - L‖ * (K * (M * ‖a‖)) := by
      exact add_le_add (h₁.trans ((mul_le_mul_of_nonneg_right hV (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hB' hM))) (h₂.trans (mul_le_mul_of_nonneg_left hR' (norm_nonneg _)))
    _ = _ := by dsimp [K]; ring

end PLaplaceGenus

#print axioms PLaplaceGenus.regularizedFactoredFlux_strong_monotone
#print axioms PLaplaceGenus.regularizedFactoredFlux_norm_sub_le
#print axioms PLaplaceGenus.regularizedFactoredFlux_factor_sub_le
