module

public import Mathlib.Analysis.Calculus.FDeriv.Basic

namespace PLaplaceGenus

open Asymptotics Filter
open scoped Topology

/-- A continuous choice of supporting functional is the strict Fréchet derivative.
The support inequality for both endpoints of an increment gives the two-sided bound. -/
public theorem hasStrictFDerivAt_of_continuous_support
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : X → ℝ} {L : X → X →L[ℝ] ℝ} {f : X}
    (hL : ContinuousAt L f)
    (hSupport : ∀ x y : X, L x (y - x) ≤ E y - E x) :
    HasStrictFDerivAt E (L f) f := by
  refine HasStrictFDerivAt.of_isLittleO (IsLittleO.of_bound fun ε hε => ?_)
  have hclose : ∀ᶠ x in 𝓝 f, ‖L x - L f‖ < ε := by
    have hball := hL.eventually (Metric.ball_mem_nhds (L f) hε)
    simpa only [Metric.mem_ball, dist_eq_norm] using hball
  have ha := (continuous_fst.continuousAt (x := (f, f))).eventually hclose
  have hb := (continuous_snd.continuousAt (x := (f, f))).eventually hclose
  filter_upwards [ha, hb] with z hz₁ hz₂
  have hb₁ := (L z.1 - L f).le_opNorm (z.1 - z.2)
  have hb₂ := (L z.2 - L f).le_opNorm (z.1 - z.2)
  have hb₁' : ‖(L z.1 - L f) (z.1 - z.2)‖ ≤ ε * ‖z.1 - z.2‖ :=
    hb₁.trans (mul_le_mul_of_nonneg_right hz₁.le (norm_nonneg _))
  have hb₂' : ‖(L z.2 - L f) (z.1 - z.2)‖ ≤ ε * ‖z.1 - z.2‖ :=
    hb₂.trans (mul_le_mul_of_nonneg_right hz₂.le (norm_nonneg _))
  have hlo := hSupport z.2 z.1
  have hhi := hSupport z.1 z.2
  rw [← neg_sub z.1 z.2, map_neg] at hhi
  simp only [Real.norm_eq_abs, sub_apply] at hb₁' hb₂' ⊢
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hb₂').1], by linarith [(abs_le.mp hb₁').2]⟩

/-- Supporting functionals for the unreduced energy descend through a bounded
linear right inverse, as soon as they annihilate the trace kernel. -/
public theorem hasStrictFDerivAt_reducedEnergy_of_continuous_support
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {tr : X →L[ℝ] Y} {R : Y →L[ℝ] X} (hR : ∀ y, tr (R y) = y)
    {E : X → ℝ} {u : Y → X} (hu : ∀ y, tr (u y) = y)
    {J : Y → X →L[ℝ] ℝ} {f : Y}
    (hJ : ContinuousAt (fun y => (J y).comp R) f)
    (hSupport : ∀ y x, J y (x - u y) ≤ E x - E (u y))
    (hKernel : ∀ y x, tr x = 0 → J y x = 0) :
    HasStrictFDerivAt (fun y => E (u y)) ((J f).comp R) f := by
  refine hasStrictFDerivAt_of_continuous_support hJ ?_
  intro y z
  have h := hSupport y (u z)
  have hk : tr ((u z - u y) - R (z - y)) = 0 := by simp [hu, hR]
  have heq := hKernel y _ hk
  simp only [map_sub, sub_eq_zero] at heq
  simpa only [ContinuousLinearMap.comp_apply, map_sub, ← heq] using h

end PLaplaceGenus
#print axioms PLaplaceGenus.hasStrictFDerivAt_of_continuous_support
#print axioms PLaplaceGenus.hasStrictFDerivAt_reducedEnergy_of_continuous_support
