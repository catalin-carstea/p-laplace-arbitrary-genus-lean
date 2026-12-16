import HolderExtension
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

noncomputable section

open Filter Set MeasureTheory Metric ContinuousLinearMap
open scoped Convolution ContDiff NNReal Topology

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniform smooth approximation on a chart core preserves both the
Hölder constant and the uniform bound of the data. -/
theorem exists_smooth_holder_approximation_on
    {s : Set E} {C α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα₁ : (α : ℝ) ≤ 1)
    {f : E → ℝ} (hf : HolderOnWith C α f s) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x ∈ s, |f x| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HolderWith C α g ∧
      (∀ x, |g x| ≤ B) ∧ ∀ x ∈ s, dist (g x) (f x) < ε := by
  obtain ⟨u, hu, hueq, huB⟩ := exists_bounded_holder_extension hα hα₁ hf hB hb
  have hu' := (holderOnWith_iff_dist_le.mp (holderOnWith_univ.mpr hu))
  have huc : Continuous u := hu.continuous (by exact_mod_cast hα)
  let ψ (r : ℝ) := (C : ℝ) * r ^ (α : ℝ)
  have hψ : ContinuousAt ψ 0 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hα.le))
  have hz : ψ 0 = 0 := by simp [ψ, Real.zero_rpow hα.ne']
  have hδ' : {r : ℝ | ψ r < ε} ∈ 𝓝 (0 : ℝ) :=
    hψ.eventually (p := fun r => r < ε) (isOpen_Iio.mem_nhds (show ψ 0 < ε by rwa [hz]))
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hδ'
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hsmall : (C : ℝ) * δ ^ (α : ℝ) < ε := by
    apply hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hδ.le]
    exact half_lt_self hr
  borelize E
  let ρ : ContDiffBump (0 : E) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let g := ρ.normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] u
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · exact ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed huc.locallyIntegrable
  · rw [← holderOnWith_univ, holderOnWith_iff_dist_le]
    intro x _ y _
    apply ρ.dist_normed_convolution_le_of_dist_sub_le huc
    intro t _
    simpa only [dist_sub_right] using hu' (x - t) (mem_univ _) (y - t) (mem_univ _)
  · intro x
    have hb' (y : E) : ‖u y‖ ≤ B := huB y
    simpa only [Real.norm_eq_abs] using ρ.norm_normed_convolution_le (μ := Measure.addHaar) (.of_forall hb') x
  · intro x hx
    rw [← hueq hx]
    refine (ρ.dist_normed_convolution_le huc.aestronglyMeasurable
      (fun y hy => (hu' y (mem_univ _) x (mem_univ _)).trans ?_)).trans_lt hsmall
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (dist_nonneg) (Metric.mem_ball.mp hy).le α.coe_nonneg) C.coe_nonneg

#print axioms exists_smooth_holder_approximation_on

end PLaplaceGenus
