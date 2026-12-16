import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import CauchyTransformModulus

open MeasureTheory Set Metric Function

namespace PLaplaceGenus

/-- Bounded measurable data supported in `closedBall c R`, with bound `K`. -/
def cauchyFamily (c : ℂ) (R K : ℝ) : Set (ℂ → ℂ) :=
  {f | AEStronglyMeasurable f volume ∧ (∀ w, ‖f w‖ ≤ K) ∧ support f ⊆ closedBall c R}

theorem exists_small_modulus {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ h : ℝ, 0 < h → h < δ → h * (1 + |Real.log h|) < ε := by
  have hc : ContinuousAt (fun x : ℝ => x * Real.log x) 0 := Real.continuous_mul_log.continuousAt
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ1, hδ1, hd⟩ := hc (ε / 2) (by linarith)
  refine ⟨min (min δ1 (ε / 2)) (1 / 2), by positivity, min_le_right _ _, fun h h0 hlt => ?_⟩
  have hl1 : h < δ1 := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hl2 : h < ε / 2 := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have := hd (x := h) (by simpa [Real.dist_eq, abs_of_pos h0] using hl1)
  simp only [Real.dist_eq, Real.log_zero, sub_zero, mul_zero] at this
  have e : h * (1 + |Real.log h|) = h + |h * Real.log h| := by
    rw [abs_mul, abs_of_pos h0]; ring
  rw [e]; linarith

/-- **Uniform modulus of continuity.** -/
theorem cauchyFamily_uniform {c : ℂ} {R K M : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f ∈ cauchyFamily c R K, ∀ z z' : ℂ, ‖z - c‖ ≤ M → dist z z' < δ →
      dist (TauCeti.cauchyTransform f z) (TauCeti.cauchyTransform f z') < ε := by
  set C := |Real.pi⁻¹ * K * cauchyModulusConst R M| with hC
  have hC0 : 0 ≤ C := abs_nonneg _
  obtain ⟨δ, hδ, hδ2, hmod⟩ := exists_small_modulus (div_pos hε (show 0 < C + 1 by linarith))
  refine ⟨δ, hδ, fun f hf z z' hz hd => ?_⟩
  obtain ⟨hm, hK, hs⟩ := hf
  by_cases hzz : z = z'
  · subst hzz; simpa using hε
  · have h0 : 0 < ‖z - z'‖ := norm_pos_iff.2 (sub_ne_zero.2 hzz)
    have hlt : ‖z - z'‖ < δ := by rwa [dist_eq_norm] at hd
    have := norm_cauchyTransform_sub_le hm hK hs hR hz rfl h0 (by linarith)
    rw [dist_eq_norm]
    refine this.trans_lt ?_
    have hω := hmod _ h0 hlt
    have hω0 : 0 ≤ ‖z - z'‖ * (1 + |Real.log ‖z - z'‖|) := by positivity
    calc Real.pi⁻¹ * K * cauchyModulusConst R M * ‖z - z'‖ * (1 + |Real.log ‖z - z'‖|)
        = (Real.pi⁻¹ * K * cauchyModulusConst R M) *
            (‖z - z'‖ * (1 + |Real.log ‖z - z'‖|)) := by ring
      _ ≤ C * (‖z - z'‖ * (1 + |Real.log ‖z - z'‖|)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hω0
      _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hω.le hC0
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith

/-- **Equicontinuity.** The Cauchy transforms of data in `cauchyFamily c R K` form an
equicontinuous family on all of `ℂ`. -/
theorem cauchyFamily_equicontinuous (c : ℂ) {R K : ℝ} (hR : 0 < R) :
    Equicontinuous (fun f : cauchyFamily c R K => TauCeti.cauchyTransform f.1) := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := cauchyFamily_uniform (c := c) (R := R) (K := K) (M := ‖x - c‖) hR hε
  exact ⟨δ, hδ, fun y hy f => h f.1 f.2 x y le_rfl (by simpa [dist_comm] using hy)⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.kernel_integral_le
#print axioms PLaplaceGenus.norm_cauchyTransform_sub_le
#print axioms PLaplaceGenus.cauchyFamily_uniform
#print axioms PLaplaceGenus.cauchyFamily_equicontinuous
