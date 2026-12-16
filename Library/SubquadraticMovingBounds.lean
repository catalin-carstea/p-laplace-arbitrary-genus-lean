import SubquadraticCoercivity

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PLaplaceGenus

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Subquadratic Bregman control and bounded endpoint norms together give a
uniform Lp bound on the moving variations near zero scale. -/
theorem exists_eventually_norm_le_subquadratic_variations
    (hp : 1 < p) (hp₂ : p < 2) (a : Lp Plane p μ)
    (b : ℝ → Lp Plane p μ) {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      (∫ x, scaledBregman p.toReal 1 (WithLp.ofLp (a x)) (WithLp.ofLp (b t x)) t ∂μ) ≤ M ∧
      ‖a‖ + ‖a + t • b t‖ ≤ L) :
    ∃ K ≥ 0, ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖b t‖ ≤ K := by
  have hpTop : p ≠ ⊤ := ne_of_lt (hp₂.trans ENNReal.ofNat_lt_top)
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpR0 := ENNReal.toReal_pos hp0 hpTop
  have hp₂R : p.toReal < 2 := by
    simpa only [ENNReal.toReal_ofNat] using
      ENNReal.toReal_strict_mono (by simp : (2 : ℝ≥0∞) ≠ ⊤) hp₂
  obtain ⟨C, hC, hcoer⟩ := exists_subquadratic_scaledBregmanLp_coercivity hp hp₂
  let Kp := (C * M) ^ (p.toReal / 2) * (L ^ p.toReal) ^ ((2 - p.toReal) / 2)
  have hKp : 0 ≤ Kp :=
    mul_nonneg (Real.rpow_nonneg (mul_nonneg hC.le hM) _)
      (Real.rpow_nonneg (Real.rpow_nonneg hL _) _)
  refine ⟨Kp ^ p.toReal⁻¹, Real.rpow_nonneg hKp _, ?_⟩
  filter_upwards [hbound, self_mem_nhdsWithin] with t hbt (ht : t ∈ ({0} : Set ℝ)ᶜ)
  have ht0 : t ≠ 0 := ht
  obtain ⟨_, hWI, hWF, hcoert⟩ := hcoer a (b t) t ht0
  let D (x : X) := ‖a x‖ + ‖a x + t • b t x‖
  let W (x : X) := D x ^ (p.toReal - 2) * ‖b t x‖ ^ (2 : ℕ)
  let F (x : X) := scaledBregman p.toReal 1 (WithLp.ofLp (a x)) (WithLp.ofLp (b t x)) t
  have hD0 : 0 ≤ ∫ x, D x ^ p.toReal ∂μ := integral_nonneg fun _ =>
    Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _
  have hF0 : 0 ≤ C * (∫ x, F x ∂μ) := by
    have hW0 : 0 ≤ ∫ x, W x ∂μ := integral_nonneg fun _ =>
      mul_nonneg (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _) (sq_nonneg _)
    exact hW0.trans hWF
  have hD : ∫ x, D x ^ p.toReal ∂μ ≤ L ^ p.toReal :=
    (integral_endpoint_norm_sum_rpow_le hp0 hpTop a (b t) t).trans
      (Real.rpow_le_rpow (add_nonneg (norm_nonneg _) (norm_nonneg _)) hbt.2 hpR0.le)
  have hlarge : ‖b t‖ ^ p.toReal ≤ Kp := hcoert.trans
    (mul_le_mul (Real.rpow_le_rpow hF0 (mul_le_mul_of_nonneg_left hbt.1 hC.le) (by linarith))
      (Real.rpow_le_rpow hD0 hD (by linarith)) (Real.rpow_nonneg hD0 _)
      (Real.rpow_nonneg (mul_nonneg hC.le hM) _))
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hlarge (inv_nonneg.mpr hpR0.le)
  rwa [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hpR0.ne', Real.rpow_one] at h

/-- If the subquadratic remainders remain bounded, the Lp mass of the
moving variations on the critical set tends to zero. -/
theorem tendsto_integral_on_zero_background_of_bounded_scaledBregman
    (hp : 1 < p) (hp₂ : p < 2) (a : Lp Plane p μ) (b : ℝ → Lp Plane p μ)
    {M : ℝ} (hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      (∫ x, scaledBregman p.toReal 1 (WithLp.ofLp (a x)) (WithLp.ofLp (b t x)) t ∂μ) ≤ M) :
    Tendsto (fun t : ℝ => ∫ x in {x | a x = 0}, ‖b t x‖ ^ p.toReal ∂μ) (𝓝[≠] 0) (𝓝 0) := by
  have hp₂R : p.toReal < 2 := by
    simpa only [ENNReal.toReal_ofNat] using
      ENNReal.toReal_strict_mono (by simp : (2 : ℝ≥0∞) ≠ ⊤) hp₂
  have he : 0 < 2 - p.toReal := sub_pos.mpr hp₂R
  have hpow : Tendsto (fun t : ℝ => |t| ^ (2 - p.toReal)) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => |t| ^ (2 - p.toReal)) 0 :=
      continuous_abs.continuousAt.rpow_const (Or.inr he.le)
    simpa [Real.zero_rpow he.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hupper : Tendsto (fun t : ℝ => (p.toReal / 2) * M * |t| ^ (2 - p.toReal)) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (p.toReal / 2) * M)).mul hpow
  apply squeeze_zero' ?_ ?_ hupper
  · exact Eventually.of_forall fun _ => integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  · filter_upwards [hbound, self_mem_nhdsWithin] with t hbt (ht : t ∈ ({0} : Set ℝ)ᶜ)
    have h := integral_on_zero_background_rpow_le_scaledBregman hp hp₂ a (b t) ht
    calc
      _ ≤ _ := h
      _ ≤ (p.toReal / 2) * |t| ^ (2 - p.toReal) * M :=
        mul_le_mul_of_nonneg_left hbt (by positivity)
      _ = _ := by ring

#print axioms PLaplaceGenus.exists_eventually_norm_le_subquadratic_variations
#print axioms PLaplaceGenus.tendsto_integral_on_zero_background_of_bounded_scaledBregman
end PLaplaceGenus
