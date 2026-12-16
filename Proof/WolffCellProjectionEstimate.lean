import Proof.WolffCellVariationEstimate

open Filter Set MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

/-- A weighted moment is bounded by the uniform bound on its first factor. -/
theorem cellPair_uniform_bound {p : ℝ} (hp : 1 < p) (v : ℝ → ℝ) (hv : Continuous v) :
    ∃ C ≥ 0, ∀ (u : ℝ → ℝ) (L : ℝ), 0 ≤ L →
      (∀ s ∈ Icc 0 (period p), |u s| ≤ L) → |cellPair hp u v| ≤ C * L := by
  let g : ℝ → ℝ := fun s => cellWeight hp s * v s
  have hg : Continuous g := (cellWeight_smooth hp).continuous.mul hv
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := period p)).exists_bound_of_continuousOn hg.continuousOn
  let M := max 0 K
  have hM : 0 ≤ M := le_max_left _ _
  refine ⟨M * period p, mul_nonneg hM (period_pos hp).le, fun u L hL hu => ?_⟩
  have hm : ∀ s ∈ Icc 0 (period p), |g s| ≤ M := fun s hs => by
    simpa only [Real.norm_eq_abs] using (hK s hs).trans (le_max_right 0 K)
  have hi : IntervalIntegrable (fun _ : ℝ => M * L) volume 0 (period p) := continuous_const.intervalIntegrable _ _
  have hb : |cellPair hp u v| ≤ ∫ _ in (0 : ℝ)..period p, M * L := by
    unfold cellPair
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := fun s => cellWeight hp s * u s * v s) (period_pos hp).le
      (Filter.Eventually.of_forall (fun s hs => by
        rw [Real.norm_eq_abs]
        have he : cellWeight hp s * u s * v s = g s * u s := by dsimp [g]; ring
        rw [he, abs_mul]
        exact mul_le_mul (hm s ⟨hs.1.le, hs.2⟩) (hu s ⟨hs.1.le, hs.2⟩) (abs_nonneg _) hM)) hi
    simpa only [Real.norm_eq_abs] using h
  calc
    _ ≤ ∫ _ in (0 : ℝ)..period p, M * L := hb
    _ = (M * period p) * L := by simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring

/-- Both inverse-Gram coefficients are bounded by the uniform norm of the input. -/
theorem projection_coefficients_uniform_bound {p : ℝ} (hp : 1 < p) :
    ∃ C ≥ 0, ∀ (u : ℝ → ℝ) (L : ℝ), 0 ≤ L →
      (∀ s ∈ Icc 0 (period p), |u s| ≤ L) →
      |projectionA hp u| ≤ C * L ∧ |projectionB hp u| ≤ C * L := by
  obtain ⟨C₁, hC₁, hb₁⟩ := cellPair_uniform_bound hp (profile hp) (profile_smooth hp).continuous
  obtain ⟨C₂, hC₂, hb₂⟩ := cellPair_uniform_bound hp (velocity hp) (velocity_smooth hp).continuous
  let D := gramDet hp
  have hD : 0 < D := gram_det_pos hp
  let A := (C₁ * |cellPair hp (velocity hp) (velocity hp)| + C₂ * |cellPair hp (profile hp) (velocity hp)|) / D
  let B := (C₂ * |cellPair hp (profile hp) (profile hp)| + C₁ * |cellPair hp (profile hp) (velocity hp)|) / D
  have hA : 0 ≤ A := div_nonneg (add_nonneg (mul_nonneg hC₁ (abs_nonneg _)) (mul_nonneg hC₂ (abs_nonneg _))) hD.le
  have hB : 0 ≤ B := div_nonneg (add_nonneg (mul_nonneg hC₂ (abs_nonneg _)) (mul_nonneg hC₁ (abs_nonneg _))) hD.le
  refine ⟨max A B, le_trans hA (le_max_left _ _), fun u L hL hu => ?_⟩
  have h₁ := hb₁ u L hL hu
  have h₂ := hb₂ u L hL hu
  have haux (x y a b c d : ℝ) (hx : |x| ≤ c * L) (hy : |y| ≤ d * L) :
      |(x * a - y * b) / D| ≤ ((c * |a| + d * |b|) / D) * L := by
    rw [abs_div, abs_of_pos hD]
    apply (div_le_iff₀ hD).2
    calc
      |x * a - y * b| ≤ |x * a| + |y * b| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (x * a) (-(y * b))
      _ = |x| * |a| + |y| * |b| := by rw [abs_mul, abs_mul]
      _ ≤ (c * L) * |a| + (d * L) * |b| := add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _)) (mul_le_mul_of_nonneg_right hy (abs_nonneg _))
      _ = ((c * |a| + d * |b|) / D) * L * D := by field_simp
  have ha : |projectionA hp u| ≤ A * L := haux _ _ _ _ _ _ h₁ h₂
  have hb : |projectionB hp u| ≤ B * L := haux _ _ _ _ _ _ h₂ h₁
  exact ⟨ha.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL), hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hL)⟩

#print axioms projection_coefficients_uniform_bound
#print axioms cellPair_uniform_bound
end PLaplaceGenus.Wolff
