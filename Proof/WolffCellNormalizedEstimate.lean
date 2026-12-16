import Proof.WolffCellProjectionEstimate

open Filter Set MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

/-- The inverse-Gram correction preserves a uniform C¹ estimate. -/
theorem normalized_C1_bound {p : ℝ} (hp : 1 < p) :
    ∃ C ≥ 0, ∀ (u : ℝ → ℝ) (L : ℝ), 0 ≤ L →
      Differentiable ℝ u →
      (∀ s ∈ Icc 0 (period p), |u s| ≤ L ∧ |deriv u s| ≤ L) →
      ∀ s ∈ Icc 0 (period p),
      |normalized hp u s| ≤ C * L ∧ |deriv (normalized hp u) s| ≤ C * L := by
  have ha : Continuous (acceleration hp) := by
    have he : deriv (velocity hp) = acceleration hp := funext fun s => (velocity_hasDerivAt hp s).deriv
    rw [← he]
    exact (contDiff_infty_iff_deriv.mp ((velocity_smooth hp).of_le le_top)).2.continuous
  obtain ⟨K, hK, hb⟩ := continuous_four_common_bound (period p) (profile hp) (velocity hp) (acceleration hp) (fun _ => 0)
    (profile_smooth hp).continuous (velocity_smooth hp).continuous ha continuous_const
  obtain ⟨P, hP, hproj⟩ := projection_coefficients_uniform_bound hp
  refine ⟨1 + 2 * P * K, by positivity, fun u L hL hu hbound s hs => ?_⟩
  obtain ⟨hA, hB⟩ := hproj u L hL (fun t ht => (hbound t ht).1)
  have hAprod (a : ℝ) (ha : |a| ≤ K) : |projectionA hp u * a| ≤ (P * L) * K := by
    rw [abs_mul]
    exact mul_le_mul hA ha (abs_nonneg _) (mul_nonneg hP hL)
  have hBprod (a : ℝ) (ha : |a| ≤ K) : |projectionB hp u * a| ≤ (P * L) * K := by
    rw [abs_mul]
    exact mul_le_mul hB ha (abs_nonneg _) (mul_nonneg hP hL)
  have htri (a b c : ℝ) : |a - b - c| ≤ |a| + |b| + |c| := by
    calc
      _ ≤ |a - b| + |c| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (a - b) (-c)
      _ ≤ |a| + |b| + |c| := by
        have hh : |a - b| ≤ |a| + |b| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
        linarith
  have hd : deriv (normalized hp u) s = deriv u s - projectionA hp u * velocity hp s - projectionB hp u * acceleration hp s := by
    have h := (((hu s).hasDerivAt.sub ((profile_hasDerivAt hp s).const_mul (projectionA hp u))).sub
      ((velocity_hasDerivAt hp s).const_mul (projectionB hp u))).deriv
    exact h
  constructor
  · calc
      |normalized hp u s| ≤ |u s| + |projectionA hp u * profile hp s| + |projectionB hp u * velocity hp s| := htri _ _ _
      _ ≤ L + (P * L) * K + (P * L) * K := add_le_add (add_le_add (hbound s hs).1 (hAprod _ (hb s hs).1)) (hBprod _ (hb s hs).2.1)
      _ = (1 + 2 * P * K) * L := by ring
  · rw [hd]
    calc
      _ ≤ |deriv u s| + |projectionA hp u * velocity hp s| + |projectionB hp u * acceleration hp s| := htri _ _ _
      _ ≤ L + (P * L) * K + (P * L) * K := add_le_add (add_le_add (hbound s hs).2 (hAprod _ (hb s hs).2.1)) (hBprod _ (hb s hs).2.2.1)
      _ = (1 + 2 * P * K) * L := by ring

#print axioms normalized_C1_bound
end PLaplaceGenus.Wolff
