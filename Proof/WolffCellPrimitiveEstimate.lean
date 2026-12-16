import Proof.WolffCellL1L2

open Filter Set MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

/-- Uniform control of a two-mode variation-of-parameters expression. -/
theorem variation_expression_bound (T K : ℝ) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (F k₁ k₂ w v : ℝ → ℝ) (hF : Continuous F)
    (hk₁ : ∀ s ∈ Icc 0 T, |k₁ s| ≤ K)
    (hk₂ : ∀ s ∈ Icc 0 T, |k₂ s| ≤ K)
    (hw : ∀ s ∈ Icc 0 T, |w s| ≤ K)
    (hv : ∀ s ∈ Icc 0 T, |v s| ≤ K)
    (s : ℝ) (hs : s ∈ Icc 0 T) :
    |(∫ t in (0 : ℝ)..s, k₁ t * F t) * w s +
      (∫ t in (0 : ℝ)..s, k₂ t * F t) * v s| ≤
      2 * K ^ 2 * ∫ t in (0 : ℝ)..T, |F t| := by
  let L := ∫ t in (0 : ℝ)..T, |F t|
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg hT (fun _ _ => abs_nonneg _)
  have h₁ := interval_primitive_bound T K hK k₁ F hF hk₁ s hs
  have h₂ := interval_primitive_bound T K hK k₂ F hF hk₂ s hs
  have h₁' : |(∫ t in (0 : ℝ)..s, k₁ t * F t) * w s| ≤ K * L * K := by
    rw [abs_mul]
    exact mul_le_mul h₁ (hw s hs) (abs_nonneg _) (mul_nonneg hK hL)
  have h₂' : |(∫ t in (0 : ℝ)..s, k₂ t * F t) * v s| ≤ K * L * K := by
    rw [abs_mul]
    exact mul_le_mul h₂ (hv s hs) (abs_nonneg _) (mul_nonneg hK hL)
  calc
    _ ≤ |(∫ t in (0 : ℝ)..s, k₁ t * F t) * w s| +
        |(∫ t in (0 : ℝ)..s, k₂ t * F t) * v s| := abs_add_le _ _
    _ ≤ K * L * K + K * L * K := add_le_add h₁' h₂'
    _ = 2 * K ^ 2 * L := by ring

/-- Continuous kernels and modes admit a common bound on a compact period. -/
theorem continuous_four_common_bound (T : ℝ) (k₁ k₂ w v : ℝ → ℝ)
    (h₁ : Continuous k₁) (h₂ : Continuous k₂)
    (hw : Continuous w) (hv : Continuous v) :
    ∃ K ≥ 0, ∀ s ∈ Icc 0 T,
      |k₁ s| ≤ K ∧ |k₂ s| ≤ K ∧ |w s| ≤ K ∧ |v s| ≤ K := by
  let f : ℝ → ℝ := fun s => |k₁ s| + |k₂ s| + |w s| + |v s|
  have hf : Continuous f := ((h₁.abs.add h₂.abs).add hw.abs).add hv.abs
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 0 K, le_max_left _ _, fun s hs => ?_⟩
  have h := (hK s hs).trans (le_max_right 0 K)
  have hf0 : 0 ≤ f s := by dsimp [f]; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hf0] at h
  dsimp [f] at h
  have h1 := abs_nonneg (k₁ s)
  have h2 := abs_nonneg (k₂ s)
  have h3 := abs_nonneg (w s)
  have h4 := abs_nonneg (v s)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Period-uniform L¹ bound, with the constant independent of the forcing. -/
theorem variation_expression_uniform_bound (T : ℝ) (hT : 0 ≤ T)
    (k₁ k₂ w v : ℝ → ℝ) (h₁ : Continuous k₁) (h₂ : Continuous k₂)
    (hw : Continuous w) (hv : Continuous v) :
    ∃ C ≥ 0, ∀ (F : ℝ → ℝ), Continuous F → ∀ s ∈ Icc 0 T,
      |(∫ t in (0 : ℝ)..s, k₁ t * F t) * w s +
       (∫ t in (0 : ℝ)..s, k₂ t * F t) * v s| ≤
       C * ∫ t in (0 : ℝ)..T, |F t| := by
  obtain ⟨K, hK, hbound⟩ := continuous_four_common_bound T k₁ k₂ w v h₁ h₂ hw hv
  refine ⟨2 * K ^ 2, by positivity, fun F hF s hs => ?_⟩
  exact variation_expression_bound T K hT hK F k₁ k₂ w v hF
    (fun t ht => (hbound t ht).1) (fun t ht => (hbound t ht).2.1)
    (fun t ht => (hbound t ht).2.2.1) (fun t ht => (hbound t ht).2.2.2) s hs

/-- The uncorrected Wolff variation solution is uniformly controlled by
its forcing; the constant depends only on the exponent. -/
theorem wolff_variation_uniform_bound {p : ℝ} (hp : 1 < p) :
    ∃ C ≥ 0, ∀ (F : ℝ → ℝ), Continuous F → ∀ s ∈ Icc 0 (period p),
      |(∫ t in (0 : ℝ)..s, (cellWeight hp t * velocity hp t / (p - 1)) * F t) * profile hp s +
       (∫ t in (0 : ℝ)..s, (-(cellWeight hp t * profile hp t) / (p - 1)) * F t) * velocity hp s| ≤
       C * ∫ t in (0 : ℝ)..(period p), |F t| := by
  apply variation_expression_uniform_bound (period p) (period_pos hp).le
  · exact ((cellWeight_smooth hp).continuous.mul (velocity_smooth hp).continuous).div_const _
  · exact ((cellWeight_smooth hp).continuous.mul (profile_smooth hp).continuous).neg.div_const _
  · exact (profile_smooth hp).continuous
  · exact (velocity_smooth hp).continuous

#print axioms wolff_variation_uniform_bound
#print axioms variation_expression_uniform_bound
#print axioms continuous_four_common_bound
#print axioms variation_expression_bound
end PLaplaceGenus.Wolff
