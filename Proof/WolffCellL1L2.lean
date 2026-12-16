import Proof.WolffCellH2Reduction

open Filter Set MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

/-- The interval Cauchy--Schwarz estimate used by the variation primitives. -/
theorem interval_L1_sq_le_L2 (T : ℝ) (hT : 0 < T) (F : ℝ → ℝ) (hF : Continuous F) :
    (∫ s in (0 : ℝ)..T, |F s|) ^ 2 ≤ T * ∫ s in (0 : ℝ)..T, F s ^ 2 := by
  let L := ∫ s in (0 : ℝ)..T, |F s|
  let c := L / T
  have hi : IntervalIntegrable (fun s => |F s|) volume 0 T := hF.abs.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s => F s ^ 2) volume 0 T := (hF.pow 2).intervalIntegrable _ _
  have hconst : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume 0 T := continuous_const.intervalIntegrable _ _
  have hlin : IntervalIntegrable (fun s => 2 * c * |F s|) volume 0 T := hi.const_mul _
  have hnon : 0 ≤ ∫ s in (0 : ℝ)..T, (|F s| - c) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le (fun _ _ => sq_nonneg _)
  have he : (∫ s in (0 : ℝ)..T, (|F s| - c) ^ 2) =
      (∫ s in (0 : ℝ)..T, F s ^ 2) - 2 * c * L + c ^ 2 * T := by
    have heq : (fun s => (|F s| - c) ^ 2) = (fun s => F s ^ 2 - 2 * c * |F s| + c ^ 2) := by
      funext s
      nlinarith [sq_abs (F s)]
    rw [heq, intervalIntegral.integral_add (hi2.sub hlin) hconst, intervalIntegral.integral_sub hi2 hlin,
      intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    change _ = _
    ring
  rw [he] at hnon
  dsimp [c] at hnon
  have hn : T ≠ 0 := hT.ne'
  have hres : 0 ≤ T * ((∫ s in (0 : ℝ)..T, F s ^ 2) - 2 * (L / T) * L + (L / T) ^ 2 * T) :=
    mul_nonneg hT.le hnon
  field_simp at hres
  change L ^ 2 ≤ _
  nlinarith

/-- A variation primitive is uniformly bounded by the L¹ forcing norm when
its kernel is bounded on the period. -/
theorem interval_primitive_bound (T K : ℝ) (hK : 0 ≤ K)
    (k F : ℝ → ℝ) (hF : Continuous F)
    (hbound : ∀ s ∈ Icc 0 T, |k s| ≤ K) (s : ℝ) (hs : s ∈ Icc 0 T) :
    |∫ t in (0 : ℝ)..s, k t * F t| ≤ K * ∫ t in (0 : ℝ)..T, |F t| := by
  have hci : IntervalIntegrable (fun t => K * |F t|) volume 0 s :=
    (continuous_const.mul hF.abs).intervalIntegrable _ _
  have hsmall : |∫ t in (0 : ℝ)..s, k t * F t| ≤ ∫ t in (0 : ℝ)..s, K * |F t| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hs.1
      (Filter.Eventually.of_forall (fun t ht => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hbound t ⟨ht.1.le, ht.2.trans hs.2⟩) (abs_nonneg _))) hci
    simpa only [Real.norm_eq_abs] using h
  have hmono : (∫ t in (0 : ℝ)..s, |F t|) ≤ ∫ t in (0 : ℝ)..T, |F t| :=
    intervalIntegral.integral_mono_interval (le_refl 0) hs.1 hs.2
      (Filter.Eventually.of_forall fun t => abs_nonneg (F t)) (hF.abs.intervalIntegrable _ _)
  calc
    _ ≤ ∫ t in (0 : ℝ)..s, K * |F t| := hsmall
    _ = K * ∫ t in (0 : ℝ)..s, |F t| := intervalIntegral.integral_const_mul _ _
    _ ≤ K * ∫ t in (0 : ℝ)..T, |F t| := mul_le_mul_of_nonneg_left hmono hK

#print axioms interval_primitive_bound
#print axioms interval_L1_sq_le_L2
end PLaplaceGenus.Wolff
