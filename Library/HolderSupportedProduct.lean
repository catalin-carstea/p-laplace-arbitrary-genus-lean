import TauCeti.Topology.MetricSpace.Holder

open Set Metric
open scoped NNReal

namespace PLaplaceGenus

/-- A bounded function which is Hölder on the support of a bounded Hölder
weight can be multiplied by that weight on the entire domain. -/
theorem holderOnWith_supported_mul
    {E : Type*} [MetricSpace E] {K S : Set E}
    {α P Q B : ℝ≥0} {w g : E → ℝ}
    (hw : HolderOnWith P α w K) (hgb : ∀ x ∈ K, |g x| ≤ B)
    (hwb : ∀ x ∈ K, |w x| ≤ 1) (hs : ∀ x ∈ K, w x ≠ 0 → x ∈ S)
    (hg : HolderOnWith Q α g S) :
    HolderOnWith (P * B + Q) α (fun x => w x * g x) K := by
  rw [holderOnWith_iff_dist_le] at hw hg ⊢
  intro x hx y hy
  let d := dist x y ^ (α : ℝ)
  have hd : 0 ≤ d := Real.rpow_nonneg dist_nonneg _
  have hweight : |w x - w y| ≤ (P : ℝ) * d := by
    simpa only [Real.dist_eq] using hw x hx y hy
  have hleft : |(w x - w y) * g y| ≤ (P : ℝ) * (B : ℝ) * d := by
    rw [abs_mul, mul_right_comm (P : ℝ)]
    exact mul_le_mul hweight (hgb y hy) (abs_nonneg _) (mul_nonneg P.coe_nonneg hd)
  have hright : |(w x - w y) * g x| ≤ (P : ℝ) * (B : ℝ) * d := by
    rw [abs_mul, mul_right_comm (P : ℝ)]
    exact mul_le_mul hweight (hgb x hx) (abs_nonneg _) (mul_nonneg P.coe_nonneg hd)
  rw [Real.dist_eq, NNReal.coe_add, NNReal.coe_mul, add_mul]
  change |w x * g x - w y * g y| ≤ (P : ℝ) * (B : ℝ) * d + (Q : ℝ) * d
  by_cases hzx : w x = 0
  · calc
      _ = |(w x - w y) * g y| := by simp only [hzx, zero_mul, zero_sub, neg_mul]
      _ ≤ _ := hleft.trans (le_add_of_nonneg_right (mul_nonneg Q.coe_nonneg hd))
  by_cases hzy : w y = 0
  · calc
      _ = |(w x - w y) * g x| := by simp only [hzy, zero_mul, sub_zero]
      _ ≤ _ := hright.trans (le_add_of_nonneg_right (mul_nonneg Q.coe_nonneg hd))
  have hdiff : |g x - g y| ≤ (Q : ℝ) * d := by
    simpa only [Real.dist_eq] using hg x (hs x hx hzx) y (hs y hy hzy)
  have hgain : |w x * (g x - g y)| ≤ (Q : ℝ) * d := by
    rw [abs_mul, ← one_mul ((Q : ℝ) * d)]
    exact mul_le_mul (hwb x hx) hdiff (abs_nonneg _) zero_le_one
  rw [show w x * g x - w y * g y = (w x - w y) * g y + w x * (g x - g y) by ring]
  exact (abs_add_le _ _).trans (add_le_add hleft hgain)

#print axioms holderOnWith_supported_mul

end PLaplaceGenus
