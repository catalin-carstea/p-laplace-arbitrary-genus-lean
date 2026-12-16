import NaturalTraceGraphContinuity

open Function

noncomputable section

namespace PLaplaceGenus

/-- The variation in the trace parameter admits a linear majorant in the
natural normal value. On finite measure sets it can therefore be estimated
in L² without assuming boundedness of the gradient. -/
theorem naturalTraceGraph_parameter_linear_growth {s : ℝ} (hs : 0 ≤ s) {B b c : ℝ}
    (hB : 0 ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) (z : ℝ) :
    |naturalTraceGraph hs b z - naturalTraceGraph hs c z| ≤
      ((1 + s / 2) * (1 + s) * (2 + 2 * B) ^ s) * (1 + |z|) * |b - c| := by
  let β := 1 / (s + 1)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hZ : 1 ≤ 1 + |z| := by linarith [abs_nonneg z]
  have h₁ : |z| ^ β ≤ (1 + |z|) ^ β :=
    Real.rpow_le_rpow (abs_nonneg _) (by linarith) hβ
  have h₂ : 1 ≤ (1 + |z|) ^ β := by
    calc
      1 = (1 : ℝ) ^ β := (Real.one_rpow β).symm
      _ ≤ _ := Real.rpow_le_rpow zero_le_one hZ hβ
  have hbase : 2 * |z| ^ β + 2 * B ≤ (2 + 2 * B) * (1 + |z|) ^ β := by
    nlinarith [mul_le_mul_of_nonneg_left h₂ hB]
  have hβs : β * s ≤ 1 := by
    dsimp [β]
    have hs₁ : 0 < s + 1 := by linarith
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_le_one hs₁).2 (by linarith)
  have hG : (2 * |z| ^ β + 2 * B) ^ s ≤ (2 + 2 * B) ^ s * (1 + |z|) := by
    calc
      _ ≤ ((2 + 2 * B) * (1 + |z|) ^ β) ^ s :=
        Real.rpow_le_rpow (by positivity) hbase hs
      _ = (2 + 2 * B) ^ s * (1 + |z|) ^ (β * s) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hZ hβs)
        (by positivity)
  have h := naturalTraceGraph_parameter_bound_on hs hb hc z
  calc
    _ ≤ (1 + s / 2) * ((1 + s) * (2 * |z| ^ β + 2 * B) ^ s * |b - c|) := h
    _ ≤ (1 + s / 2) * ((1 + s) * ((2 + 2 * B) ^ s * (1 + |z|)) * |b - c|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hG (by positivity)) (abs_nonneg _)) (by positivity)
    _ = _ := by ring

end PLaplaceGenus

#print axioms PLaplaceGenus.naturalTraceGraph_parameter_linear_growth
