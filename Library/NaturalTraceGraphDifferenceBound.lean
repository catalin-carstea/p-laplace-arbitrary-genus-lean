import NaturalTraceGraphLp

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace Gradient

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E]


/-- A near-zero shift of the shear graph is controlled by the difference
quotient of the ordinary normal coordinate and by a compactly supported
linear-growth weight. -/
theorem naturalTraceGraph_diffquot_le
    {s : ℝ} (hs : 0 ≤ s) {N B : E → ℝ}
    {M R : ℝ} (hM : 0 ≤ M) (hBM : ∀ x, |B x| ≤ M)
    (hBL : ∀ x y, |B y - B x| ≤ M * ‖y - x‖)
    (hR : tsupport B ⊆ closedBall (0 : E) R)
    {h : E} {t : ℝ} (ht : t ≠ 0) (ht₁ : |t| ≤ 1) (hNorm : ‖h‖ = |t|) (x : E) :
    let f := fun x => naturalTraceGraph hs (B x) (N x)
    let Q := fun x => t⁻¹ * (N (x + h) - N x)
    let W := (closedBall (0 : E) (R + 1)).indicator (fun x => 1 + |N x|)
    let A := (1 + s / 2) * (1 + s) * (2 + 2 * M) ^ s
    |t⁻¹ * (f (x + h) - f x)| ≤ (s / 2) * |Q x| + (A * M) * W x := by
  intro f Q W A
  let D := A * M
  let K := closedBall (0 : E) (R + 1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hSec := graph_secant_l2_bound hs hM (hBM (x + h)) (hBM x) (n := N x) (m := N (x + h))
  change |f (x + h) - f x| ≤ (s / 2) * |N (x + h) - N x| + A * (1 + |N x|) * |B (x + h) - B x| at hSec
  have hLook : |B (x + h) - B x| ≤ M * |t| := by
    have hh := hBL x (x + h)
    rwa [show x + h - x = h by abel, hNorm] at hh
  have hAbs : |t⁻¹| * |t| = 1 := by
    rw [← abs_mul, inv_mul_cancel₀ ht, abs_one]
  have hErr : |t⁻¹| * (A * (1 + |N x|) * |B (x + h) - B x|) ≤ D * W x := by
    by_cases hx : x ∈ K
    · rw [show W x = _ from indicator_of_mem hx _]
      calc
        _ ≤ |t⁻¹| * (A * (1 + |N x|) * (M * |t|)) := by gcongr
        _ = D * (1 + |N x|) := by
          rw [show |t⁻¹| * (A * (1 + |N x|) * (M * |t|)) =
            (A * M * (1 + |N x|)) * (|t⁻¹| * |t|) by ring, hAbs, mul_one]
    have hzero (y : E) (hy : ‖y‖ > R) : B y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy.not_ge (by simpa [mem_closedBall, dist_zero_right] using hR h))
    have hxK : R + 1 < ‖x‖ := lt_of_not_ge (by simpa [K, mem_closedBall, dist_zero_right] using hx)
    have hxShift : R < ‖x + h‖ := by
      have hrev := norm_sub_le (x + h) h
      rw [add_sub_cancel_right, hNorm] at hrev
      linarith
    rw [hzero x (by linarith), hzero _ hxShift, sub_self, abs_zero, mul_zero, mul_zero,
      show W x = 0 from indicator_of_notMem hx _, mul_zero]
  rw [abs_mul]
  calc
    _ ≤ |t⁻¹| * ((s / 2) * |N (x + h) - N x| + A * (1 + |N x|) * |B (x + h) - B x|) :=
      mul_le_mul_of_nonneg_left hSec (abs_nonneg _)
    _ = (s / 2) * |Q x| + |t⁻¹| * (A * (1 + |N x|) * |B (x + h) - B x|) := by
      dsimp [Q]
      rw [abs_mul]
      ring
    _ ≤ _ := add_le_add le_rfl hErr

end PLaplaceGenus

#print axioms PLaplaceGenus.naturalTraceGraph_diffquot_le
