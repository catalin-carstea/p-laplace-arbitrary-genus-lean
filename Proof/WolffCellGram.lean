import Proof.WolffCellSolvability
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Filter Set MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

lemma phase_quarter {p : ℝ} (hp : 1 < p) :
    phase hp (period p / 4) = -Real.pi / 2 := by
  have htime : time p (-Real.pi / 2) = period p / 4 := by
    dsimp [time, period]
    have hs : Real.sin (2 * (-Real.pi / 2)) = 0 := by
      have he : 2 * (-Real.pi / 2) = -Real.pi := by ring
      rw [he, Real.sin_neg, Real.sin_pi, neg_zero]
    rw [hs, mul_zero, add_zero]
    have hn : p - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [← htime, phase_time]

lemma profile_quarter {p : ℝ} (hp : 1 < p) :
    profile hp (period p / 4) = 0 ∧
    velocity hp (period p / 4) = -amplitude hp (period p / 4) := by
  rw [profile, velocity, phase_quarter hp]
  rw [show -Real.pi / 2 = -(Real.pi / 2) by ring]
  simp [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Positivity of the weighted quadratic form for every nonzero pair. -/
theorem profile_gram_positive {p : ℝ} (hp : 1 < p) (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < ∫ s in (0 : ℝ)..period p,
      cellWeight hp s * (a * profile hp s + b * velocity hp s) ^ 2 := by
  have hT : 0 < period p := period_pos hp
  let g : ℝ → ℝ := fun s => cellWeight hp s * (a * profile hp s + b * velocity hp s) ^ 2
  have hg : Continuous g := by
    exact (cellWeight_smooth hp).continuous.mul
      (((continuous_const.mul (profile_smooth hp).continuous).add
        (continuous_const.mul (velocity_smooth hp).continuous)).pow 2)
  have hnon (s : ℝ) : 0 ≤ g s := mul_nonneg (cellWeight_pos hp s).le (sq_nonneg _)
  have hex : ∃ c ∈ Icc 0 (period p), (0 : ℝ) < g c := by
    rcases hab with ha | hb
    · refine ⟨0, ⟨le_rfl, hT.le⟩, ?_⟩
      dsimp [g]
      rw [(profile_initial hp).1, (profile_initial hp).2]
      simp only [mul_one, mul_zero, add_zero]
      exact mul_pos (cellWeight_pos hp 0) (sq_pos_of_ne_zero ha)
    · refine ⟨period p / 4, ⟨by positivity, by linarith⟩, ?_⟩
      dsimp [g]
      rw [(profile_quarter hp).1, (profile_quarter hp).2]
      have hρ : amplitude hp (period p / 4) ≠ 0 := (amplitude_pos hp _).ne'
      apply mul_pos (cellWeight_pos hp _)
      exact sq_pos_of_ne_zero (by simp only [mul_zero, zero_add, mul_neg, neg_ne_zero, mul_ne_zero_iff]; exact ⟨hb, hρ⟩)
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hT continuousOn_const hg.continuousOn (fun s _ => hnon s) hex
  simpa only [intervalIntegral.integral_zero] using h

/-- Weighted pairing on one profile period. -/
noncomputable def cellPair {p : ℝ} (hp : 1 < p) (u v : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..period p, cellWeight hp s * u s * v s

lemma cellPair_integrable {p : ℝ} (hp : 1 < p) {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    IntervalIntegrable (fun s => cellWeight hp s * u s * v s) volume 0 (period p) :=
  (((cellWeight_smooth hp).continuous.mul hu).mul hv).intervalIntegrable _ _

lemma cellPair_symm {p : ℝ} (hp : 1 < p) (u v : ℝ → ℝ) : cellPair hp u v = cellPair hp v u := by
  apply intervalIntegral.integral_congr
  intro s _
  dsimp
  ring

lemma cellPair_sub_left {p : ℝ} (hp : 1 < p) {u v w : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    cellPair hp (u - v) w = cellPair hp u w - cellPair hp v w := by
  have hiu := cellPair_integrable hp hu hw
  have hiv := cellPair_integrable hp hv hw
  dsimp [cellPair]
  rw [← intervalIntegral.integral_sub hiu hiv]
  apply intervalIntegral.integral_congr
  intro s _
  ring

lemma cellPair_const_mul_left {p : ℝ} (hp : 1 < p) (a : ℝ) (u v : ℝ → ℝ) :
    cellPair hp (fun s => a * u s) v = a * cellPair hp u v := by
  dsimp [cellPair]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  ring

lemma gram_quadratic {p : ℝ} (hp : 1 < p) (a b : ℝ) :
    (∫ s in (0 : ℝ)..period p, cellWeight hp s * (a * profile hp s + b * velocity hp s) ^ 2) =
      a ^ 2 * cellPair hp (profile hp) (profile hp) +
      2 * a * b * cellPair hp (profile hp) (velocity hp) +
      b ^ 2 * cellPair hp (velocity hp) (velocity hp) := by
  let w := profile hp
  let v := velocity hp
  let m := cellWeight hp
  have hww := cellPair_integrable hp (profile_smooth hp).continuous (profile_smooth hp).continuous
  have hwv := cellPair_integrable hp (profile_smooth hp).continuous (velocity_smooth hp).continuous
  have hvv := cellPair_integrable hp (velocity_smooth hp).continuous (velocity_smooth hp).continuous
  have h₁ : IntervalIntegrable (fun s => a ^ 2 * (m s * w s * w s)) volume 0 (period p) := hww.const_mul _
  have h₂ : IntervalIntegrable (fun s => 2 * a * b * (m s * w s * v s)) volume 0 (period p) := hwv.const_mul _
  have h₃ : IntervalIntegrable (fun s => b ^ 2 * (m s * v s * v s)) volume 0 (period p) := hvv.const_mul _
  calc
    _ = ∫ s in (0 : ℝ)..period p,
        (a ^ 2 * (m s * w s * w s) + 2 * a * b * (m s * w s * v s) + b ^ 2 * (m s * v s * v s)) := by
          apply intervalIntegral.integral_congr
          intro s _
          dsimp [m, w, v]
          ring
    _ = _ := by
      rw [intervalIntegral.integral_add (h₁.add h₂) h₃, intervalIntegral.integral_add h₁ h₂]
      simp only [intervalIntegral.integral_const_mul, cellPair]
      rfl

lemma gram_det_pos {p : ℝ} (hp : 1 < p) :
    0 < cellPair hp (profile hp) (profile hp) * cellPair hp (velocity hp) (velocity hp) -
      cellPair hp (profile hp) (velocity hp) ^ 2 := by
  let A := cellPair hp (profile hp) (profile hp)
  let B := cellPair hp (profile hp) (velocity hp)
  let C := cellPair hp (velocity hp) (velocity hp)
  have hA : 0 < A := by
    have h := profile_gram_positive hp 1 0 (Or.inl one_ne_zero)
    rw [gram_quadratic] at h
    simpa [A] using h
  have h := profile_gram_positive hp B (-A) (Or.inr (neg_ne_zero.mpr hA.ne'))
  rw [gram_quadratic] at h
  change 0 < B ^ 2 * A + 2 * B * (-A) * B + (-A) ^ 2 * C at h
  change 0 < A * C - B ^ 2
  nlinarith [sq_pos_of_pos hA]

#print axioms gram_det_pos
#print axioms gram_quadratic
#print axioms phase_quarter
#print axioms profile_gram_positive
end PLaplaceGenus.Wolff
