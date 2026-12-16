import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace PLaplaceGenus

/-- A definite primitive based at zero. -/
def forcingPrimitive (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in 0..x, f y

theorem hasDerivAt_forcingPrimitive {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (forcingPrimitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem norm_forcingPrimitive_sub_le {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) (x y : ℝ) :
    |forcingPrimitive f y - forcingPrimitive f x| ≤ M * |y - x| :=
  convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hasDerivAt_forcingPrimitive hf z).hasDerivWithinAt)
    (fun z _ => hM z) (mem_univ _) (mem_univ _)

theorem abs_forcingPrimitive_twice_taylor_remainder
    {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (y t : ℝ) :
    |forcingPrimitive (forcingPrimitive f) (y + t) -
      forcingPrimitive (forcingPrimitive f) y - t * forcingPrimitive f y| ≤ M * t ^ 2 := by
  let p := forcingPrimitive f
  let F := forcingPrimitive p
  have hp : Continuous p := continuous_iff_continuousAt.2
    fun z => (hasDerivAt_forcingPrimitive hf z).continuousAt
  let k (z : ℝ) := F z - (z - y) * p y
  have hk (z : ℝ) : HasDerivAt k (p z - p y) z := by
    have hlin : HasDerivAt (fun w : ℝ => w - y) 1 z := (hasDerivAt_id z).sub_const y
    have hd : HasDerivAt (fun w : ℝ => (w - y) * p y) (p y) z := by
      simpa only [one_mul] using hlin.mul_const (p y)
    exact (hasDerivAt_forcingPrimitive hp z).sub hd
  have hbd (z : ℝ) (hz : z ∈ uIcc y (y + t)) : |p z - p y| ≤ M * |t| := by
    have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    refine (norm_forcingPrimitive_sub_le hf hM y z).trans (mul_le_mul_of_nonneg_left ?_ hM₀)
    have hz' := hz
    rcases le_total y (y + t) with he | he
    · rw [uIcc_of_le he] at hz'
      have h₁ : 0 ≤ z - y := sub_nonneg.mpr hz'.1
      have h₂ : 0 ≤ t := by linarith
      rw [abs_of_nonneg h₁, abs_of_nonneg h₂]
      linarith [hz'.2]
    · rw [uIcc_comm, uIcc_of_le he] at hz'
      have h₁ : z - y ≤ 0 := sub_nonpos.mpr hz'.2
      have h₂ : t ≤ 0 := by linarith
      rw [abs_of_nonpos h₁, abs_of_nonpos h₂]
      linarith [hz'.1]
  have hmv := (convex_Icc (min y (y + t)) (max y (y + t))).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hk z).hasDerivWithinAt) hbd (left_mem_uIcc) (right_mem_uIcc)
  have hh : |k (y + t) - k y| ≤ M * |t| * |(y + t) - y| := hmv
  have hs : (y + t) - y = t := by ring
  rw [hs, mul_assoc, ← pow_two, sq_abs] at hh
  have he : k (y + t) - k y = F (y + t) - F y - t * p y := by
    simp [k, hs]
    ring
  rw [he] at hh
  exact hh

theorem abs_centered_second_forcingPrimitive
    {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (y t : ℝ) :
    |(forcingPrimitive (forcingPrimitive f) (y + t) +
       forcingPrimitive (forcingPrimitive f) (y - t)) / 2 -
       forcingPrimitive (forcingPrimitive f) y| ≤ M * t ^ 2 := by
  let p := forcingPrimitive f
  let F := forcingPrimitive p
  have hplus := abs_forcingPrimitive_twice_taylor_remainder hf hM y t
  have hminus := abs_forcingPrimitive_twice_taylor_remainder hf hM y (-t)
  have he : (F (y + t) + F (y - t)) / 2 - F y =
      ((F (y + t) - F y - t * p y) + (F (y - t) - F y - (-t) * p y)) / 2 := by ring
  change |(F (y + t) + F (y - t)) / 2 - F y| ≤ _
  rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)).trans ?_
  have hp : |F (y + t) - F y - t * p y| ≤ M * t ^ 2 := hplus
  have hm : |F (y - t) - F y - (-t) * p y| ≤ M * t ^ 2 := by
    simpa only [sub_eq_add_neg, neg_sq, F, p] using hminus
  linarith

end PLaplaceGenus

#print axioms PLaplaceGenus.abs_centered_second_forcingPrimitive
