import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.StrictConvexSpace

open Set

namespace PLaplaceGenus

theorem strictConvexOn_norm_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ Set.univ (fun v : E => ‖v‖ ^ p) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  simp only [smul_eq_mul] at *
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by simp [norm_smul, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb]
  have hpow := Real.rpow_le_rpow (norm_nonneg (a • x + b • y)) htri (le_of_lt (by linarith : 0 < p))
  by_cases hnorm : ‖x‖ = ‖y‖
  · have hlt : ‖a • x + b • y‖ < ‖x‖ :=
      norm_combo_lt_of_ne le_rfl (le_of_eq hnorm.symm) hxy ha hb hab
    have hh := Real.rpow_lt_rpow (norm_nonneg _) hlt (by linarith : 0 < p)
    have heq : a * ‖x‖ ^ p + b * ‖y‖ ^ p = ‖x‖ ^ p := by rw [← hnorm, ← add_mul, hab, one_mul]
    simpa only [smul_eq_mul, heq] using hh
  · have hh := (strictConvexOn_rpow hp).2 (norm_nonneg x) (norm_nonneg y) hnorm ha hb hab
    exact lt_of_le_of_lt hpow (by simpa only [smul_eq_mul] using hh)

/-- A finite sum of normalized powers is strictly convex when each
component norm is strictly convex. -/
theorem strictConvexOn_sum_norm_rpow_div {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, StrictConvexSpace ℝ (E i)] {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ Set.univ (fun v : ∀ i, E i => ∑ i, ‖v i‖ ^ p / p) := by
  classical
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  obtain ⟨j, hj⟩ : ∃ i, x i ≠ y i := not_forall.mp fun h => hxy (funext h)
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hstrict (i : ι) := strictConvexOn_norm_rpow (E := E i) hp
  have hlt : (∑ i, ‖(a • x + b • y) i‖ ^ p) <
      ∑ i, (a * ‖x i‖ ^ p + b * ‖y i‖ ^ p) := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases he : x i = y i
      · simp only [Pi.add_apply, Pi.smul_apply]
        rw [he, ← add_smul, hab, one_smul]
        rw [← add_mul, hab, one_mul]
      · have hh := (hstrict i).2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) he ha hb hab
        exact le_of_lt (by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hh)
    · refine ⟨j, Finset.mem_univ j, ?_⟩
      have hh := (hstrict j).2 (Set.mem_univ (x j)) (Set.mem_univ (y j)) hj ha hb hab
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hh
  have hdiv := div_lt_div_of_pos_right hlt hp₀
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_div, smul_eq_mul,
    mul_div_assoc, add_div] using hdiv

end PLaplaceGenus
