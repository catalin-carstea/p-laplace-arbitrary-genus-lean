import WolffAffineWkpNorm

noncomputable section

set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

open Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The order-k weight bounds the unscaled Sobolev norm from below
when the semiclassical parameter is at most one. -/
theorem pow_mul_norm_sq_le_semiclassicalWkpNormSq
    {h : ℝ} (hh : 0 ≤ h) (h₁ : h ≤ 1) {U : Opens E}
    (k : ℕ) (u : AffineSobolevSpace U k) :
    (h ^ k * ‖u‖) ^ 2 ≤ semiclassicalWkpNormSq h k u := by
  induction k with
  | zero => simp only [pow_zero, one_mul, semiclassicalWkpNormSq, Wkp.value_zero]; rfl
  | succ k ih =>
    have hlower : (h ^ (k + 1) * ‖Wkp.lowerOrder k u‖) ^ 2 ≤
        semiclassicalWkpNormSq h k (Wkp.lowerOrder k u) := by
      refine LE.le.trans ?_ (ih (Wkp.lowerOrder k u))
      apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
      rw [pow_succ]
      gcongr
      exact mul_le_of_le_one_right (pow_nonneg hh _) h₁
    rw [semiclassicalWkpNormSq, mul_pow, Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq]
    rw [mul_add, ← mul_pow, ← mul_pow]
    exact add_le_add hlower le_rfl

/-- If a representative has the indicated semiclassical norm bound,
it has a finite bound in the unscaled Sobolev norm at this fixed scale. -/
theorem norm_le_of_semiclassicalWkpNormSq_le
    {h C s : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) (hC : 0 ≤ C) (hs : 0 ≤ s)
    {U : Opens E} (k : ℕ) (u : AffineSobolevSpace U k)
    (hbound : semiclassicalWkpNormSq h k u ≤ (C * s) ^ 2) :
    ‖u‖ ≤ (C / h ^ k) * s := by
  have hwt := (sq_le_sq₀ (by positivity : 0 ≤ h ^ k * ‖u‖)
    (mul_nonneg hC hs)).mp ((pow_mul_norm_sq_le_semiclassicalWkpNormSq hh.le h₁ k u).trans hbound)
  have hr := (le_div_iff₀ (pow_pos hh k)).mpr (mul_comm (‖u‖) (h ^ k) ▸ hwt)
  exact hr.trans_eq (by ring)

theorem semiclassicalWkpNormSq_nonneg (h : ℝ) {U : Opens E}
    (k : ℕ) (u : AffineSobolevSpace U k) :
    0 ≤ semiclassicalWkpNormSq h k u := by
  induction k with
  | zero => exact sq_nonneg _
  | succ k ih => exact add_nonneg (ih _) (sq_nonneg _)

/-- Semiclassical graph norms are bounded by the unscaled graph norm
for h between zero and one. -/
theorem semiclassicalWkpNormSq_le_norm_sq
    {h : ℝ} (hh : 0 ≤ h) (h₁ : h ≤ 1) {U : Opens E}
    (k : ℕ) (u : AffineSobolevSpace U k) :
    semiclassicalWkpNormSq h k u ≤ ‖u‖ ^ 2 := by
  induction k with
  | zero => rw [semiclassicalWkpNormSq, Wkp.value_zero]
  | succ k ih =>
    rw [semiclassicalWkpNormSq, Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq]
    refine add_le_add (ih _) ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr ?_)
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hh h₁)

/-- Multiplication by a real scalar scales every derivative component. -/
theorem semiclassicalWkpNormSq_smul (h t : ℝ) {U : Opens E}
    (k : ℕ) (u : AffineSobolevSpace U k) :
    semiclassicalWkpNormSq h k (t • u) = t ^ 2 * semiclassicalWkpNormSq h k u := by
  induction k with
  | zero =>
    change ‖t • u‖ ^ 2 = t ^ 2 * ‖u‖ ^ 2
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  | succ k ih =>
    rw [semiclassicalWkpNormSq, semiclassicalWkpNormSq]
    have hL : Wkp.lowerOrder k (t • u) = t • Wkp.lowerOrder k u :=
      map_smul (Wkp.lowerOrderL k) t u
    have hD : Wkp.iteratedGradient k (t • u) = t • Wkp.iteratedGradient k u :=
      map_smul (Wkp.iteratedGradientL k) t u
    rw [hL, hD, ih, norm_smul, Real.norm_eq_abs]
    simp only [mul_pow, sq_abs]
    ring

theorem semiclassicalWkpNormSq_two
    (h : ℝ) {U : Opens E} (u : AffineSobolevSpace U 2) :
    let w := Wkp.lowerOrder 1 u
    semiclassicalWkpNormSq h 2 u =
      ‖W1p.value w‖ ^ 2 + (h * ‖W1p.gradient w‖) ^ 2 +
        (h ^ 2 * ‖Wkp.iteratedGradient 1 u‖) ^ 2 := by
  intro w
  change semiclassicalWkpNormSq h (1 + 1) u = _
  rw [semiclassicalWkpNormSq]
  change semiclassicalWkpNormSq h (0 + 1) w + _ = _
  rw [semiclassicalWkpNormSq, Wkp.lowerOrder_zero, semiclassicalWkpNormSq, Wkp.value_zero, Wkp.iteratedGradient_zero]
  simp only [Nat.zero_add, pow_one]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.pow_mul_norm_sq_le_semiclassicalWkpNormSq
#print axioms PLaplaceGenus.Wolff.norm_le_of_semiclassicalWkpNormSq_le

#print axioms PLaplaceGenus.Wolff.semiclassicalWkpNormSq_nonneg
#print axioms PLaplaceGenus.Wolff.semiclassicalWkpNormSq_le_norm_sq
#print axioms PLaplaceGenus.Wolff.semiclassicalWkpNormSq_smul

#print axioms PLaplaceGenus.Wolff.semiclassicalWkpNormSq_two
