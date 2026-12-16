import ReflectionDerivativeScaling
open MeasureTheory
open scoped Topology
namespace PLaplaceGenus
/-- The reverse mixed derivative has the same (-3,4) scale coefficients. -/
theorem normalReflectedBranch_tangential_normal (u : ℝ × ℝ → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (z : ℝ × ℝ) :
    directionalDeriv (0,1) (directionalDeriv (1,0) (normalReflectedBranch u)) z =
      -3 * directionalDeriv (0,1) (directionalDeriv (1,0) u) (-z.1,z.2) +
      4 * directionalDeriv (0,1) (directionalDeriv (1,0) u) (-(2*z.1),z.2) := by
  rw [normalReflectedBranch_second_directional u hu]
  have hd1 : normalScale ℝ (-1) (0,1) = (0,1) := by simp [normalScale]
  have hd2 : normalScale ℝ (-2) (0,1) = (0,1) := by simp [normalScale]
  have hn1 : normalScale ℝ (-1) (1,0) = (-1 : ℝ) • ((1,0) : ℝ × ℝ) := by simp [normalScale]
  have hn2 : normalScale ℝ (-2) (1,0) = (-2 : ℝ) • ((1,0) : ℝ × ℝ) := by simp [normalScale]
  have hz1 : normalScale ℝ (-1) z = (-z.1,z.2) := by simp [normalScale]
  have hz2 : normalScale ℝ (-2) z = (-(2*z.1),z.2) := by apply Prod.ext <;> simp [normalScale]
  have he (k : ℝ) : directionalDeriv (k • ((1,0) : ℝ × ℝ)) u = fun z => k * directionalDeriv (1,0) u z := by
    funext z
    exact directionalDeriv_smul_direction k (1,0) u z
  rw [hd1, hd2, hn1, hn2, he (-1), he (-2),
    directionalDeriv_const_mul_function _ _ _ ((directionalDeriv_smooth (1,0) u hu).differentiable (by simp)),
    directionalDeriv_const_mul_function _ _ _ ((directionalDeriv_smooth (1,0) u hu).differentiable (by simp)), hz1, hz2]
  ring
#print axioms normalReflectedBranch_tangential_normal
end PLaplaceGenus
