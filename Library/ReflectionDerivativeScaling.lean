import ReflectionWeakTangential

open MeasureTheory
open scoped Topology
namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional derivative of a linear combination of two linear pullbacks. -/
theorem directionalDeriv_linear_pullbacks (f g : ℝ × E → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (A B : (ℝ × E) →L[ℝ] (ℝ × E)) (a b : ℝ) (d z : ℝ × E) :
    directionalDeriv d (fun x => a * f (A x) - b * g (B x)) z =
      a * directionalDeriv (A d) f (A z) - b * directionalDeriv (B d) g (B z) := by
  have h₁ := (((hf.differentiable (by simp)) (A z)).hasFDerivAt.comp z A.hasFDerivAt).const_smul a
  have h₂ := (((hg.differentiable (by simp)) (B z)).hasFDerivAt.comp z B.hasFDerivAt).const_smul b
  have hh := (h₁.sub h₂).fderiv
  change fderiv ℝ (fun x => a * f (A x) - b * g (B x)) z = _ at hh
  dsimp [directionalDeriv]
  rw [hh]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]

/-- Exact first derivative of the reflected branch, including the normal
scaling on the direction. -/
theorem normalReflectedBranch_directional (u : ℝ × E → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (d z : ℝ × E) :
    directionalDeriv d (normalReflectedBranch u) z =
      3 * directionalDeriv (normalScale E (-1) d) u (normalScale E (-1) z) -
      2 * directionalDeriv (normalScale E (-2) d) u (normalScale E (-2) z) :=
  directionalDeriv_linear_pullbacks u u hu hu (normalScale E (-1)) (normalScale E (-2)) 3 2 d z

/-- Exact classical Hessian of the negative reflected branch. -/
theorem normalReflectedBranch_second_directional (u : ℝ × E → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (d e z : ℝ × E) :
    directionalDeriv e (directionalDeriv d (normalReflectedBranch u)) z =
      3 * directionalDeriv (normalScale E (-1) e) (directionalDeriv (normalScale E (-1) d) u) (normalScale E (-1) z) -
      2 * directionalDeriv (normalScale E (-2) e) (directionalDeriv (normalScale E (-2) d) u) (normalScale E (-2) z) := by
  have he : directionalDeriv d (normalReflectedBranch u) = fun z =>
      3 * directionalDeriv (normalScale E (-1) d) u (normalScale E (-1) z) -
      2 * directionalDeriv (normalScale E (-2) d) u (normalScale E (-2) z) := by
    funext z
    exact normalReflectedBranch_directional u hu d z
  rw [he]
  exact directionalDeriv_linear_pullbacks _ _ (directionalDeriv_smooth _ u hu) (directionalDeriv_smooth _ u hu)
    (normalScale E (-1)) (normalScale E (-2)) 3 2 e z

lemma directionalDeriv_smul_direction (k : ℝ) (d : ℝ × E) (u : ℝ × E → ℝ) (z : ℝ × E) :
    directionalDeriv (k • d) u z = k * directionalDeriv d u z := by
  dsimp [directionalDeriv]
  simp only [map_smul, smul_eq_mul]

lemma directionalDeriv_const_mul_function (k : ℝ) (d : ℝ × E) (u : ℝ × E → ℝ)
    (hu : Differentiable ℝ u) (z : ℝ × E) :
    directionalDeriv d (fun z => k * u z) z = k * directionalDeriv d u z := by
  dsimp [directionalDeriv]
  rw [fderiv_const_mul (hu z) k]
  simp only [smul_apply, smul_eq_mul]

/-- Actual negative-side normal first derivative with the 3,-2 chain-rule coefficients. -/
theorem normalReflectedBranch_normal_first (u : ℝ × E → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (z : ℝ × E) :
    directionalDeriv (1,0) (normalReflectedBranch u) z =
      -3 * directionalDeriv (1,0) u (-z.1,z.2) + 4 * directionalDeriv (1,0) u (-(2*z.1),z.2) := by
  rw [normalReflectedBranch_directional u hu]
  have h1 : normalScale E (-1) (1,0) = (-1 : ℝ) • ((1,0) : ℝ × E) := by simp [normalScale]
  have h2 : normalScale E (-2) (1,0) = (-2 : ℝ) • ((1,0) : ℝ × E) := by simp [normalScale]
  rw [h1, h2, directionalDeriv_smul_direction, directionalDeriv_smul_direction]
  have hz1 : normalScale E (-1) z = (-z.1,z.2) := by simp [normalScale]
  have hz2 : normalScale E (-2) z = (-(2*z.1),z.2) := by
    apply Prod.ext <;> simp [normalScale]
  rw [hz1, hz2]
  ring

/-- Actual negative-side normal second derivative with coefficients 3 and −8. -/
theorem normalReflectedBranch_normal_second (u : ℝ × E → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (z : ℝ × E) :
    directionalDeriv (1,0) (directionalDeriv (1,0) (normalReflectedBranch u)) z =
      3 * directionalDeriv (1,0) (directionalDeriv (1,0) u) (-z.1,z.2) -
      8 * directionalDeriv (1,0) (directionalDeriv (1,0) u) (-(2*z.1),z.2) := by
  rw [normalReflectedBranch_second_directional u hu]
  have h1 : normalScale E (-1) (1,0) = (-1 : ℝ) • ((1,0) : ℝ × E) := by simp [normalScale]
  have h2 : normalScale E (-2) (1,0) = (-2 : ℝ) • ((1,0) : ℝ × E) := by simp [normalScale]
  rw [h1, h2]
  have he (k : ℝ) : directionalDeriv (k • ((1,0) : ℝ × E)) u = fun z => k * directionalDeriv (1,0) u z := by
    funext z
    exact directionalDeriv_smul_direction k (1,0) u z
  rw [he (-1), he (-2)]
  rw [directionalDeriv_smul_direction, directionalDeriv_smul_direction,
    directionalDeriv_const_mul_function _ _ _ ((directionalDeriv_smooth (1,0) u hu).differentiable (by simp)),
    directionalDeriv_const_mul_function _ _ _ ((directionalDeriv_smooth (1,0) u hu).differentiable (by simp))]
  have hz1 : normalScale E (-1) z = (-z.1,z.2) := by simp [normalScale]
  have hz2 : normalScale E (-2) z = (-(2*z.1),z.2) := by
    apply Prod.ext <;> simp [normalScale]
  rw [hz1, hz2]
  ring

/-- Tangential first derivative of the reflected branch. -/
theorem normalReflectedBranch_tangential_first (u : ℝ × E → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (v : E) (z : ℝ × E) :
    directionalDeriv (0,v) (normalReflectedBranch u) z =
      3 * directionalDeriv (0,v) u (-z.1,z.2) - 2 * directionalDeriv (0,v) u (-(2*z.1),z.2) := by
  rw [normalReflectedBranch_directional u hu]
  have hd1 : normalScale E (-1) (0,v) = (0,v) := by simp [normalScale]
  have hd2 : normalScale E (-2) (0,v) = (0,v) := by simp [normalScale]
  have hz1 : normalScale E (-1) z = (-z.1,z.2) := by simp [normalScale]
  have hz2 : normalScale E (-2) z = (-(2*z.1),z.2) := by apply Prod.ext <;> simp [normalScale]
  rw [hd1, hd2, hz1, hz2]

/-- Pure tangential second derivatives retain the 3,-2 coefficients. -/
theorem normalReflectedBranch_tangential_second (u : ℝ × E → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (v w : E) (z : ℝ × E) :
    directionalDeriv (0,w) (directionalDeriv (0,v) (normalReflectedBranch u)) z =
      3 * directionalDeriv (0,w) (directionalDeriv (0,v) u) (-z.1,z.2) -
      2 * directionalDeriv (0,w) (directionalDeriv (0,v) u) (-(2*z.1),z.2) := by
  rw [normalReflectedBranch_second_directional u hu]
  have hd1 (v : E) : normalScale E (-1) (0,v) = (0,v) := by simp [normalScale]
  have hd2 (v : E) : normalScale E (-2) (0,v) = (0,v) := by simp [normalScale]
  have hz1 : normalScale E (-1) z = (-z.1,z.2) := by simp [normalScale]
  have hz2 : normalScale E (-2) z = (-(2*z.1),z.2) := by apply Prod.ext <;> simp [normalScale]
  rw [hd1, hd1, hd2, hd2, hz1, hz2]

/-- A normal derivative of a tangential derivative has coefficients −3,4. -/
theorem normalReflectedBranch_normal_tangential (u : ℝ × E → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (v : E) (z : ℝ × E) :
    directionalDeriv (1,0) (directionalDeriv (0,v) (normalReflectedBranch u)) z =
      -3 * directionalDeriv (1,0) (directionalDeriv (0,v) u) (-z.1,z.2) +
      4 * directionalDeriv (1,0) (directionalDeriv (0,v) u) (-(2*z.1),z.2) := by
  rw [normalReflectedBranch_second_directional u hu]
  have hd1 : normalScale E (-1) (0,v) = (0,v) := by simp [normalScale]
  have hd2 : normalScale E (-2) (0,v) = (0,v) := by simp [normalScale]
  have hn1 : normalScale E (-1) (1,0) = (-1 : ℝ) • ((1,0) : ℝ × E) := by simp [normalScale]
  have hn2 : normalScale E (-2) (1,0) = (-2 : ℝ) • ((1,0) : ℝ × E) := by simp [normalScale]
  have hz1 : normalScale E (-1) z = (-z.1,z.2) := by simp [normalScale]
  have hz2 : normalScale E (-2) z = (-(2*z.1),z.2) := by apply Prod.ext <;> simp [normalScale]
  rw [hd1, hd2, hn1, hn2, directionalDeriv_smul_direction, directionalDeriv_smul_direction, hz1, hz2]
  ring

#print axioms normalReflectedBranch_tangential_first
#print axioms normalReflectedBranch_tangential_second
#print axioms normalReflectedBranch_normal_tangential
#print axioms normalReflectedBranch_normal_first
#print axioms normalReflectedBranch_normal_second
#print axioms normalReflectedBranch_second_directional
#print axioms normalReflectedBranch_directional
end PLaplaceGenus
