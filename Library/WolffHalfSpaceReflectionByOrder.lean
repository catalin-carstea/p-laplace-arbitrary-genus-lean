import FullSobolevReflection

noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory TauCeti TopologicalSpace
open scoped ENNReal

namespace PLaplaceGenus

theorem smoothReflection_gradient_normal_bound_by_order (u : halfSpaceSmoothSubmodule 0) :
    ‖(scalar0.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
      (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (smoothReflection u)))‖ ≤
      10 * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (u : Wkp (volume : Measure ReflectionPlane)
        (normalHalfSpace (E := ℝ) 0) 2 2))‖ := by
  apply smoothReflection_first_coordinate_bound_by_order u (1,0) scalar0 scalar0_norm_le (a := -3) (b := 4)
  · intro v
    simp [scalar0, WithLp.prod_inner_apply]
  · intro F x
    rfl
  · norm_num
  · intro F hF z
    exact normalReflectedBranch_normal_first F hF z

theorem smoothReflection_gradient_tangent_bound_by_order (u : halfSpaceSmoothSubmodule 0) :
    ‖(scalar1.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
      (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (smoothReflection u)))‖ ≤
      10 * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (u : Wkp (volume : Measure ReflectionPlane)
        (normalHalfSpace (E := ℝ) 0) 2 2))‖ := by
  apply smoothReflection_first_coordinate_bound_by_order u (0,1) scalar1 scalar1_norm_le (a := 3) (b := -2)
  · intro v
    simp [scalar1, WithLp.prod_inner_apply]
  · intro F x
    rfl
  · norm_num
  · intro F hF z
    have h := normalReflectedBranch_tangential_first F hF 1 z
    linarith

theorem smoothReflection_hessian_coordinate_bounds_by_order (u : halfSpaceSmoothSubmodule 0) :
    (‖(scalar0.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
      ((column0.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
        (Wkp.iteratedGradient 1 (smoothReflection u)))‖ ≤ 10 * ‖Wkp.iteratedGradient 1 (u : Wkp (volume : Measure ReflectionPlane)
        (normalHalfSpace (E := ℝ) 0) 2 2)‖) ∧
    (‖(scalar0.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
      ((column1.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
        (Wkp.iteratedGradient 1 (smoothReflection u)))‖ ≤ 10 * ‖Wkp.iteratedGradient 1 (u : Wkp (volume : Measure ReflectionPlane)
        (normalHalfSpace (E := ℝ) 0) 2 2)‖) ∧
    (‖(scalar1.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
      ((column0.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
        (Wkp.iteratedGradient 1 (smoothReflection u)))‖ ≤ 10 * ‖Wkp.iteratedGradient 1 (u : Wkp (volume : Measure ReflectionPlane)
        (normalHalfSpace (E := ℝ) 0) 2 2)‖) ∧
    (‖(scalar1.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
      ((column1.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
        (Wkp.iteratedGradient 1 (smoothReflection u)))‖ ≤ 10 * ‖Wkp.iteratedGradient 1 (u : Wkp (volume : Measure ReflectionPlane)
        (normalHalfSpace (E := ℝ) 0) 2 2)‖) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply smoothReflection_second_coordinate_bound_by_order u (1,0) (1,0) scalar0 column0
      scalar0_norm_le column0_norm_le (a := 3) (b := -8)
    · intro v; simp [scalar0, WithLp.prod_inner_apply]
    · intro A; rfl
    · intro F x; rfl
    · norm_num
    · intro F hF z
      have h := normalReflectedBranch_normal_second F hF z
      linarith
  · apply smoothReflection_second_coordinate_bound_by_order u (1,0) (0,1) scalar0 column1
      scalar0_norm_le column1_norm_le (a := -3) (b := 4)
    · intro v; simp [scalar0, WithLp.prod_inner_apply]
    · intro A; rfl
    · intro F x; rfl
    · norm_num
    · intro F hF z
      exact normalReflectedBranch_tangential_normal F hF z
  · apply smoothReflection_second_coordinate_bound_by_order u (0,1) (1,0) scalar1 column0
      scalar1_norm_le column0_norm_le (a := -3) (b := 4)
    · intro v; simp [scalar1, WithLp.prod_inner_apply]
    · intro A; rfl
    · intro F x; rfl
    · norm_num
    · intro F hF z
      exact normalReflectedBranch_normal_tangential F hF 1 z
  · apply smoothReflection_second_coordinate_bound_by_order u (0,1) (0,1) scalar1 column1
      scalar1_norm_le column1_norm_le (a := 3) (b := -2)
    · intro v; simp [scalar1, WithLp.prod_inner_apply]
    · intro A; rfl
    · intro F x; rfl
    · norm_num
    · intro F hF z
      have h := normalReflectedBranch_tangential_second F hF 1 1 z
      linarith

private abbrev HalfH2 :=
  Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2
private abbrev FullH2 :=
  Wkp (volume : Measure ReflectionPlane) (⊤ : Opens ReflectionPlane) 2 2

private theorem complete_reflection_component_le
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : FullH2 →L[ℝ] Y) (B : HalfH2 →L[ℝ] Z) (C : ℝ)
    (h : ∀ v : halfSpaceSmoothSubmodule 0, ‖A (smoothReflection v)‖ ≤ C * ‖B v‖)
    (u : HalfH2) :
    ‖A (halfSpaceReflectionL u)‖ ≤ C * ‖B u‖ := by
  have hcont : Continuous (fun v : HalfH2 => A (halfSpaceReflectionL v)) :=
    A.continuous.comp halfSpaceReflectionL.continuous
  have hClosed : IsClosed {v : HalfH2 | ‖A (halfSpaceReflectionL v)‖ ≤ C * ‖B v‖} :=
    isClosed_le hcont.norm (continuous_const.mul B.continuous.norm)
  have hDense := halfSpaceSmoothSubmodule_denseRange 0
  have hOnSmooth (v : halfSpaceSmoothSubmodule 0) :
      ‖A (halfSpaceReflectionL v)‖ ≤ C * ‖B v‖ := by
    rw [halfSpaceReflectionL_apply_smooth]
    exact h v
  exact hDense.induction_on u hClosed hOnSmooth

set_option maxHeartbeats 900000 in
private theorem halfSpaceReflectionL_value_le (u : HalfH2) :
    ‖Wkp.value 2 (halfSpaceReflectionL u)‖ ≤ 10 * ‖Wkp.value 2 u‖ :=
  complete_reflection_component_le (Wkp.valueL 2) (Wkp.valueL 2) 10
    smoothReflection_value_component_norm_le u

set_option maxHeartbeats 900000 in
private theorem halfSpaceReflectionL_gradient_le (u : HalfH2) :
    ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (halfSpaceReflectionL u))‖ ≤
      20 * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ := by
  refine complete_reflection_component_le
    ((Wkp.iteratedGradientL 0).comp (Wkp.lowerOrderL 1))
    ((Wkp.iteratedGradientL 0).comp (Wkp.lowerOrderL 1)) 20 ?_ u
  intro v
  change ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (smoothReflection v))‖ ≤
    20 * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (v : HalfH2))‖
  refine (lp_vector_norm_le_coordinates _).trans ?_
  exact (add_le_add (smoothReflection_gradient_normal_bound_by_order v)
    (smoothReflection_gradient_tangent_bound_by_order v)).trans_eq
      (by rw [← add_mul]; norm_num)

set_option maxHeartbeats 900000 in
private theorem halfSpaceReflectionL_hessian_le (u : HalfH2) :
    ‖Wkp.iteratedGradient 1 (halfSpaceReflectionL u)‖ ≤
      40 * ‖Wkp.iteratedGradient 1 u‖ := by
  refine complete_reflection_component_le (Wkp.iteratedGradientL 1) (Wkp.iteratedGradientL 1)
    40 ?_ u
  intro v
  change ‖Wkp.iteratedGradient 1 (smoothReflection v)‖ ≤
    40 * ‖Wkp.iteratedGradient 1 (v : HalfH2)‖
  refine (lp_operator_norm_le_coordinates _).trans ?_
  obtain ⟨h00, h01, h10, h11⟩ := smoothReflection_hessian_coordinate_bounds_by_order v
  exact (add_le_add (add_le_add h00 h10) (add_le_add h01 h11)).trans_eq
    (by simp only [← add_mul]; norm_num)

/-- Reflection controls each derivative order separately, with fixed constants.
These estimates allow insertion of semiclassical weights before summation. -/
theorem halfSpaceReflectionL_norms_by_order
    (u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2) :
    ‖Wkp.value 2 (halfSpaceReflectionL u)‖ ≤ 10 * ‖Wkp.value 2 u‖ ∧
    ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (halfSpaceReflectionL u))‖ ≤
      20 * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ ∧
    ‖Wkp.iteratedGradient 1 (halfSpaceReflectionL u)‖ ≤
      40 * ‖Wkp.iteratedGradient 1 u‖ :=
  ⟨halfSpaceReflectionL_value_le u, halfSpaceReflectionL_gradient_le u,
    halfSpaceReflectionL_hessian_le u⟩

/-- The squared order-two semiclassical energy on a planar open set. -/
def halfSpaceH2WeightedNormSq (h : ℝ) {Ω : Opens ReflectionPlane}
    (u : Wkp (volume : Measure ReflectionPlane) Ω 2 2) : ℝ :=
  ‖Wkp.value 2 u‖ ^ 2 +
    (h * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖) ^ 2 +
    (h ^ 2 * ‖Wkp.iteratedGradient 1 u‖) ^ 2

/-- The same fixed reflection is bounded in every semiclassical H² norm. -/
theorem halfSpaceReflectionL_weighted_norm_sq_le {h : ℝ} (hh : 0 ≤ h)
    (u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2) :
    halfSpaceH2WeightedNormSq h (halfSpaceReflectionL u) ≤
      40 ^ 2 * halfSpaceH2WeightedNormSq h u := by
  obtain ⟨h₀, h₁, h₂⟩ := halfSpaceReflectionL_norms_by_order u
  have h₀' : ‖Wkp.value 2 (halfSpaceReflectionL u)‖ ≤ 40 * ‖Wkp.value 2 u‖ :=
    h₀.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
  have h₁' : h * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (halfSpaceReflectionL u))‖ ≤
      40 * (h * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖) := by
    calc
      _ ≤ h * (20 * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖) :=
        mul_le_mul_of_nonneg_left h₁ hh
      _ = 20 * (h * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hh (norm_nonneg _))
  have h₂' : h ^ 2 * ‖Wkp.iteratedGradient 1 (halfSpaceReflectionL u)‖ ≤
      40 * (h ^ 2 * ‖Wkp.iteratedGradient 1 u‖) := by
    calc
      _ ≤ h ^ 2 * (40 * ‖Wkp.iteratedGradient 1 u‖) :=
        mul_le_mul_of_nonneg_left h₂ (sq_nonneg h)
      _ = _ := by ring
  unfold halfSpaceH2WeightedNormSq
  calc
    _ ≤ (40 * ‖Wkp.value 2 u‖) ^ 2 +
        (40 * (h * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖)) ^ 2 +
        (40 * (h ^ 2 * ‖Wkp.iteratedGradient 1 u‖)) ^ 2 :=
      add_le_add (add_le_add
        ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h₀')
        ((sq_le_sq₀ (by positivity) (by positivity)).mpr h₁'))
        ((sq_le_sq₀ (by positivity) (by positivity)).mpr h₂')
    _ = _ := by ring

end PLaplaceGenus

#print axioms PLaplaceGenus.halfSpaceReflectionL_norms_by_order
#print axioms PLaplaceGenus.halfSpaceReflectionL_weighted_norm_sq_le
