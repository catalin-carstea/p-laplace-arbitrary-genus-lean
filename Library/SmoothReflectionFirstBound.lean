import SmoothReflectionValueBound
import CoordinateLpNorm
open MeasureTheory TauCeti TopologicalSpace
open scoped ENNReal Gradient
namespace PLaplaceGenus

/-- A reflected first-derivative coordinate obeys the uniform bound whenever
its exact two-scale branch formula is given. -/
theorem smoothReflection_first_coordinate_bound_by_order (u : halfSpaceSmoothSubmodule 0)
    (d : ℝ × ℝ) (q : ReflectionPlane →L[ℝ] ℝ) (hq : ‖q‖ ≤ 1)
    (hqinner : ∀ v, q v = inner ℝ v (WithLp.toLp 2 d))
    (hcomponent : ∀ F x, q (reflectedGradient F x) = directionalDeriv d (normalReflection F) x.ofLp)
    (a b : ℝ) (hab : 1 + 2*a^2 + b^2 ≤ (10 : ℝ)^2)
    (hbranch : ∀ (F : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) F → ∀ z,
      directionalDeriv d (normalReflectedBranch F) z =
        a * directionalDeriv d F (-z.1,z.2) + b * directionalDeriv d F (-(2*z.1),z.2)) :
    ‖(q.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
      (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (smoothReflection u)))‖ ≤
      10 * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (u : Wkp (volume : Measure ReflectionPlane)
        (normalHalfSpace (E := ℝ) 0) 2 2) )‖ := by
  let F : ℝ × ℝ → ℝ := fun z => smoothRep u (WithLp.toLp 2 z)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := (smoothRep_smooth u).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff
  let f := directionalDeriv d F
  let μ0 := (volume : Measure ReflectionPlane).restrict (normalHalfSpace (E := ℝ) 0)
  let μ1 := (volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)
  let gin := Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (u : Wkp (volume : Measure ReflectionPlane)
    (normalHalfSpace (E := ℝ) 0) 2 2))
  let gout := Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (smoothReflection u))
  let w := (q.compLpL 2 μ0) gin
  let v := (q.compLpL 2 μ1) gout
  have hout : v =ᵐ[μ1] fun x => twoScaleScalar f a b x.ofLp := by
    filter_upwards [q.coeFn_compLpL gout, smoothReflection_gradient u] with x hx hy
    rw [hx, hy, hcomponent]
    rw [normalReflection_directional_piecewise F hF]
    by_cases hz : 0 < x.fst
    · simp [twoScaleScalar, Set.piecewise, f, hz]
    · have hb := hbranch F hF x.ofLp
      simpa [twoScaleScalar, Set.piecewise, f, hz] using hb
  have hg := Wkp.iteratedGradient_ae_eq_of_contDiffOn 0
    (Wkp.lowerOrder 1 (u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2))
    ((smoothRep_smooth u).of_le (by simp)).contDiffOn
    (by simpa only [← Wkp.value_succ] using smoothRep_value u)
  have hin : w =ᵐ[μ0] fun x => f x.ofLp := by
    filter_upwards [q.coeFn_compLpL gin, hg] with x hx hy
    rw [hx, hy, iteratedGradientChain_zero, hqinner]
    symm
    simpa [f, F] using product_directional_eq_gradient (smoothRep u) (smoothRep_smooth u) x.ofLp d
  have hb := twoScaleScalar_canonical_norm_bound f (directionalDeriv_smooth d F hF).continuous
    a b 10 (by norm_num) hab v w hout hin
  have hw : ‖w‖ ≤ ‖gin‖ := lp_clm_le_of_norm_le_one q hq gin
  exact hb.trans (mul_le_mul_of_nonneg_left hw (by norm_num))

theorem smoothReflection_first_coordinate_bound (u : halfSpaceSmoothSubmodule 0)
    (d : ℝ × ℝ) (q : ReflectionPlane →L[ℝ] ℝ) (hq : ‖q‖ ≤ 1)
    (hqinner : ∀ v, q v = inner ℝ v (WithLp.toLp 2 d))
    (hcomponent : ∀ F x, q (reflectedGradient F x) = directionalDeriv d (normalReflection F) x.ofLp)
    (a b : ℝ) (hab : 1 + 2*a^2 + b^2 ≤ (10 : ℝ)^2)
    (hbranch : ∀ (F : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) F → ∀ z,
      directionalDeriv d (normalReflectedBranch F) z =
        a * directionalDeriv d F (-z.1,z.2) + b * directionalDeriv d F (-(2*z.1),z.2)) :
    ‖(q.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
      (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (smoothReflection u)))‖ ≤
      10 * ‖(u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2)‖ := by
  let gin := Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (u : Wkp (volume : Measure ReflectionPlane)
    (normalHalfSpace (E := ℝ) 0) 2 2))
  have hn := canonical_H2_norm_sq (u : Wkp (volume : Measure ReflectionPlane)
    (normalHalfSpace (E := ℝ) 0) 2 2)
  have hgin : ‖gin‖ ≤ ‖(u : Wkp (volume : Measure ReflectionPlane)
    (normalHalfSpace (E := ℝ) 0) 2 2)‖ := by
    dsimp [gin]
    nlinarith [norm_nonneg (Wkp.value 2 (u : Wkp (volume : Measure ReflectionPlane)
      (normalHalfSpace (E := ℝ) 0) 2 2)),
      norm_nonneg (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (u : Wkp (volume : Measure ReflectionPlane)
        (normalHalfSpace (E := ℝ) 0) 2 2))),
      norm_nonneg (Wkp.iteratedGradient 1 (u : Wkp (volume : Measure ReflectionPlane)
        (normalHalfSpace (E := ℝ) 0) 2 2)), norm_nonneg (u : Wkp (volume : Measure ReflectionPlane)
        (normalHalfSpace (E := ℝ) 0) 2 2)]
  exact (smoothReflection_first_coordinate_bound_by_order u d q hq hqinner hcomponent a b hab hbranch).trans (mul_le_mul_of_nonneg_left hgin (by norm_num))

theorem smoothReflection_gradient_normal_bound (u : halfSpaceSmoothSubmodule 0) :
    ‖(scalar0.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
      (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (smoothReflection u)))‖ ≤
      10 * ‖(u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2)‖ := by
  apply smoothReflection_first_coordinate_bound u (1,0) scalar0 scalar0_norm_le (a := -3) (b := 4)
  · intro v
    simp [scalar0, WithLp.prod_inner_apply]
  · intro F x
    rfl
  · norm_num
  · intro F hF z
    exact normalReflectedBranch_normal_first F hF z

theorem smoothReflection_gradient_tangent_bound (u : halfSpaceSmoothSubmodule 0) :
    ‖(scalar1.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
      (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (smoothReflection u)))‖ ≤
      10 * ‖(u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2)‖ := by
  apply smoothReflection_first_coordinate_bound u (0,1) scalar1 scalar1_norm_le (a := 3) (b := -2)
  · intro v
    simp [scalar1, WithLp.prod_inner_apply]
  · intro F x
    rfl
  · norm_num
  · intro F hF z
    have h := normalReflectedBranch_tangential_first F hF 1 z
    linarith

#print axioms smoothReflection_gradient_normal_bound
#print axioms smoothReflection_gradient_tangent_bound
#print axioms smoothReflection_first_coordinate_bound
end PLaplaceGenus
