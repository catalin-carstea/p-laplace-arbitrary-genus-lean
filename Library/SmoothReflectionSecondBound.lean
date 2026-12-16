import SmoothReflectionFirstBound
open MeasureTheory TauCeti TopologicalSpace
open scoped ENNReal Gradient
namespace PLaplaceGenus

/-- A reflected Hessian coordinate obeys the uniform bound from its exact
negative-side two-scale formula. -/
theorem smoothReflection_second_coordinate_bound_by_order (u : halfSpaceSmoothSubmodule 0)
    (d e : ℝ × ℝ) (q : ReflectionPlane →L[ℝ] ℝ)
    (c : (ReflectionPlane →L[ℝ] ReflectionPlane) →L[ℝ] ReflectionPlane)
    (hq : ‖q‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hqinner : ∀ v, q v = inner ℝ v (WithLp.toLp 2 d))
    (hcapply : ∀ A, c A = A (WithLp.toLp 2 e))
    (hcomponent : ∀ F x, q (c (reflectedHessian F x)) = reflectedHessianRow F d x.ofLp e)
    (a b : ℝ) (hab : 1 + 2*a^2 + b^2 ≤ (10 : ℝ)^2)
    (hbranch : ∀ (F : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) F → ∀ z,
      directionalDeriv e (directionalDeriv d (normalReflectedBranch F)) z =
        a * directionalDeriv e (directionalDeriv d F) (-z.1,z.2) +
        b * directionalDeriv e (directionalDeriv d F) (-(2*z.1),z.2)) :
    ‖(q.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
      ((c.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
        (Wkp.iteratedGradient 1 (smoothReflection u)))‖ ≤
      10 * ‖Wkp.iteratedGradient 1 (u : Wkp (volume : Measure ReflectionPlane)
        (normalHalfSpace (E := ℝ) 0) 2 2)‖ := by
  let F : ℝ × ℝ → ℝ := fun z => smoothRep u (WithLp.toLp 2 z)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := (smoothRep_smooth u).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff
  let f := directionalDeriv e (directionalDeriv d F)
  let μ0 := (volume : Measure ReflectionPlane).restrict (normalHalfSpace (E := ℝ) 0)
  let μ1 := (volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)
  let Hin := Wkp.iteratedGradient 1 (u : Wkp (volume : Measure ReflectionPlane)
    (normalHalfSpace (E := ℝ) 0) 2 2)
  let Hout := Wkp.iteratedGradient 1 (smoothReflection u)
  let w := (q.compLpL 2 μ0) ((c.compLpL 2 μ0) Hin)
  let v := (q.compLpL 2 μ1) ((c.compLpL 2 μ1) Hout)
  have hout : v =ᵐ[μ1] fun x => twoScaleScalar f a b x.ofLp := by
    filter_upwards [q.coeFn_compLpL ((c.compLpL 2 μ1) Hout), c.coeFn_compLpL Hout,
      smoothReflection_hessian u] with x hx hy hz
    rw [hx, hy, hz, hcomponent]
    by_cases hxpos : 0 < x.fst
    · simp [reflectedHessianRow, twoScaleScalar, Set.piecewise, f, directionalDeriv, hxpos]
      rfl
    · have hh := hbranch F hF x.ofLp
      simpa [reflectedHessianRow, twoScaleScalar, Set.piecewise, f, directionalDeriv, hxpos] using hh
  have hH := Wkp.iteratedGradient_ae_eq_of_contDiffOn 1
    (u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2)
    ((smoothRep_smooth u).of_le (by simp)).contDiffOn (smoothRep_value u)
  have hin : w =ᵐ[μ0] fun x => f x.ofLp := by
    filter_upwards [q.coeFn_compLpL ((c.compLpL 2 μ0) Hin), c.coeFn_compLpL Hin, hH] with x hx hy hz
    rw [hx, hy, hz, iteratedGradientChain_succ, iteratedGradientChain_zero, hcapply, hqinner]
    symm
    simpa [f, F] using product_second_directional_eq_hessian (smoothRep u) (smoothRep_smooth u) x.ofLp d e
  have hb := twoScaleScalar_canonical_norm_bound f
    (directionalDeriv_smooth e _ (directionalDeriv_smooth d F hF)).continuous
    a b 10 (by norm_num) hab v w hout hin
  have hw : ‖w‖ ≤ ‖Hin‖ := (lp_clm_le_of_norm_le_one q hq _).trans (lp_clm_le_of_norm_le_one c hc Hin)
  exact hb.trans (mul_le_mul_of_nonneg_left hw (by norm_num))

theorem smoothReflection_second_coordinate_bound (u : halfSpaceSmoothSubmodule 0)
    (d e : ℝ × ℝ) (q : ReflectionPlane →L[ℝ] ℝ)
    (c : (ReflectionPlane →L[ℝ] ReflectionPlane) →L[ℝ] ReflectionPlane)
    (hq : ‖q‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hqinner : ∀ v, q v = inner ℝ v (WithLp.toLp 2 d))
    (hcapply : ∀ A, c A = A (WithLp.toLp 2 e))
    (hcomponent : ∀ F x, q (c (reflectedHessian F x)) = reflectedHessianRow F d x.ofLp e)
    (a b : ℝ) (hab : 1 + 2*a^2 + b^2 ≤ (10 : ℝ)^2)
    (hbranch : ∀ (F : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) F → ∀ z,
      directionalDeriv e (directionalDeriv d (normalReflectedBranch F)) z =
        a * directionalDeriv e (directionalDeriv d F) (-z.1,z.2) +
        b * directionalDeriv e (directionalDeriv d F) (-(2*z.1),z.2)) :
    ‖(q.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
      ((c.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
        (Wkp.iteratedGradient 1 (smoothReflection u)))‖ ≤
      10 * ‖(u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2)‖ := by
  let Hin := Wkp.iteratedGradient 1 (u : Wkp (volume : Measure ReflectionPlane)
    (normalHalfSpace (E := ℝ) 0) 2 2)
  have hn := canonical_H2_norm_sq (u : Wkp (volume : Measure ReflectionPlane)
    (normalHalfSpace (E := ℝ) 0) 2 2)
  have hHin : ‖Hin‖ ≤ ‖(u : Wkp (volume : Measure ReflectionPlane)
    (normalHalfSpace (E := ℝ) 0) 2 2)‖ := by
    dsimp [Hin]
    nlinarith [norm_nonneg (Wkp.value 2 (u : Wkp (volume : Measure ReflectionPlane)
      (normalHalfSpace (E := ℝ) 0) 2 2)),
      norm_nonneg (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (u : Wkp (volume : Measure ReflectionPlane)
        (normalHalfSpace (E := ℝ) 0) 2 2))),
      norm_nonneg (Wkp.iteratedGradient 1 (u : Wkp (volume : Measure ReflectionPlane)
        (normalHalfSpace (E := ℝ) 0) 2 2)), norm_nonneg (u : Wkp (volume : Measure ReflectionPlane)
        (normalHalfSpace (E := ℝ) 0) 2 2)]
  exact (smoothReflection_second_coordinate_bound_by_order u d e q c hq hc hqinner hcapply hcomponent a b hab hbranch).trans (mul_le_mul_of_nonneg_left hHin (by norm_num))

#print axioms smoothReflection_second_coordinate_bound
end PLaplaceGenus
