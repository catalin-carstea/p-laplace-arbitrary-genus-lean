import SmoothGraphFields
open TauCeti MeasureTheory
open scoped Gradient
namespace PLaplaceGenus

/-- Product-coordinate directional derivative equals the corresponding component of
the canonical gradient. -/
theorem product_directional_eq_gradient (f : ReflectionPlane → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z d : ℝ × ℝ) :
    directionalDeriv d (fun z => f (WithLp.toLp 2 z)) z =
      inner ℝ (gradient f (WithLp.toLp 2 z)) (WithLp.toLp 2 d) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
  have hd : DifferentiableAt ℝ f (e z) := (hf.differentiable (by simp)) _
  have hc := fderiv_comp (f := (e : ℝ × ℝ → ReflectionPlane)) (g := f) z hd e.differentiableAt
  rw [e.fderiv] at hc
  have hc' := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ => T d) hc
  change directionalDeriv d (fun z => f (WithLp.toLp 2 z)) z = _ at hc'
  rw [hc']
  change fderiv ℝ f (WithLp.toLp 2 z) (WithLp.toLp 2 d) = _
  rw [← toDual_gradient]
  rfl

/-- Mixed product-coordinate second derivatives are entries of the canonical
weak Hessian operator. -/
theorem product_second_directional_eq_hessian (f : ReflectionPlane → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z d e : ℝ × ℝ) :
    directionalDeriv e (directionalDeriv d (fun z => f (WithLp.toLp 2 z))) z =
      inner ℝ (fderiv ℝ (gradient f) (WithLp.toLp 2 z) (WithLp.toLp 2 e)) (WithLp.toLp 2 d) := by
  have heq : directionalDeriv d (fun z => f (WithLp.toLp 2 z)) =
      fun z => inner ℝ (gradient f (WithLp.toLp 2 z)) (WithLp.toLp 2 d) := by
    funext z
    exact product_directional_eq_gradient f hf z d
  rw [heq]
  let L : ReflectionPlane →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 d)
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
  have hgrad : ContDiff ℝ (⊤ : ℕ∞) (gradient f) := by
    change ContDiff ℝ (⊤ : ℕ∞) ((InnerProductSpace.toDual ℝ ReflectionPlane).symm ∘ fderiv ℝ f)
    exact (InnerProductSpace.toDual ℝ ReflectionPlane).symm.contDiff.comp (hf.fderiv_right (by simp))
  have hinner : (fun z : ℝ × ℝ => inner ℝ (gradient f (WithLp.toLp 2 z)) (WithLp.toLp 2 d)) =
      (L ∘ gradient f ∘ T) := by
    funext z
    change inner ℝ (gradient f (WithLp.toLp 2 z)) (WithLp.toLp 2 d) =
      inner ℝ (WithLp.toLp 2 d) (gradient f (WithLp.toLp 2 z))
    exact real_inner_comm _ _
  rw [hinner]
  have hg := ((hgrad.differentiable (by simp)) (T z)).hasFDerivAt
  have hT := T.hasFDerivAt (x := z)
  have hh := (L.hasFDerivAt.comp z (hg.comp z hT)).fderiv
  dsimp [directionalDeriv]
  rw [hh]
  change inner ℝ (WithLp.toLp 2 d) (fderiv ℝ (gradient f) (WithLp.toLp 2 z) (WithLp.toLp 2 e)) =
    inner ℝ (fderiv ℝ (gradient f) (WithLp.toLp 2 z) (WithLp.toLp 2 e)) (WithLp.toLp 2 d)
  exact real_inner_comm _ _

#print axioms product_directional_eq_gradient
#print axioms product_second_directional_eq_hessian
end PLaplaceGenus
