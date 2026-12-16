import WolffDevelopedMetricFluxTransport
import TauCeti.Analysis.Calculus.Gradient

noncomputable section

open Filter Function Set TopologicalSpace Matrix
open scoped Matrix ContDiff Manifold Gradient InnerProductSpace

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

/-- The first derivative of the same representative in reference and
developing coordinates transforms by the inverse transpose. -/
theorem developedGradient_eq_inverseTranspose_of_eventuallyEq
    {f g : E → ℝ} {v : E} {Φ : E → E} {x : E}
    (hfg : f =ᶠ[nhds x] g ∘ Φ)
    (hg : HasGradientAt g v (Φ x))
    (hΦ : DifferentiableAt ℝ Φ x)
    (P : Mat₂) (hP : P = euclideanJacobian (fderiv ℝ Φ x)) (hunit : IsUnit P.det) :
    WithLp.ofLp (gradient g (Φ x)) = P⁻¹ᵀ *ᵥ WithLp.ofLp (gradient f x) := by
  have hD := (hg.hasFDerivAt.comp x hΦ.hasFDerivAt).congr_of_eventuallyEq hfg
  have hAdj : gradient f x = (fderiv ℝ Φ x).adjoint (gradient g (Φ x)) := by
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left, inner_gradient_left, inner_gradient_left,
      hD.fderiv]
    rw [hg.hasFDerivAt.fderiv]
    rfl
  rw [hAdj, hP]
  exact ofLp_eq_invTranspose_mulVec_adjoint _ _ (hP ▸ hunit).ne_zero

#print axioms developedGradient_eq_inverseTranspose_of_eventuallyEq
end PLaplaceGenus.Wolff
