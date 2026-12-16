import SurfaceChartMetricIsometry
import SurfaceIntrinsicEffectiveMetric

open Set TauCeti
open scoped Manifold ContDiff

namespace PLaplaceGenus

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) M] [ChartedSpace (EuclideanHalfSpace 2) N]
    [IsManifold (𝓡∂ 2) ∞ M] [IsManifold (𝓡∂ 2) ∞ N]

/-- An isometry of the effective metrics is conformal for the original
metrics. Its scalar factor is the ratio of the two effective weights. -/
theorem preserves_effectiveMetric_implies_conformal
    (e : M ≃ₜ N) (g : IntrinsicMetric M) (h : IntrinsicMetric N)
    (p : ℝ) (σ : M → ℝ) (τ : N → ℝ)
    (hσ : Continuous σ) (hτ : Continuous τ) (hσpos : ∀ x, 0 < σ x) (hτpos : ∀ x, 0 < τ x)
    (hiso : PreservesIntrinsicMetric e (g.effectiveMetric p σ hσ hσpos)
      (h.effectiveMetric p τ hτ hτpos)) :
    ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
      h.inner (e x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) e x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) e x w) =
        ((σ x ^ (2 / (2 - p))) / (τ (e x) ^ (2 / (2 - p)))) * g.inner x v w := by
  intro x v w
  have hh := hiso x v w
  simp only [IntrinsicMetric.effectiveMetric, IntrinsicMetric.rescale_inner] at hh
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (Real.rpow_pos_of_pos (hτpos _) _).ne').mpr
  simpa only [mul_comm] using hh

/-- When the underlying metric is known, equality of the effective metrics
identifies the weight for every exponent other than two. -/
theorem weight_eq_of_eq_effectiveMetric
    (g : IntrinsicMetric M) {p : ℝ} (hp : p ≠ 2)
    (σ τ : M → ℝ) (hσ : Continuous σ) (hτ : Continuous τ)
    (hσpos : ∀ x, 0 < σ x) (hτpos : ∀ x, 0 < τ x)
    (heq : g.effectiveMetric p σ hσ hσpos = g.effectiveMetric p τ hτ hτpos) : σ = τ := by
  funext x
  let : Nontrivial (TangentSpace (𝓡∂ 2) x) := inferInstanceAs (Nontrivial SurfacePlane)
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace (𝓡∂ 2) x)
  have hEq := congrArg (fun G : IntrinsicMetric M => G.inner x v v) heq
  simp only [IntrinsicMetric.effectiveMetric, IntrinsicMetric.rescale_inner] at hEq
  have hscale := mul_right_cancel₀ (g.pos x v hv).ne' hEq
  exact (Real.rpow_left_inj (hσpos x).le (hτpos x).le
    (div_ne_zero two_ne_zero (sub_ne_zero.mpr hp.symm))).mp hscale

end PLaplaceGenus

#print axioms PLaplaceGenus.preserves_effectiveMetric_implies_conformal
#print axioms PLaplaceGenus.weight_eq_of_eq_effectiveMetric
