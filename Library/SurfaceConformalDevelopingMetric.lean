import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "I" => 𝓡 2

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold I ∞ N]

/-- The metric on a developing neighborhood is the actual pullback of
the Euclidean metric, rescaled by the square of the conformal factor. -/
def surfaceConformalDevelopingMetric (κ : N → E) (hκ : ContMDiff I I ∞ κ)
    (hImm : ∀ x, Function.Injective (mfderiv I I κ x))
    (logFactor : N → ℝ) (hLog : ContMDiff I 𝓘(ℝ) ∞ logFactor) :
    ContMDiffRiemannianMetric I ∞ E (TangentSpace I : N → Type _) := by
  let flat := (riemannianMetricVectorSpace E).ofLE (show (∞ : ℕ∞ω) ≤ ω from by simp)
  let scale (x : N) := Real.exp (2 * logFactor x)
  have hScale : ContMDiff I 𝓘(ℝ) ∞ scale :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hLog)
  exact (flat.pullback κ (by simpa using hκ) hImm).rescale scale hScale (fun _ => Real.exp_pos _)

theorem surfaceConformalDevelopingMetric_inner (κ : N → E) (hκ : ContMDiff I I ∞ κ)
    (hImm : ∀ x, Function.Injective (mfderiv I I κ x))
    (logFactor : N → ℝ) (hLog : ContMDiff I 𝓘(ℝ) ∞ logFactor)
    (x : N) (v w : TangentSpace I x) :
    (surfaceConformalDevelopingMetric κ hκ hImm logFactor hLog).inner x v w =
      Real.exp (2 * logFactor x) * @inner ℝ E _ (mfderiv I I κ x v) (mfderiv I I κ x w) := by
  rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceConformalDevelopingMetric_inner
